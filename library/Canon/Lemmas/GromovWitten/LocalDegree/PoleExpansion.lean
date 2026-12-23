/-
Poles in terms of a coordinate.
-/
import Canon.Lemmas.GromovWitten.Functions.PolarParts
import Canon.Lemmas.TopologicalRecursion.DoubleSeries
import Canon.Lemmas.TopologicalRecursion.Expansion

/-!
# Poles in terms of a coordinate

A function with a pole is a polynomial in the inverse of a coordinate and a holomorphic function.
The coefficients are integrals over a circle round the pole.

## Main definitions

* `GromovWitten.contourCoefficient`: the integral.

## Main results

* `GromovWitten.exists_eq_sum_inv_pow`: existence of the expansion.
* `GromovWitten.contourCoefficient_eq`: the coefficients.
-/

open Set Filter Topology Metric TopologicalRecursion

noncomputable section

namespace GromovWitten

variable {φ T G h : ℂ → ℂ} {x : ℂ}

/-- **Expansion of a pole** in powers of the inverse of a coordinate. -/
theorem exists_eq_sum_inv_pow (hT : AnalyticAt ℂ T x) (h0 : T x = 0) (h1 : deriv T x ≠ 0) (m : ℕ)
    (hG : AnalyticAt ℂ G x) (hφ : ∀ᶠ ζ in 𝓝[≠] x, φ ζ = G ζ / (ζ - x) ^ m) :
    ∃ (p : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h x ∧
      ∀ᶠ ζ in 𝓝[≠] x, φ ζ = (∑ k ∈ Finset.range m, p k * (T ζ ^ (k + 1))⁻¹) + h ζ := by
  induction m generalizing φ G with
  | zero => exact ⟨0, G, hG, hφ.mono fun ζ h => by simpa using h⟩
  | succ m ih =>
    set U := dslope T x
    have hU : AnalyticAt ℂ U x := analyticAt_dslope_self hT
    have hUx : U x ≠ 0 := by simpa only [U, dslope_same] using h1
    have hTU : ∀ ζ, T ζ = (ζ - x) * U ζ := fun ζ => by
      simpa [h0] using (sub_smul_dslope T x ζ).symm
    set c := G x * U x ^ (m + 1)
    set K : ℂ → ℂ := fun ζ => G ζ - c * (U ζ ^ (m + 1))⁻¹
    have hK : AnalyticAt ℂ K x :=
      hG.sub (analyticAt_const.mul ((hU.pow (m + 1)).inv (pow_ne_zero _ hUx)))
    have hKx : K x = 0 := by
      simp only [K, c]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hUx), mul_one, sub_self]
    have hK' : ∀ ζ, K ζ = (ζ - x) * dslope K x ζ := fun ζ => by
      simpa [hKx] using (sub_smul_dslope K x ζ).symm
    obtain ⟨p, h, hh, hp⟩ := ih (φ := fun ζ => φ ζ - c * (T ζ ^ (m + 1))⁻¹)
      (analyticAt_dslope_self hK) (by
        filter_upwards [hφ, self_mem_nhdsWithin] with ζ hζ (hne : ζ ≠ x)
        have hne' := sub_ne_zero.2 hne
        have h2 : G ζ = (ζ - x) * dslope K x ζ + c * (U ζ ^ (m + 1))⁻¹ := by
          rw [← hK']
          simp only [K]
          ring
        rw [hζ, hTU, mul_pow, h2, mul_inv]
        field_simp
        ring)
    refine ⟨Function.update p m c, h, hh, ?_⟩
    filter_upwards [hp] with ζ hζ
    rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_range.1 hk).ne], add_right_comm, ← hζ, sub_add_cancel]

/-- The coefficients are residues. -/
theorem residue_mul_pow_mul_deriv (hT : AnalyticAt ℂ T x) (h0 : T x = 0) (h1 : deriv T x ≠ 0)
    {m : ℕ} {p : ℕ → ℂ} (hh : AnalyticAt ℂ h x)
    (he : ∀ᶠ ζ in 𝓝[≠] x, φ ζ = (∑ k ∈ Finset.range m, p k * (T ζ ^ (k + 1))⁻¹) + h ζ) {j : ℕ}
    (hj : j < m) : residue (fun ζ => φ ζ * T ζ ^ j * deriv T ζ) x = p j := by
  set f : ℂ → ℂ := fun w => ((∑ k ∈ Finset.range m, p k * ((w - 0) ^ (k + 1))⁻¹) + 0) * (w - 0) ^ j
  have hf : MeromorphicAt f 0 := by fun_prop
  have h2 : residue f 0 = p j := by
    have := residue_mul_pow_of_eq_sum_add (f := fun w =>
      (∑ k ∈ Finset.range m, p k * ((w - 0) ^ (k + 1))⁻¹) + 0) (a := 0) (N := m) (c := p)
        (h := fun _ => 0) analyticAt_const (Eventually.of_forall fun _ => rfl) j
    rwa [if_pos hj] at this
  have h3 := residue_comp_mul_deriv hT h0 h1 hf
  have hm : MeromorphicAt (fun ζ => f (T ζ) * deriv T ζ) x := by
    have hTm := hT.meromorphicAt
    have hTd := hT.deriv.meromorphicAt
    simp only [f]
    fun_prop
  have hha : AnalyticAt ℂ (fun ζ => h ζ * T ζ ^ j * deriv T ζ) x :=
    (hh.mul (hT.pow j)).mul hT.deriv
  have h4 := residue_add hm hha.meromorphicAt
  rw [residue_eq_zero_of_analyticAt hha, add_zero, h3, h2] at h4
  rw [← h4]
  refine residue_congr ?_
  filter_upwards [he] with ζ hζ
  simp only [hζ, f, sub_zero, add_zero]
  ring

/-- The coefficient of a pole at `0` of a function on the disc of radius `2` in the powers of the
inverse of the coordinate with the Taylor coefficients `c`. -/
def contourCoefficient (N : ℕ) (c : ℕ → ℂ) (φ : ℂ → ℂ) (j : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ s in C(0, 7 / 4), φ s * taylorCoord N c 0 s ^ j *
    deriv (taylorCoord N c 0) s

/-- **The coefficients of a pole are integrals.** -/
theorem contourCoefficient_eq {N : ℕ} (hN : 0 < N) {c : ℕ → ℂ} (hc : c 1 ≠ 0)
    (hφ : DifferentiableOn ℂ φ (closedBall 0 (7 / 4) \ {0})) {d : ℕ} {p : Fin d → ℂ}
    (h : DifferentiableAt ℂ (fun s => φ s - ∑ j, p j * (taylorCoord N c 0 s ^ (j.1 + 1))⁻¹) 0)
    (j : Fin d) : contourCoefficient N c φ j = p j := by
  have hT := differentiable_taylorCoord N c 0
  have hTa : AnalyticAt ℂ (taylorCoord N c 0) 0 := hT.analyticAt 0
  have hT0 : taylorCoord N c 0 0 = 0 := by simp [taylorCoord]
  have hT1 : deriv (taylorCoord N c 0) 0 ≠ 0 := by rwa [deriv_taylorCoord hN]
  have hd : DifferentiableOn ℂ (fun s => φ s * taylorCoord N c 0 s ^ j.1 *
      deriv (taylorCoord N c 0) s) (closedBall 0 (7 / 4) \ {0}) :=
    (hφ.mul (hT.pow j.1).differentiableOn).mul hT.deriv.differentiableOn
  rw [contourCoefficient, ← residue_eq_circleIntegral (by norm_num) hd]
  have hsum : ∀ s, ∑ k ∈ Finset.range d, (if h : k < d then p ⟨k, h⟩ else 0) *
      (taylorCoord N c 0 s ^ (k + 1))⁻¹ = ∑ j, p j * (taylorCoord N c 0 s ^ (j.1 + 1))⁻¹ :=
    fun s => by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by rw [dif_pos k.2]
  refine (residue_mul_pow_mul_deriv (p := fun k => if h : k < d then p ⟨k, h⟩ else 0) (m := d)
    (h := fun s => φ s - ∑ j, p j * (taylorCoord N c 0 s ^ (j.1 + 1))⁻¹) hTa hT0 hT1 ?_ ?_
      j.2).trans (dif_pos j.2)
  · have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), taylorCoord N c 0 s ≠ 0 := by
      have := hTa.differentiableAt.hasDerivAt.eventually_ne (c := 0) hT1
      exact this
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ h.continuousAt
    filter_upwards [hne, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 7 / 4))]
      with s h₁ (h₂ : s ≠ 0) h₃
    have hs : DifferentiableAt ℂ φ s := hφ.differentiableAt (mem_of_superset
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨h₃, h₂⟩)
        (sdiff_subset_sdiff_left ball_subset_closedBall))
    refine hs.sub (DifferentiableAt.fun_sum fun k _ => ?_)
    exact ((hT.differentiableAt.pow _).inv (pow_ne_zero _ h₁)).const_mul _
  · exact Eventually.of_forall fun s => by rw [hsum]; ring

end GromovWitten
