/-
The parked curve in the fingers after the binding is displaced.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Feet
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedCurve

/-!
# Displaced fingers

In the fingers the parked curve runs in the tubes about the binding.  Its place is the foot of the
leg, and its distance from the binding falls exponentially with the time.  This gives a formula for
the curve after a displacement of the binding.

## Main results

* `FurtherProofs.ContactClass.eventually_displaced_eq`: the formula.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {Z : Set ℝ} {q : ℝ → M}
  {t Θ W : ℝ → ℝ} {m : ℕ} {b ρ : ℤ → ℝ} {r c s₀ K Ξ ε : ℝ} {ι : ℤ → Fin n} {E R : ℤ → ℝ → ℝ}
  {ψ : Fin n → ℝ → ℝ} {β : ℝ → ℝ} {f : M → M}

/-- In a finger the place on the leg is in the zone of the node. -/
theorem IsNodes.abs_fold_sub_le (hN : IsNodes t Z m b ρ Θ W) {k : ℤ} {u : ℝ}
    (hu : |u - b k| ≤ 3 * ρ k) : |fingerFold b ρ u - b k| < 4 * ρ k := by
  have h0 := hN.radius_pos k
  have h1 : |(u - b k) / ρ k| ≤ 3 := by rwa [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  rw [fingerFold, hN.nodeIndex_eq_of_abs_le (hu.trans (by linarith)), add_sub_cancel_left, abs_mul,
    abs_of_pos h0, mul_comm]
  exact mul_lt_mul_of_pos_right (abs_foldProfile_lt (by linarith)) h0

/-- In a finger the time is long. -/
theorem IsNodes.le_depth_add_rise (hN : IsNodes t Z m b ρ Θ W) {k : ℤ} {u : ℝ}
    (hu : |u - b k| ≤ 3 * ρ k) : 7 ≤ W u + fingerRise b ρ u := by
  have h0 := hN.radius_pos k
  have h1 : |(u - b k) / ρ k| ≤ 3 := by rwa [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  rw [fingerRise, hN.nodeIndex_eq_of_abs_le (hu.trans (by linarith)), riseProfile_of_le h1]
  have h2 : ((u - b k) / ρ k) ^ 2 ≤ 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ((u - b k) / ρ k)]
  linarith [(hN.depth_mem u).1]

/-- **The parked curve in a finger**, with the strip, after the displacement of the binding. -/
theorem eventually_displaced_eq (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (ht : ContDiff ℝ ∞ t) (hN : IsNodes t Z m b ρ Θ W)
    (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K)
    (hK : s₀ < 7 * K) {k : ℤ} {u : ℝ} (hu : |u - b k| ≤ 3 * ρ k) :
    ∀ᶠ p in 𝓝 (u, (0 : ℝ)), f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 p) = T (ι k)
      (E k (parkedPlace t Θ W b ρ K Ξ 1 p).2.2,
        β (Real.exp (s₀ - (parkedPlace t Θ W b ρ K Ξ 1 p).2.1) *
            R k (parkedPlace t Θ W b ρ K Ξ 1 p).2.2) *
          (ε * Complex.exp (ψ (ι k) (E k (parkedPlace t Θ W b ρ K Ξ 1 p).2.2) * Complex.I)) -
        (Real.exp (s₀ - (parkedPlace t Θ W b ρ K Ξ 1 p).2.1) *
            R k (parkedPlace t Θ W b ρ K Ξ 1 p).2.2 : ℝ) *
          Complex.exp ((parkedPlace t Θ W b ρ K Ξ 1 p).1 * Complex.I)) := by
  have hc : Continuous (parkedPlace t Θ W b ρ K Ξ 1) :=
    (contDiff_parkedPlace ht hN).continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : (parkedPlace t Θ W b ρ K Ξ 1 (u, 0)).2.2 = fingerFold b ρ u := by simp [parkedPlace]
  have h2 : s₀ < (parkedPlace t Θ W b ρ K Ξ 1 (u, 0)).2.1 := by
    have := hN.le_depth_add_rise hu
    simp only [parkedPlace, one_mul]
    nlinarith
  have h3 := hF.eventually_eq k _ (hN.abs_fold_sub_le hu).le
  rw [← h1] at h3
  filter_upwards [(continuous_snd.comp (continuous_snd.comp hc)).continuousAt.eventually h3,
    ((continuous_fst.comp (continuous_snd.comp hc)).continuousAt.eventually_const_lt h2)]
      with p ⟨hR, hRr, hp⟩ hp'
  simp only [comp_apply] at hp hp' hR hRr
  rw [parkedCurve, legMap]
  generalize parkedPlace t Θ W b ρ K Ξ 1 p = x at *
  obtain ⟨g, s, x⟩ := x
  dsimp only at *
  have e1 : ‖-(R k x : ℂ)‖ = R k x := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have e2 : Φ s (q x) = T (ι k) (E k x, Real.exp (-(s - s₀)) * -(R k x : ℂ)) := by
    rw [← hΦ.tube _ (sub_nonneg.2 hp'.le) _ _ _ (e1.trans_le hRr), ← hp, ← hΦ.add, sub_add_cancel]
  have e3 : ‖(Real.exp (-(s - s₀)) : ℂ) * -(R k x : ℂ)‖ = Real.exp (s₀ - s) * R k x := by
    rw [norm_mul, e1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_sub]
  have e4 : Real.exp (s₀ - s) * R k x ≤ 1 :=
    mul_le_one₀ (Real.exp_le_one_iff.2 (sub_nonpos.2 hp'.le)) hR.le (hRr.trans hΦ.radius_le)
  rw [e2, h.turn_tube _ _ (e3.trans_le e4), hf.apply_tube, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, e3]
  congr 2
  rw [neg_sub]
  push_cast
  ring

end FurtherProofs.ContactClass
