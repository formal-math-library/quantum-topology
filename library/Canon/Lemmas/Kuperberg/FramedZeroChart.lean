/-
Charts which show a non-degenerate zero of index one of the combing of a framed Heegaard diagram.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Non-degenerate zeros of index one

A plane field which vanishes at a point and whose derivative there has positive determinant
turns once around every small circle at this point. So a small chart around a non-degenerate,
isolated zero of the combing shows a zero of index `1` in the sense of `Kuperberg.IsZeroChart`.

## Main results

* `Kuperberg.isAngle_add_arctan_div`: the angle of a vector from that of a direction with which
  it makes an acute angle.
* `Kuperberg.exists_angle_of_hasFDerivAt`: the winding number around a small circle.
* `Kuperberg.exists_isZeroChart_one`: the chart.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-- A vector `(x, y)` which makes an acute angle with the unit vector of the angle `α` has the
angle `α + arctan k / 2π`, where `k` is the tangent of the angle between the two. -/
theorem isAngle_add_arctan_div {x y α : ℝ}
    (hpos : 0 < x * Real.cos (2 * π * α) + y * Real.sin (2 * π * α)) :
    IsAngle x y (α + Real.arctan ((y * Real.cos (2 * π * α) - x * Real.sin (2 * π * α)) /
      (x * Real.cos (2 * π * α) + y * Real.sin (2 * π * α))) / (2 * π)) := by
  set C := Real.cos (2 * π * α)
  set S := Real.sin (2 * π * α)
  set d := x * C + y * S with hd
  set k := (y * C - x * S) / d with hk
  have hκ : 0 < Real.cos (Real.arctan k) := Real.cos_arctan_pos k
  have hsin : Real.sin (Real.arctan k) = k * Real.cos (Real.arctan k) := by
    have h := Real.tan_arctan k
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hκ.ne'] at h
    exact h
  have e : 2 * π * (α + Real.arctan k / (2 * π)) = 2 * π * α + Real.arctan k := by
    field_simp
  unfold IsAngle
  rw [e, Real.sin_add, Real.cos_add, hsin]
  set κ := Real.cos (Real.arctan k)
  have hkd : k * d = y * C - x * S := div_mul_cancel₀ _ hpos.ne'
  constructor
  · linear_combination κ * hkd + κ * k * hd
  · have h1 : x * (C * κ - S * (k * κ)) + y * (S * κ + C * (k * κ)) =
        κ * (d + (y * C - x * S) ^ 2 / d) := by
      rw [hk]
      field_simp
      ring
    rw [h1]
    positivity

/-- A plane field which vanishes at the origin and whose derivative there has positive
determinant turns once around every small circle at the origin. -/
theorem exists_angle_of_hasFDerivAt {G : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hG : Continuous G) (h0 : G 0 = 0) (hd : HasFDerivAt G L 0)
    (hdet : 0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + 1) ∧
      ∀ s, IsAngle (G (r * Real.cos s, r * Real.sin s)).1
        (G (r * Real.cos s, r * Real.sin s)).2 (a s) := by
  set a₁ := (L (1, 0)).1 with ha₁
  set e₁ := (L (1, 0)).2 with he₁
  set b₁ := (L (0, 1)).1 with hb₁
  set f₁ := (L (0, 1)).2 with hf₁
  set Δ := a₁ * f₁ - e₁ * b₁ with hΔ
  -- the rotation nearest to the derivative
  set z : ℂ := ⟨a₁ + f₁, e₁ - b₁⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h
    have h1 : a₁ + f₁ = 0 := congrArg Complex.re h
    have h2 : e₁ - b₁ = 0 := congrArg Complex.im h
    have hf : f₁ = -a₁ := by linarith
    have he : e₁ = b₁ := by linarith
    rw [hΔ, hf, he] at hdet
    nlinarith [sq_nonneg a₁, sq_nonneg b₁]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set K := ‖z‖ with hK
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ p : ℝ × ℝ, ‖p‖ < δ →
      ‖G p - L p‖ ≤ Δ / (4 * K) * ‖p‖ := by
    have h := hd.isLittleO.def (div_pos hdet (mul_pos four_pos hn))
    rw [Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    exact ⟨δ, hδ, fun p hp => by simpa [h0] using h (by simpa [dist_zero_right] using hp)⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  set α : ℝ → ℝ := fun s => (s + Complex.arg z) / (2 * π) with hα
  have hangle : ∀ s, 2 * π * α s = s + Complex.arg z := fun s => by
    rw [hα]
    field_simp
  have hKc : K * Real.cos (Complex.arg z) = a₁ + f₁ := Complex.norm_mul_cos_arg z
  have hKs : K * Real.sin (Complex.arg z) = e₁ - b₁ := Complex.norm_mul_sin_arg z
  -- the scalar product with the rotated unit vector stays positive
  have hpos : ∀ s, 0 < (G (r * Real.cos s, r * Real.sin s)).1 * Real.cos (2 * π * α s) +
      (G (r * Real.cos s, r * Real.sin s)).2 * Real.sin (2 * π * α s) := by
    intro s
    set c := Real.cos s with hc
    set t := Real.sin s with ht
    set C := Real.cos (2 * π * α s) with hC
    set S := Real.sin (2 * π * α s) with hS
    have hct : c ^ 2 + t ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    have hKC : K * C = (a₁ + f₁) * c - (e₁ - b₁) * t := by
      rw [hC, hangle, Real.cos_add, ← hKc, ← hKs]
      ring
    have hKS : K * S = (e₁ - b₁) * c + (a₁ + f₁) * t := by
      rw [hS, hangle, Real.sin_add, ← hKc, ← hKs]
      ring
    have hp : ‖((r * c, r * t) : ℝ × ℝ)‖ ≤ r := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hr.1]
      exact max_le (mul_le_of_le_one_right hr.1.le (Real.abs_cos_le_one s))
        (mul_le_of_le_one_right hr.1.le (Real.abs_sin_le_one s))
    have hL : L (r * c, r * t) = (r * (a₁ * c + b₁ * t), r * (e₁ * c + f₁ * t)) := by
      have e : ((r * c, r * t) : ℝ × ℝ) = (r * c) • (1, 0) + (r * t) • (0, 1) := by simp
      rw [e, map_add, map_smul, map_smul]
      ext
      · simp [← ha₁, ← hb₁]; ring
      · simp [← he₁, ← hf₁]; ring
    have herr := (hsmall _ (hp.trans_lt hr.2)).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [Prod.norm_def, hL] at herr
    have h1 : |(G (r * c, r * t)).1 - r * (a₁ * c + b₁ * t)| ≤ Δ / (4 * K) * r :=
      le_trans (le_max_left _ _) herr
    have h2 : |(G (r * c, r * t)).2 - r * (e₁ * c + f₁ * t)| ≤ Δ / (4 * K) * r :=
      le_trans (le_max_right _ _) herr
    have hlin : Δ ≤ (a₁ * c + b₁ * t) * (K * C) + (e₁ * c + f₁ * t) * (K * S) := by
      rw [hKC, hKS]
      have e : (a₁ * c + b₁ * t) * ((a₁ + f₁) * c - (e₁ - b₁) * t) +
          (e₁ * c + f₁ * t) * ((e₁ - b₁) * c + (a₁ + f₁) * t) =
          (a₁ * c + b₁ * t) ^ 2 + (e₁ * c + f₁ * t) ^ 2 + Δ * (c ^ 2 + t ^ 2) := by
        rw [hΔ]
        ring
      rw [e, hct]
      nlinarith [sq_nonneg (a₁ * c + b₁ * t), sq_nonneg (e₁ * c + f₁ * t)]
    have hC1 : |C| ≤ 1 := Real.abs_cos_le_one _
    have hS1 : |S| ≤ 1 := Real.abs_sin_le_one _
    have k1 : |((G (r * c, r * t)).1 - r * (a₁ * c + b₁ * t)) * C| ≤ Δ / (4 * K) * r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hC1).trans h1
    have k2 : |((G (r * c, r * t)).2 - r * (e₁ * c + f₁ * t)) * S| ≤ Δ / (4 * K) * r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hS1).trans h2
    have hmain : Δ / K * r ≤ r * (a₁ * c + b₁ * t) * C + r * (e₁ * c + f₁ * t) * S := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn]
      calc Δ * r ≤ ((a₁ * c + b₁ * t) * (K * C) + (e₁ * c + f₁ * t) * (K * S)) * r :=
            mul_le_mul_of_nonneg_right hlin hr.1.le
        _ = _ := by ring
    have hhalf : Δ / (4 * K) * r = Δ / K * r / 4 := by
      field_simp
    have hDr : 0 < Δ / K * r := mul_pos (div_pos hdet hn) hr.1
    have := neg_le_of_abs_le k1
    have := neg_le_of_abs_le k2
    linarith
  refine ⟨fun s => α s + Real.arctan
      (((G (r * Real.cos s, r * Real.sin s)).2 * Real.cos (2 * π * α s) -
        (G (r * Real.cos s, r * Real.sin s)).1 * Real.sin (2 * π * α s)) /
      ((G (r * Real.cos s, r * Real.sin s)).1 * Real.cos (2 * π * α s) +
        (G (r * Real.cos s, r * Real.sin s)).2 * Real.sin (2 * π * α s))) / (2 * π),
    ?_, fun s => ?_, fun s => isAngle_add_arctan_div (hpos s)⟩
  · have hαc : Continuous α := by fun_prop
    have hGc : Continuous fun s => G (r * Real.cos s, r * Real.sin s) := hG.comp (by fun_prop)
    refine hαc.add ((Real.continuous_arctan.comp (Continuous.div ?_ ?_ fun s => (hpos s).ne'))
      |>.div_const _)
    · fun_prop
    · fun_prop
  · have hα2 : α (s + 2 * π) = α s + 1 := by
      simp only [hα]
      field_simp
      ring
    have e : 2 * π * (α s + 1) = 2 * π * α s + 2 * π := by ring
    simp only [hα2, e, Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- A positive homothety of `ℝ³` followed by a translation preserves the orientation. -/
theorem preserves_add_smul_euclidean (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      fun v => c + r • v := by
  intro x
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [fderiv_const_add, fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
  simp [ContinuousLinearMap.det, LinearMap.det_smul]
  exact pow_pos hr _

/-- Around a point `c` of the plane of a straightening chart let the pair of first frame
coordinates of the two coordinate directions be a positive multiple of a field `G` which
vanishes at `c` with a derivative of positive determinant, and let `χ c` be the only nearby
zero of the combing. Then some chart centred at `χ c` shows a zero of index `1`. -/
theorem exists_isZeroChart_one (hχ : IsSurfaceChart o h χ) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : c 2 = 0) {G : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hG : Continuous G)
    (h0 : G 0 = 0) (hd : HasFDerivAt G L 0)
    (hdet : 0 < (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1)
    (hproj : ∀ x y : ℝ, ∃ k : ℝ, 0 < k ∧
      (F (χ (c + !₂[x, y, 0]))).symm
        (mfderiv (𝓡 3) I χ (c + !₂[x, y, 0]) (EuclideanSpace.single 0 (1 : ℝ))) 0 =
          k * (G (x, y)).1 ∧
      (F (χ (c + !₂[x, y, 0]))).symm
        (mfderiv (𝓡 3) I χ (c + !₂[x, y, 0]) (EuclideanSpace.single 1 (1 : ℝ))) 0 =
          k * (G (x, y)).2)
    (hiso : ∀ᶠ v in 𝓝 c, v 2 = 0 → IsCombingZero F h (χ v) → v = c) :
    ∃ χ' : EuclideanSpace ℝ (Fin 3) → M, IsZeroChart o F h χ' 1 ∧ χ' 0 = χ c := by
  obtain ⟨δ, hδ, hiso⟩ := Metric.eventually_nhds_iff.1 hiso
  obtain ⟨r, ⟨hr, hrδ⟩, a, ha, hper, hang⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT hδ)).and
      (exists_angle_of_hasFDerivAt hG h0 hd hdet)).exists
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v : EuclideanSpace ℝ (Fin 3) => c + r • v :=
    (contDiff_const.add (contDiff_id.const_smul r)).contMDiff
  have hχd : MDifferentiable (𝓡 3) I χ := hχ.1.mdifferentiable (by simp)
  have hinj : Function.Injective fun v : EuclideanSpace ℝ (Fin 3) => c + r • v :=
    fun u v huv => smul_right_injective _ hr.ne' (add_left_cancel huv)
  refine ⟨fun v => χ (c + r • v), ⟨⟨hχ.1.comp hsm, hχ.2.1.comp hinj,
      fun v => Manifold.Orientation.PreservesAt.comp (hχ.2.2.1 (c + r • v))
        (preserves_add_smul_euclidean c hr v) (hχd _) (hsm.mdifferentiableAt (by simp)),
      fun v => ?_⟩, fun v hv hz => ?_, ?_⟩, by simp⟩
  · rw [hχ.2.2.2]
    simp [hc, sign_mul, hr]
  · have hdist : dist (c + r • v) c < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le hv.2) hrδ
    have h1 : r • v = 0 := by
      simpa using hiso hdist (by simp [hc, hv.1]) hz
    exact (smul_eq_zero.1 h1).resolve_left hr.ne'
  · refine ⟨a, ha, by simpa using hper, fun s => ?_⟩
    set v : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0] with hv
    have e : c + r • v = c + !₂[r * Real.cos s, r * Real.sin s, 0] := by
      ext i
      fin_cases i <;> simp [hv]
    have hD : ∀ w : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) I (fun u : EuclideanSpace ℝ (Fin 3) => χ (c + r • u)) v w =
          r • mfderiv (𝓡 3) I χ (c + r • v) w := by
      intro w
      have hcomp := mfderiv_comp_apply (f := fun u : EuclideanSpace ℝ (Fin 3) => c + r • u) v
        (hχd _) (hsm.mdifferentiableAt (by simp)) w
      refine hcomp.trans ?_
      rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_const_smul differentiableAt_fun_id,
        fderiv_fun_id]
      exact map_smul _ r w
    obtain ⟨k, hk, h1, h2⟩ := hproj (r * Real.cos s) (r * Real.sin s)
    rw [← e] at h1 h2
    rw [hD, hD]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨q1, q2⟩ := hang s
    have key : IsAngle (r * (k * (G (r * Real.cos s, r * Real.sin s)).1))
        (r * (k * (G (r * Real.cos s, r * Real.sin s)).2)) (a s) := by
      refine ⟨by linear_combination (r * k) * q1, ?_⟩
      have h3 := mul_pos (mul_pos hr hk) q2
      linarith
    exact h1 ▸ h2 ▸ key

end Kuperberg
