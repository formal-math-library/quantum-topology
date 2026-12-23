/-
The combing of a framing and the normal of a surface in a chart.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnVector

/-!
# The combing and the normal in a chart

A chart which straightens a surface turns the angles in the definitions of the rotation and of the
twist along a circle into angles of functions of the plane.

## Main definitions

* `chartTurn F h ψ k z`: a coordinate direction of the chart, seen from the combing.
* `chartNormal F h ψ z`: the projection of the normal to the plane of the last two frame vectors.

## Main results

* `im_conj_chartTurn_pos`: the first two directions are seen in positive order off the zeros.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M} {z : ℂ}

/-- The coordinate direction `k` of the chart `ψ` at the point `z` of its plane, seen from the
combing of the framing `F`. -/
def chartTurn (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (k : Fin 3) (z : ℂ) : ℂ :=
  turnVector F h (ψ (planePoint z))
    (mfderiv (𝓡 3) I ψ (planePoint z) (EuclideanSpace.single k 1))

/-- The projection of the normal of the surface `h = 0` to the plane of the last two vectors of the
frame, at the point `z` of the plane of the chart `ψ`. -/
def chartNormal (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (z : ℂ) : ℂ :=
  ⟨frameGradient F h (ψ (planePoint z)) 1, frameGradient F h (ψ (planePoint z)) 2⟩

/-- It is continuous. -/
theorem continuous_chartTurn (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : ContMDiff (𝓡 3) I ∞ ψ) (k : Fin 3) : Continuous (chartTurn F h ψ k) := by
  have h1 : ∀ i, Continuous fun z : ℂ => frameColumn F ψ k (planePoint z) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((continuous_frameColumn hF hψ k).comp planePoint.continuous)
  have h2 : ∀ i, Continuous fun z : ℂ => frameGradient F h (ψ (planePoint z)) i := fun i =>
    (continuous_frameGradient hF hh i).comp (hψ.continuous.comp planePoint.continuous)
  exact continuous_complex_mk ((h1 0).mul (continuous_finsetSum _ fun i _ => (h2 i).pow 2).sqrt)
    (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1)))

/-- It is continuous. -/
theorem continuous_chartNormal (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : ContMDiff (𝓡 3) I ∞ ψ) : Continuous (chartNormal F h ψ) :=
  continuous_complex_mk
    ((continuous_frameGradient hF hh 1).comp (hψ.continuous.comp planePoint.continuous))
    ((continuous_frameGradient hF hh 2).comp (hψ.continuous.comp planePoint.continuous))

omit [IsManifold I ∞ M] in
/-- It vanishes at the zeros of the combing. -/
theorem chartNormal_eq_zero_iff :
    chartNormal F h ψ z = 0 ↔ IsCombingZero F h (ψ (planePoint z)) :=
  Complex.ext_iff

/-- The third coordinate direction of the chart does not point to the lower side. -/
theorem sum_frameColumn_two_nonneg (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hψ : IsSurfaceChart o h ψ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    0 ≤ ∑ i, frameColumn F ψ 2 v i * frameGradient F h (ψ v) i := by
  have hh' : MDifferentiableAt I 𝓘(ℝ, ℝ) h (ψ v) := hh.mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt (𝓡 3) I ψ v := hψ.1.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp v (g := h) (f := ψ) hh' hψ'
  have hd : DifferentiableAt ℝ (h ∘ ψ) v :=
    mdifferentiableAt_iff_differentiableAt.1 (hh'.comp v hψ')
  have h3 : HasDerivAt (fun t : ℝ => v + t • (EuclideanSpace.single 2 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).const_add v
  have h4 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  have hs : ∀ t : ℝ, SignType.sign (h (ψ (v + t • EuclideanSpace.single 2 (1 : ℝ)))) =
      SignType.sign t := fun t => by
    rw [hψ.2.2.2]
    simp [hv]
  have h6 := Manifold3.mul_deriv_nonneg_of_eventually_mul_nonneg (c := 1) h4
    (sign_eq_zero_iff.1 ((hs 0).trans sign_zero)) (Eventually.of_forall fun t => by
      have h7 := hs t
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [sign_neg ht, sign_eq_neg_one_iff] at h7
        simpa using mul_nonneg_of_nonpos_of_nonpos ht.le h7.le
      · simp
      · rw [sign_pos ht, sign_eq_one_iff] at h7
        simpa using mul_nonneg ht.le h7.le)
  rw [one_mul, ← mfderiv_eq_fderiv, h1] at h6
  exact h6.trans_eq (mfderiv_eq_sum_frameGradient F h (ψ v) _)

/-- **Off the zeros of the combing the first two directions are seen in positive order.** -/
theorem im_conj_chartTurn_pos (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) (hz : ¬IsCombingZero F h (ψ (planePoint z))) :
    0 < (conj (chartTurn F h ψ 0 z) * chartTurn F h ψ 1 z).im := by
  have hd := det_frameColumn_pos hF hψ (planePoint z)
  have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hψ (planePoint_apply_two z) (k := 0)
    (by decide)
  have e1 := sum_frameColumn_mul_frameGradient (F := F) hh hψ (planePoint_apply_two z) (k := 1)
    (by decide)
  have e2 := sum_frameColumn_two_nonneg (F := F) hh hψ (planePoint_apply_two z)
  have key := im_conj_turnVector_mul (F := F) (h := h) (p := ψ (planePoint z))
    (v := mfderiv (𝓡 3) I ψ (planePoint z) (EuclideanSpace.single 0 1))
    (w := mfderiv (𝓡 3) I ψ (planePoint z) (EuclideanSpace.single 1 1))
    (V := frameColumn F ψ 0 (planePoint z)) (W := frameColumn F ψ 1 (planePoint z))
    (N := frameGradient F h (ψ (planePoint z))) (fun i => rfl) (fun i => rfl) (fun i => rfl) e0 e1
  set V := frameColumn F ψ 0 (planePoint z)
  set W := frameColumn F ψ 1 (planePoint z)
  set U := frameColumn F ψ 2 (planePoint z)
  set N := frameGradient F h (ψ (planePoint z)) with hN
  rw [Fin.sum_univ_three] at e0 e1 e2
  have hN0 : 0 < N 1 ^ 2 + N 2 ^ 2 := by
    by_contra h0
    have h1 : N 1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (N 2)]) (sq_nonneg _)
    have h2 : N 2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (N 1)]) (sq_nonneg _)
    exact hz ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
  -- the cross product of the first two directions
  set K0 := V 1 * W 2 - V 2 * W 1 with hK0
  set K1 := V 2 * W 0 - V 0 * W 2 with hK1
  set K2 := V 0 * W 1 - V 1 * W 0 with hK2
  set D := N 0 * K0 + N 1 * K1 + N 2 * K2 with hD
  have hKU : 0 < K0 * U 0 + K1 * U 1 + K2 * U 2 := by
    refine hd.trans_eq ?_
    ring
  have a0 : N 1 * K2 - N 2 * K1 = 0 := by
    rw [hK1, hK2]
    linear_combination V 0 * e1 - W 0 * e0
  have a1 : N 2 * K0 - N 0 * K2 = 0 := by
    rw [hK0, hK2]
    linear_combination V 1 * e1 - W 1 * e0
  have a2 : N 0 * K1 - N 1 * K0 = 0 := by
    rw [hK0, hK1]
    linear_combination V 2 * e1 - W 2 * e0
  have h1 : (K0 ^ 2 + K1 ^ 2 + K2 ^ 2) * (U 0 * N 0 + U 1 * N 1 + U 2 * N 2) =
      D * (K0 * U 0 + K1 * U 1 + K2 * U 2) := by
    rw [hD]
    linear_combination (U 1 * K2 - U 2 * K1) * a0 + (U 2 * K0 - U 0 * K2) * a1 +
      (U 0 * K1 - U 1 * K0) * a2
  have h2 : D ^ 2 = (K0 ^ 2 + K1 ^ 2 + K2 ^ 2) * (N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) := by
    rw [hD]
    linear_combination (-(N 1 * K2 - N 2 * K1)) * a0 - (N 2 * K0 - N 0 * K2) * a1 -
      (N 0 * K1 - N 1 * K0) * a2
  have hKK : 0 < K0 ^ 2 + K1 ^ 2 + K2 ^ 2 := by
    refine (add_nonneg (add_nonneg (sq_nonneg K0) (sq_nonneg K1)) (sq_nonneg K2)).lt_of_ne
      fun h0 => ?_
    have b0 : K0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith [sq_nonneg K1, sq_nonneg K2]) (sq_nonneg _))
    have b1 : K1 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith [sq_nonneg K0, sq_nonneg K2]) (sq_nonneg _))
    have b2 : K2 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by linarith [sq_nonneg K0, sq_nonneg K1]) (sq_nonneg _))
    rw [b0, b1, b2] at hKU
    simp at hKU
  have hNN : 0 < N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 := by linarith [sq_nonneg (N 0)]
  have hDpos : 0 < D := by
    have h3 : 0 ≤ D := nonneg_of_mul_nonneg_left (h1 ▸ mul_nonneg hKK.le e2) hKU
    refine h3.lt_of_ne fun h0 => ?_
    rw [← h0] at h2
    exact (mul_pos hKK hNN).ne (by linarith)
  have hsq : 0 < Real.sqrt (∑ i, N i ^ 2) := by
    rw [Fin.sum_univ_three]
    exact Real.sqrt_pos.2 hNN
  refine pos_of_mul_pos_left ?_ hsq.le
  have h3 : (conj (chartTurn F h ψ 0 z) * chartTurn F h ψ 1 z).im * Real.sqrt (∑ i, N i ^ 2) =
      (N 1 ^ 2 + N 2 ^ 2) * D := by
    refine key.trans ?_
    rw [hD]
    ring
  rw [h3]
  exact mul_pos hN0 hDpos

/-- Off the zeros of the combing the first direction is seen. -/
theorem chartTurn_ne_zero (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) (hz : ¬IsCombingZero F h (ψ (planePoint z))) :
    chartTurn F h ψ 0 z ≠ 0 := fun h0 => by
  have h1 := im_conj_chartTurn_pos hF hh hψ hz
  rw [h0, map_zero, zero_mul, Complex.zero_im] at h1
  exact h1.false

end FurtherProofs.KuperbergFramed
