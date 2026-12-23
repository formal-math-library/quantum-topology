/-
The parts of the stretched operator along the vertical direction.
-/
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.Parts
import Canon.Lemmas.Gauge.TwistedSignature.Family
import Canon.Lemmas.SpectralFlow.SimilarFamily

/-!
# The operators along the vertical direction

Along `Φ + t η ⊗ j` the fibre part moves by `t` times the symbol of `j` and the other two parts
stay. The symbol of `j` exchanges the vertical and the top sections of constants.

## Main results

* `Gauge.FibreData.parts_shift`: the three parts along the direction.
* `Gauge.FibreData.exists_norm_directionOp_le`: the bound of the direction.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.FibreData

/-- Transport along an equivalence of a sum with a multiple. -/
theorem conj_add_smul {V S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup S] [Module ℝ S]
    (e : V ≃ₗ[ℝ] S) {f a b : End ℝ V} {t : ℝ} (h : ∀ v, f v = a v + t • b v) :
    e.conj f = e.conj a + t • e.conj b := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.conj_apply_apply, h, map_add,
    map_smul]

/-- Transport along an equivalence on the image of a vector. -/
theorem conj_apply_of_eq {V S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup S]
    [Module ℝ S] (e : S ≃ₗ[ℝ] V) {f : End ℝ V} {p q : S} (h : f (e p) = e q) :
    e.symm.conj f p = q := by
  simp [LinearEquiv.conj_apply_apply, h]

/-- A vector killed by a transported map, read on the other side. -/
theorem apply_eq_zero_of_conj {V S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup S]
    [Module ℝ S] (e : S ≃ₗ[ℝ] V) {f : End ℝ V} {p : S} (h : e.symm.conj f p = 0) : f (e p) = 0 := by
  simpa [LinearEquiv.conj_apply_apply] using h

/-- The difference of two sums of three parts, two of which agree. -/
theorem sub_eq_of_parts {S : Type*} [AddCommGroup S] [Module ℝ S]
    {a b P P' H H' R R' K : End ℝ S} {t : ℝ} (ha : a = (1 : ℝ)⁻¹ • P' + H' + (1 : ℝ) • R')
    (hb : b = (1 : ℝ)⁻¹ • P + H + (1 : ℝ) • R) (hP : P' = P + t • K) (hH : H' = H)
    (hR : R' = R) : a - b = t • K := by
  subst ha hb hP hH hR
  rw [inv_one, one_smul, one_smul, one_smul]
  abel

/-- The operator of the metric without correction, from the three parts. -/
theorem regular_parts_eq {S : Type*} [AddCommGroup S] [Module ℝ S]
    {a P P' H H' R R' R'' K : End ℝ S} {t : ℝ}
    (ha : a = (1 : ℝ)⁻¹ • P' + H' + (1 : ℝ) • R') (hP : P' = P + t • K) (hH : H' = H)
    (hR : R' = R) (hR' : R'' = R) : a + (-1 : ℝ) • R'' = P + H + t • K := by
  subst ha hP hH hR hR'
  rw [inv_one, one_smul, one_smul]
  module

/-- The stretched operator from the three parts. -/
theorem stretched_parts_eq {S : Type*} [AddCommGroup S] [Module ℝ S]
    {a P P' H H' R R' K : End ℝ S} {t ε : ℝ}
    (ha : a = ε⁻¹ • P' + H' + ε • R') (hP : P' = P + t • K) (hH : H' = H) (hR : R' = R) :
    a = ε⁻¹ • (P + t • K) + H + ε • R := by
  subst ha hP hH hR
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} (D : FibreData g o)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
  (j : W →L[ℝ] W)

/-- The symbol of `j` on sections. -/
def directionOp : End ℝ (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.conj
    ((D.circleCalculus hF hΦ).symbol ∘ₗ (valueMap M j 1).prodMap (valueMap M j 3))

/-- The symbol of `j` on top sections. -/
theorem directionOp_topSection (c : W) :
    D.directionOp hF hΦ j (D.topSection hF hΦ c) = -D.verticalSection hF hΦ (j c) := by
  refine conj_apply_of_eq (pairEquiv g o W) ?_
  refine ((congrArg _ (D.pairEquiv_topSection hF hΦ c)).trans ?_).trans
    (((pairEquiv g o W).map_neg _).trans
      (congrArg Neg.neg (D.pairEquiv_verticalSection hF hΦ (j c)))).symm
  refine (D.circleCalculus hF hΦ).symbol_prodMap_star (valueMap M j 1) (Subtype.ext ?_)
  exact (hodgeStar_compForm (fun _ : M => j) 3 (constantForm M c).1).symm.trans
    (congrArg (Manifold.hodgeStar g o 3) (funext fun x => ext_zero rfl))

/-- The symbol of `j` on vertical sections. -/
theorem directionOp_verticalSection (c : W) :
    D.directionOp hF hΦ j (D.verticalSection hF hΦ c) = D.topSection hF hΦ (j c) := by
  refine conj_apply_of_eq (pairEquiv g o W) ?_
  refine ((congrArg _ (D.pairEquiv_verticalSection hF hΦ c)).trans ?_).trans
    (D.pairEquiv_topSection hF hΦ (j c)).symm
  refine (D.circleCalculus hF hΦ).symbol_prodMap_wedge (valueMap M j 3)
    (Subtype.ext (oneForm_ext fun x u => ?_))
  change j (D.wedgeForm 0 (constantForm M c).1 x ![u]) =
    D.wedgeForm 0 (constantForm M (j c)).1 x ![u]
  simp [wedgeForm, Manifold.wedgeOne_apply_zero, constantForm_apply]

/-- The curvature part kills the top sections. -/
theorem curvatureOp_topSection (c : W) : D.curvatureOp hF hΦ (D.topSection hF hΦ c) = 0 := by
  refine conj_apply_of_eq (pairEquiv g o W) ?_
  rw [(pairEquiv g o W).map_zero]
  exact (congrArg _ (D.pairEquiv_topSection hF hΦ c)).trans
    ((D.circleCalculus hF hΦ).curvaturePart_eq_zero (map_zero _))

/-- A section killed by the fibre part is invariant. -/
theorem liePair_eq_zero_of_fibreOp {p : (pairCharts g o W).SmoothSection}
    (h : D.fibreOp hF hΦ p = 0) :
    (D.circleCalculus hF hΦ).liePair (pairEquiv g o W p) = 0 := by
  have h' : ((D.circleCalculus hF hΦ).symbol ∘ₗ (D.circleCalculus hF hΦ).liePair)
      (pairEquiv g o W p) = 0 := apply_eq_zero_of_conj (pairEquiv g o W) h
  exact CircleCalculus.eq_zero_of_symbol_eq_zero _ h'

/-- A section killed by the horizontal part, read as a pair. -/
theorem horizontalPart_eq_zero_of_horizontalOp {p : (pairCharts g o W).SmoothSection}
    (h : D.horizontalOp hF hΦ p = 0) :
    (D.circleCalculus hF hΦ).horizontalPart (pairEquiv g o W p) = 0 :=
  apply_eq_zero_of_conj (pairEquiv g o W) h

variable {Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF' : ∀ x v, twistedCurvature Ψ x (D.field x) v = 0) (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ)
  {t : ℝ} (ht : Ψ = Φ + t • D.verticalForm j)

include ht in
/-- **The parts along the direction.** -/
theorem parts_shift :
    D.fibreOp hF' hΨ = D.fibreOp hF hΦ + t • D.directionOp hF hΦ j ∧
      D.horizontalOp hF' hΨ = D.horizontalOp hF hΦ ∧
        D.curvatureOp hF' hΨ = D.curvatureOp hF hΦ := by
  have h := D.isVerticalShift hF hΦ hF' hΨ ht
  exact ⟨conj_add_smul (pairEquiv g o W).symm h.symbol_liePair_apply,
    congrArg (pairEquiv g o W).symm.conj h.horizontalPart_eq,
    congrArg (pairEquiv g o W).symm.conj h.curvaturePart_eq⟩

include ht in
/-- The star stays invariant along the direction. -/
theorem isStarInvariant_shift (hC : (D.circleCalculus hF hΦ).IsStarInvariant) :
    (D.circleCalculus hF' hΨ).IsStarInvariant :=
  (D.isVerticalShift hF hΦ hF' hΨ ht).isStarInvariant hC

include hF' hΨ ht in
/-- The twisted operator moves by the direction. -/
theorem pairOp_sub_eq (hC : (D.circleCalculus hF hΦ).IsStarInvariant) :
    pairOp g o Ψ - pairOp g o Φ = t • D.directionOp hF hΦ j := by
  obtain ⟨hP, hH, hR⟩ := D.parts_shift hF hΦ j hF' hΨ ht
  refine sub_eq_of_parts
    ((D.pairOp_eq_stretchedOp_one hF' hΨ).trans
      (D.stretchedOp_eq hF' hΨ (D.isStarInvariant_shift hF hΦ j hF' hΨ ht hC) one_ne_zero))
    ((D.pairOp_eq_stretchedOp_one hF hΦ).trans (D.stretchedOp_eq hF hΦ hC one_ne_zero)) hP hH hR

variable [T2Space M] [CompactSpace M]

include hF' hΨ ht in
/-- **The bound of the direction.** -/
theorem exists_norm_directionOp_le (ht1 : t = 1)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant) (hs : Φ ∈ skewCoefficients (𝓡 3) M W)
    (hs' : Ψ ∈ skewCoefficients (𝓡 3) M W) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ∃ K, ∀ p, ‖D.directionOp hF hΦ j p‖ ≤ K * ‖p‖ := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  obtain ⟨C₁, h₁⟩ := (pairRealisation g o W).exists_bound Φ hs
  obtain ⟨C₂, h₂⟩ := (pairRealisation g o W).exists_bound Ψ hs'
  have he := D.pairOp_sub_eq hF hΦ j hF' hΨ ht hC
  rw [ht1, one_smul] at he
  have hop : ∀ Θ, (pairRealisation g o W).op Θ = pairOp g o Θ := fun Θ => rfl
  refine ⟨C₂ + C₁, fun p => ?_⟩
  rw [← he, LinearMap.sub_apply, ← hop, ← hop, add_mul,
    ← sub_sub_sub_cancel_right _ _ ((pairRealisation g o W).op 0 p)]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ p) (h₁ p))

omit hF' hΨ in
/-- The bound of the curvature part. -/
theorem exists_norm_curvatureOp_le :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ∃ C, ∀ p, ‖D.curvatureOp hF hΦ p‖ ≤ C * ‖p‖ := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  obtain ⟨C, hC⟩ := D.exists_sectionInner_curvatureOp_le hF hΦ volume
  refine ⟨|C|, fun p => ?_⟩
  have h : ⟪D.curvatureOp hF hΦ p, D.curvatureOp hF hΦ p⟫ ≤ C ^ 2 * ⟪p, p⟫ := hC p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  have h' := sq_le_sq.mp h
  rwa [abs_norm, abs_mul, abs_norm] at h'

/-- The sign of the curvature part on vertical sections. -/
theorem exists_sign_curvatureOp (U : Submodule ℝ W)
    (hκ : densityIntegral g o D.curvature ≠ 0) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ∃ r, 0 < r ∧ ∀ p ∈ U.map (D.verticalSection hF hΦ), r * ‖p‖ ^ 2 ≤
      (if 0 < densityIntegral g o D.curvature then (1 : ℝ) else -1) *
        ⟪D.curvatureOp hF hΦ p, p⟫ := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  refine ⟨|densityIntegral g o D.curvature| / (|densityIntegral g o (fun _ => (1 : ℝ))| + 1),
    by positivity, ?_⟩
  rintro _ ⟨c, -, rfl⟩
  rw [← real_inner_self_eq_norm_sq]
  change _ * (pairCharts g o W).sectionInner volume _ _ ≤
    _ * (pairCharts g o W).sectionInner volume _ _
  rw [sectionInner_verticalSection, sectionInner_curvatureOp_vertical, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ real_inner_self_nonneg
  have e : (if 0 < densityIntegral g o D.curvature then (1 : ℝ) else -1) *
      densityIntegral g o D.curvature = |densityIntegral g o D.curvature| := by
    rcases hκ.lt_or_gt with h | h
    · rw [if_neg h.not_gt, abs_of_neg h, neg_one_mul]
    · rw [if_pos h, abs_of_pos h, one_mul]
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hv := le_abs_self (densityIntegral g o (fun _ => (1 : ℝ)))
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

include hF' hΨ ht in
/-- The operators without correction are regular. -/
theorem regularOperator_parts (hC : (D.circleCalculus hF hΦ).IsStarInvariant)
    (hs' : Ψ ∈ skewCoefficients (𝓡 3) M W) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    SpectralFlow.RegularOperator
      (D.fibreOp hF hΦ + D.horizontalOp hF hΦ + t • D.directionOp hF hΦ j) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  obtain ⟨hP, hH, hR⟩ := D.parts_shift hF hΦ j hF' hΨ ht
  exact regular_parts_eq (D.stretchedOp_eq hF' hΨ
    (D.isStarInvariant_shift hF hΦ j hF' hΨ ht hC) one_ne_zero) hP hH hR hR ▸
      D.regularOperator_stretchedOp_add_smul hF' hΨ D.isStretched_one one_pos hs' (-1)

include hF' hΨ ht in
/-- The two large parts are orthogonal along the direction. -/
theorem inner_parts (hC : (D.circleCalculus hF hΦ).IsStarInvariant)
    (hs' : Ψ ∈ skewCoefficients (𝓡 3) M W)
    {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {δ : ℝ} (hg' : D.IsStretched g' δ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (p : (pairCharts g o W).SmoothSection) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ⟪D.fibreOp hF hΦ p + t • D.directionOp hF hΦ j p, D.horizontalOp hF hΦ p⟫ = 0 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  obtain ⟨hP, hH, -⟩ := D.parts_shift hF hΦ j hF' hΨ ht
  refine Eq.trans ?_ (D.inner_fibreOp_horizontalOp hF' hΨ hg' hδ hδ1 hs'
    (D.isStarInvariant_shift hF hΦ j hF' hΨ ht hC) p)
  change _ = ⟪D.fibreOp hF' hΨ p, D.horizontalOp hF' hΨ p⟫
  exact congrArg₂ (inner ℝ) (congrArg (fun T : End ℝ _ => T p) hP).symm
    (congrArg (fun T : End ℝ _ => T p) hH).symm

variable {g₂ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {ε : ℝ} (hg : D.IsStretched g₂ ε) (hε : 0 < ε)

include hF' hΨ ht hg hε in
omit [T2Space M] [CompactSpace M] in
/-- The operator of the stretched metric on the sections of the metric. -/
theorem conj_pairOp_eq (hC : (D.circleCalculus hF hΦ).IsStarInvariant) :
    (D.stretchEquiv hF hΦ g₂ hε.ne').symm.conj (pairOp g₂ o Ψ) =
      ε⁻¹ • (D.fibreOp hF hΦ + t • D.directionOp hF hΦ j) + D.horizontalOp hF hΦ +
        ε • D.curvatureOp hF hΦ := by
  obtain ⟨hP, hH, hR⟩ := D.parts_shift hF hΦ j hF' hΨ ht
  refine (LinearMap.ext fun p => ?_).trans (stretched_parts_eq (D.stretchedOp_eq hF' hΨ
    (D.isStarInvariant_shift hF hΦ j hF' hΨ ht hC) hε.ne') hP hH hR)
  refine conj_apply_of_eq (D.stretchEquiv hF hΦ g₂ hε.ne') ?_
  exact D.pairOp_stretchSection hF' hΨ hg hε p

include hF' hΨ ht hg in
/-- The family of the stretched metric on the sections of the metric. -/
theorem model_comapSimilarity (hC : (D.circleCalculus hF hΦ).IsStarInvariant)
    (he : letI := (pairCharts g o W).normedAddCommGroup volume
      letI := (pairCharts g o W).innerProductSpace volume
      letI := (pairCharts g₂ o W).normedAddCommGroup volume
      letI := (pairCharts g₂ o W).innerProductSpace volume
      ∀ a b, ⟪D.stretchEquiv hF hΦ g₂ hε.ne' a, D.stretchEquiv hF hΦ g₂ hε.ne' b⟫ = ε * ⟪a, b⟫)
    (y : skewCoefficients (𝓡 3) M W) (hy : y.1 = Ψ) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    letI := (pairCharts g₂ o W).normedAddCommGroup volume
    letI := (pairCharts g₂ o W).innerProductSpace volume
    ((pairRealisation g₂ o W).family.comapSimilarity (D.stretchEquiv hF hΦ g₂ hε.ne') hε he).model
        y = ε⁻¹ • (D.fibreOp hF hΦ + t • D.directionOp hF hΦ j) + D.horizontalOp hF hΦ +
          ε • D.curvatureOp hF hΦ := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let _ := (pairCharts g₂ o W).normedAddCommGroup volume
  let _ := (pairCharts g₂ o W).innerProductSpace volume
  refine Eq.trans ?_ (D.conj_pairOp_eq hF hΦ j hF' hΨ ht hg hε hC)
  exact congrArg (D.stretchEquiv hF hΦ g₂ hε.ne').symm.conj
    (((pairRealisation g₂ o W).model_apply y).trans (congrArg (pairOp g₂ o) hy))

end Gauge.FibreData

end
