/-
Velocities of solutions in orthonormal bases of the tangent spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelConditions
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Velocities in orthonormal bases of the tangent spaces

The linearised equation of a family is an isomorphism with products with vectors as further
conditions if and only if the orthogonal projections of these vectors are a basis of the tangent
space.  Its sign is given by the orientation of this basis.

## Main results

* `FurtherProofs.InstantonKnot.Family.isRegularPair_of_isInvertible`
* `FurtherProofs.InstantonKnot.Family.IsRegularPair.det_ne_zero`
* `FurtherProofs.InstantonKnot.Family.IsRegularPair.isInvertible_framedLinearization`
* `FurtherProofs.InstantonKnot.Family.IsRegularPair.sgn_withConditions`
* `FurtherProofs.InstantonKnot.Family.IsRegularPair.sgn_framedOperator`
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

private theorem det_adjoint {k : ℕ} (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    (ContinuousLinearMap.adjoint A).det = A.det := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  have h1 := congrArg Matrix.det (LinearMap.toMatrix_adjoint b b A.toLinearMap)
  rw [Matrix.det_conjTranspose, LinearMap.det_toMatrix, LinearMap.det_toMatrix] at h1
  exact h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] (P : Family F Λ) {z : Λ × (M → FormSpace)} {k : ℕ}

/-- The products with the vectors `b`. -/
private def products (l : Λ) (b : Fin k → Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    Λ × F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => (P.product l ∘L valueMap F Λ).flip (b i)

variable {P}

/-- The linearised equation is onto if it is an isomorphism with further conditions. -/
theorem isRegularPair_of_isInvertible {b : Fin k → Λ × Lp (ImaginaryForm 4) 2 T.volume}
    (h : (P.framedOperator z b).IsInvertible) : P.IsRegularPair k z := by
  obtain ⟨e, -⟩ := exists_kerEquiv h
  exact ⟨surjective_of_isInvertible h, e.symm.finiteDimensional,
    e.finrank_eq.trans finrank_euclideanSpace_fin⟩

variable (P k z) in
/-- The linear combinations of the vectors of the orthonormal basis. -/
private def frameMap : EuclideanSpace ℝ (Fin k) →L[ℝ] Λ × F.imaginaryForms.jets :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).smulRight
    (jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem frameMap_apply (a : EuclideanSpace ℝ (Fin k)) : P.frameMap z k a =
    ∑ i, a i • jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i) := by
  simp [frameMap]

private theorem pairMap_frameMap (a : EuclideanSpace ℝ (Fin k)) :
    P.pairMap z.1 (valueMap F Λ (P.frameMap z k a)) = ∑ i, a i • P.frameVector k z i := by
  rw [frameMap_apply]
  simp only [map_sum, map_smul]
  rfl

/-- The products with the vectors of a basis, in orthonormal bases. -/
private theorem products_comp_frameMap
    (w : EuclideanSpace ℝ (Fin k) →L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    P.products z.1 (fun i => w (EuclideanSpace.single i 1)) ∘L P.frameMap z k =
      ContinuousLinearMap.adjoint (innerCoordinates (P.frameVector k z) ∘L P.pairMap z.1 ∘L w) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => ?_
  have h1 : w b = ∑ i, b i • w (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr b]
    simp
  have h2 : ⟪P.pairMap z.1 (valueMap F Λ (P.frameMap z k a)), P.pairMap z.1 (w b)⟫ =
      ⟪a, innerCoordinates (P.frameVector k z) (P.pairMap z.1 (w b))⟫ := by
    rw [pairMap_frameMap, sum_inner, innerCoordinates_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).trans (mul_comm _ _)
  refine Eq.trans ?_ h2
  rw [h1, map_sum, inner_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, real_inner_smul_right]
    rfl

variable (F Λ) in
/-- The embedding for the metric of the manifold. -/
private def standardMap : Λ × F.imaginaryForms.jets →L[ℝ] PairSpace T Λ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ((toEuclidean : Λ ≃L[ℝ] _).toContinuousLinearMap.prodMap (.id ℝ _)) ∘L valueMap F Λ

variable (P k z) in
/-- The products with the vectors of the orthonormal basis, for the metric of the manifold. -/
private def frameProducts : Λ × F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun i =>
    innerSL ℝ (standardMap F Λ (jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i))) ∘L
      standardMap F Λ

variable [T2Space M] {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
  (hz : (P.problem fun _ _ => ()).IsSolution z) (h : P.IsRegularPair k z)
include hC hz h

private theorem linearIndependent_jetMap : LinearIndependent ℝ fun i : Fin k =>
    jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i) :=
  .of_comp (P.pairMap z.1 ∘L valueMap F Λ).toLinearMap (h.orthonormal hC hz).linearIndependent

private theorem injective_frameMap : Injective (P.frameMap z k) :=
  (injective_iff_map_eq_zero _).2 fun a ha => by
    have h1 : ∑ i, a i • P.frameVector k z i = 0 := by
      rw [← pairMap_frameMap, ha, map_zero, map_zero]
    exact PiLp.ext
      (Fintype.linearIndependent_iff.1 (h.orthonormal hC hz).linearIndependent a.ofLp h1)

private theorem apply_eq_zero_iff (v : Λ × F.imaginaryForms.jets) :
    P.linearEquation z v = 0 ↔ ∃ a, P.frameMap z k a = v := by
  have h1 := SetLike.ext_iff.1 (h.span_jetMap hC hz) v
  rw [Submodule.mem_span_range_iff_exists_fun] at h1
  simp only [frameMap_apply]
  exact h1.symm.trans (WithLp.equiv 2 (Fin k → ℝ)).surjective.exists

/-- The velocities which are further conditions are a basis in orthonormal coordinates. -/
theorem IsRegularPair.det_ne_zero
    {w : EuclideanSpace ℝ (Fin k) →L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume}
    (hw : (P.framedOperator z fun i => w (EuclideanSpace.single i 1)).IsInvertible) :
    (innerCoordinates (P.frameVector k z) ∘L P.pairMap z.1 ∘L w).det ≠ 0 := by
  rw [← det_adjoint, ← products_comp_frameMap]
  exact det_ne_zero_of_isInvertible (apply_eq_zero_iff hC hz h) (injective_frameMap hC hz h) hw

private theorem det_frameProducts_pos : 0 < (P.frameProducts z k ∘L P.frameMap z k).det := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let u (i : Fin k) := standardMap F Λ (jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i))
  have h1 : Injective (standardMap F Λ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.injective.comp
      (((toEuclidean : Λ ≃L[ℝ] _).injective.prodMap injective_id).comp
        (injective_id.prodMap F.imaginaryForms.injective_jetValue))
  have h2 : LinearIndependent ℝ u := (linearIndependent_jetMap hC hz h).map'
    (standardMap F Λ).toLinearMap (LinearMap.ker_eq_bot.2 h1)
  have h3 : LinearMap.toMatrix b b (P.frameProducts z k ∘L P.frameMap z k).toLinearMap =
      Matrix.gram ℝ u := by
    ext i j
    have h4 : P.frameMap z k (b j) = jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k j) := by
      rw [frameMap_apply]
      simp [b]
    rw [LinearMap.toMatrix_apply]
    show ⟪u i, standardMap F Λ (P.frameMap z k (b j))⟫ = ⟪u i, u j⟫
    rw [h4]
  refine (Matrix.posDef_gram_of_linearIndependent h2).det_pos.trans_eq ?_
  rw [← h3, LinearMap.det_toMatrix]

/-- **The linearised equation with coordinates in the tangent space** is an isomorphism. -/
theorem IsRegularPair.isInvertible_framedLinearization :
    ((P.problem fun _ _ => ()).framedLinearization z k).IsInvertible :=
  isInvertible_withConditions (apply_eq_zero_iff hC hz h) h.surjective
    (det_frameProducts_pos hC hz h).ne'

/-- **The sign** of the linearised equation with any further conditions. -/
theorem IsRegularPair.sgn_withConditions {S : Set (M → FormSpace)} (o : P.Signs S) (hS : z.2 ∈ S)
    {q : Λ × F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hq : (withConditions (P.linearEquation z) q).IsInvertible)
    {B : EuclideanSpace ℝ (Fin k) →L[ℝ] Λ × F.imaginaryForms.jets}
    (hB : ∀ i, B (EuclideanSpace.single i 1) =
      jetMap F Λ ((P.problem fun _ _ => ()).frameAt z k i)) :
    o.sgn (Ψ := Unit × EuclideanSpace ℝ (Fin k)) z (withConditions (P.linearEquation z) q) =
      o.sgn z ((P.problem fun _ _ => ()).framedLinearization z k) *
        SignType.sign (q ∘L B).det := by
  obtain rfl : B = P.frameMap z k := by
    refine ContinuousLinearMap.ext fun a => ?_
    rw [frameMap_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr a]
    simp [hB]
  have h0 := apply_eq_zero_iff hC hz h
  have h1 := det_frameProducts_pos hC hz h
  have h2 := h.isInvertible_framedLinearization hC hz
  have h3 : .fst ℝ _ _ ∘L (P.problem fun _ _ => ()).framedLinearization z k ∘L
      .inr ℝ Λ F.imaginaryForms.jets = (P.problem fun _ _ => ()).fieldOperator z := by
    rw [(isLinearization_of_isSolution hC hz).fieldOperator_eq hz.isField]
    rfl
  have h4 (L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume ×
      (Unit × EuclideanSpace ℝ (Fin k))) :
      o.sgn z L = o.signOf (⟨z, hS⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S}) L :=
    dif_pos hS
  refine (h4 _).trans ((Orientation.signOf_eq_mul_relSign o
    (z := (⟨z, hS⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S})) h3 h2 hq fun x => rfl).trans
      (congrArg₂ (· * ·) (h4 _).symm ((relSign_withConditions (q := P.frameProducts z k) (q' := q)
        h0 h2 hq h1.ne').trans ?_)))
  rw [sign_mul, sign_pos h1, one_mul]

/-- **The sign** of the linearised equation with velocities as further conditions. -/
theorem IsRegularPair.sgn_framedOperator {S : Set (M → FormSpace)} (o : P.Signs S) (hS : z.2 ∈ S)
    {w : EuclideanSpace ℝ (Fin k) →L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume}
    (hw : (P.framedOperator z fun i => w (EuclideanSpace.single i 1)).IsInvertible) :
    o.sgn z (P.framedOperator z fun i => w (EuclideanSpace.single i 1)) =
      o.sgn z ((P.problem fun _ _ => ()).framedLinearization z k) *
        SignType.sign (innerCoordinates (P.frameVector k z) ∘L P.pairMap z.1 ∘L w).det := by
  refine (h.sgn_withConditions hC hz o hS (q := P.products z.1 fun i =>
    w (EuclideanSpace.single i 1)) hw (B := P.frameMap z k) fun i => ?_).trans ?_
  · rw [frameMap_apply]
    simp
  · rw [products_comp_frameMap, det_adjoint]

end FurtherProofs.InstantonKnot.Family
