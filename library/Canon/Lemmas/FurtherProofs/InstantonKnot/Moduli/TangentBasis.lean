/-
Values of forms on other bases of the tangent spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Other bases of the tangent spaces

The value of a form at a solution is its value on a positive orthonormal basis of the tangent space.
Here it is expressed by any basis which is dual to further conditions.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.exists_smoothJet_eq`: tangent vectors
  are smooth forms.
* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.framedLinearization_eq`: the linearised
  equation with coordinates.
* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.value_mul_abs_det`: the formula.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {k : ℕ} {C : ℝ≥0} (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
  (hC : F.imaginaryForms.IsEmbedded C)

include h hA hC in
/-- **Solutions of the linearised equation** are smooth and solve it at each point. -/
theorem IsRegularPoint.exists_smoothJet_eq {v : F.imaginaryForms.jets}
    (hv : P.linearEquation A v = 0) : ∃ w, F.imaginaryForms.smoothJet w = v ∧ ∀ x,
      F.deformation A (fun y => toForm (w.1 y)) x + P.deriv A (fun y => toForm (w.1 y)) x = 0 := by
  obtain ⟨L, hL, -⟩ := h
  have h1 : P.sliceDeriv hA.1 hA.2 hC 0 v = 0 :=
    (congrArg Prod.fst (linearization_apply hL hA.1 hA.2 hC ((), v))).symm.trans
      ((linearEquation_apply hL hA v).symm.trans hv)
  obtain ⟨w, rfl⟩ := Perturbation.exists_smoothJet_eq hA.1 hA.2 hC h1
  exact ⟨w, rfl, deformation_add_deriv_eq_zero hL hA.1 hA.2 hC (y := ((), w))
    ((mem_tangentSpace_iff hL hA.1 hA.2 hC).2 h1)⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include h hA in
/-- **The linearised equation with the coordinates** in the tangent space. -/
theorem IsRegularPoint.framedLinearization_eq (v : Unit × F.imaginaryForms.jets) :
    P.problem.framedLinearization ((), A) k v =
      (P.linearEquation A v.2, ((), P.frameCoordinates k A v.2)) := by
  obtain ⟨L, hL, -⟩ := h
  rw [framedLinearization_apply, hL.linearization_eq, linearEquation_apply hL hA]
  exact congrArg (fun w => ((L v).1, ((), w))) (innerCoordinates_apply _ _).symm

variable {L : Unit × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin k))}
  (hL : L.IsInvertible) (hLA : ∀ v, (L v).1 = P.linearEquation A v.2)
  {u : EuclideanSpace ℝ (Fin k) →L[ℝ] F.imaginaryForms.jets} (hu : ∀ c, L ((), u c) = (0, ((), c)))
include h hA hC hLA hu

/-- The tangent vectors in the orthonormal basis. -/
private theorem eq_frameJet (c : EuclideanSpace ℝ (Fin k)) :
    u c = P.frameJet k A (P.frameCoordinates k A (u c)) := by
  have h1 : (P.linearEquation A).prod (P.frameCoordinates k A) (u c) =
      (0, P.frameCoordinates k A (u c)) :=
    Prod.ext ((hLA ((), u c)).symm.trans (congrArg Prod.fst (hu c))) rfl
  rw [← h.inverse_apply hA hC, ← h1, (h.isInvertible_fieldOperator_prod hA hC).inverse_apply_self]

/-- The value of a form on the basis of the tangent space. -/
private theorem apply_eq_det_mul {b : Fin k → F.imaginaryForms.smoothSections}
    (hb : ∀ m, F.imaginaryForms.smoothJet (b m) = u (EuclideanSpace.single m 1))
    (Ω : SectionForm M FormSpace k) : Ω A (fun m x => toForm ((b m).1 x)) =
      (P.frameCoordinates k A ∘L u).det *
        Ω A fun m x => toForm ((P.problem.frameAt ((), A) k m).2.1 x) := by
  let e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] F.imaginaryForms.smoothSections :=
    ∑ i, (EuclideanSpace.proj i).toLinearMap.smulRight (P.problem.frameAt ((), A) k i).2
  have he (c : EuclideanSpace ℝ (Fin k)) : e c = ∑ i, c i • (P.problem.frameAt ((), A) k i).2 := by
    simp [e, LinearMap.sum_apply]
  have h1 (m : Fin k) : b m = e (P.frameCoordinates k A (u (EuclideanSpace.single m 1))) := by
    have h2 : F.imaginaryForms.smoothJet (b m) = F.imaginaryForms.smoothJet
        (e (P.frameCoordinates k A (u (EuclideanSpace.single m 1)))) := by
      refine (hb m).trans ((eq_frameJet h hA hC hLA hu _).trans ?_)
      rw [frameJet_apply, he, map_sum]
      simp only [map_smul]
    have h3 := MetricBundle.isJet_smoothJet (b m)
    rw [h2] at h3
    exact Subtype.ext (h3.section_eq (MetricBundle.isJet_smoothJet _))
  have h2 := alternatingMap_apply_comp_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    ((Ω A).compLinearMap (toForm.toLinearMap.compLeft M ∘ₗ
      F.imaginaryForms.smoothSections.subtype ∘ₗ e)) (P.frameCoordinates k A ∘L u).toLinearMap
  have h3 (m : Fin k) : e (EuclideanSpace.single m 1) = (P.problem.frameAt ((), A) k m).2 := by
    simp [he]
  simp only [OrthonormalBasis.coe_toBasis, AlternatingMap.compLinearMap_apply, Function.comp_def,
    EuclideanSpace.basisFun_apply, LinearMap.comp_apply, h3] at h2
  rw [funext h1]
  exact h2

include hL in
/-- **The value of a form** through another basis of the tangent space. -/
theorem IsRegularPoint.value_mul_abs_det {Z : Type*} [TopologicalSpace Z]
    {D : Z → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (o : Orientation D)
    {z : Z} (hz : D z = P.linearEquation A)
    {σ : Unit × (M → FormSpace) → (Unit × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin k))) → ℤ}
    (hσ : σ ((), A) (P.problem.framedLinearization ((), A) k) =
      o.signOf z (P.problem.framedLinearization ((), A) k))
    {b : Fin k → F.imaginaryForms.smoothSections}
    (hb : ∀ m, F.imaginaryForms.smoothJet (b m) = u (EuclideanSpace.single m 1))
    (Ω : SectionForm M FormSpace k) :
    P.problem.value σ (Ω.onPairs Unit) ((), A) * |(P.frameCoordinates k A ∘L u).det| =
      o.signOf z L * Ω A fun m x => toForm ((b m).1 x) := by
  have h1 := h.isInvertible hA hC
  have h2 (v : Unit × F.imaginaryForms.jets) :
      (P.problem.framedLinearization ((), A) k v).1 = (L v).1 := by
    rw [h.framedLinearization_eq hA, hLA]
  have h3 : .fst ℝ _ _ ∘L L ∘L .inr ℝ Unit F.imaginaryForms.jets = D z :=
    (ContinuousLinearMap.ext fun v => hLA ((), v)).trans hz.symm
  have h4 := Orientation.signOf_eq_mul_relSign o h3 hL h1 h2
  have h5 := WeakSpaces.relSign_eq_sign_det hL h1 h2
    (C := (ContinuousLinearMap.id ℝ Unit).prodMap (P.frameCoordinates k A ∘L u)) fun x y hxy => by
      have h5 : x = ((), u y.2) := by
        obtain ⟨e, rfl⟩ := hL
        exact e.injective (hxy.trans (hu y.2).symm)
      rw [h5, h.framedLinearization_eq hA]
      rfl
  have h6 : ((ContinuousLinearMap.id ℝ Unit).prodMap (P.frameCoordinates k A ∘L u)).det =
      (P.frameCoordinates k A ∘L u).det :=
    (LinearMap.det_prodMap LinearMap.id (P.frameCoordinates k A ∘L u).toLinearMap).trans (by
      rw [LinearMap.det_id, one_mul])
  have h7 : P.problem.value σ (Ω.onPairs Unit) ((), A) =
      σ ((), A) (P.problem.framedLinearization ((), A) k) *
        Ω A fun m x => toForm ((P.problem.frameAt ((), A) k m).2.1 x) := rfl
  have h8 : o.signOf z (P.problem.framedLinearization ((), A) k) =
      o.signOf z L * SignType.sign (P.frameCoordinates k A ∘L u).det :=
    h4.trans (congrArg _ (h5.trans (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) h6)))
  rw [h7, apply_eq_det_mul h hA hC hLA hu hb, hσ, h8, Int.cast_mul]
  have h9 := sign_mul_abs (P.frameCoordinates k A ∘L u).det
  rw [← SignType.intCast_cast] at h9
  linear_combination (o.signOf z L *
    Ω A fun m x => toForm ((P.problem.frameAt ((), A) k m).2.1 x)) * h9

end FurtherProofs.InstantonKnot.Perturbation
