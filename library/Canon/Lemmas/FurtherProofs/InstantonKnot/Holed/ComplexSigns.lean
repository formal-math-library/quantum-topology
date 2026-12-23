/-
The complex signs of anti-self-dual connections over the product of a surface and a plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ComplexOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ComplexSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns

/-!
# Complex signs

If the last two vectors of a frame are parallel, then the linearised equation of anti-self-duality
is complex linear.  This orients it, and with this orientation the sign of each regular solution of
dimension zero is one.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.planeSigns`: the complex signs.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.isInvariant_planeSigns`: gauge transformations keep
  them.
* `FurtherProofs.InstantonKnot.Perturbation.sgn_planeSigns`: regular solutions of dimension zero.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace IsAlmostComplex)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Orientation

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

private theorem isAlmostComplex_of_comm {D : E →L[ℝ] F} (h : D ∘L J = J' ∘L D) :
    IsAlmostComplex J J' D := by
  rw [IsAlmostComplex, h, sub_self]
  exact zero_mem _

variable [CompleteSpace E] [CompleteSpace F] (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
  (h : ∀ z, IsAlmostComplex J J' (D z))

/-- Complex linear isomorphisms keep the complex sign. -/
private theorem sign_carried_complexOrientation {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (ha : ∀ u, J (a u) = a (J u)) (hb : ∀ v, J' (b v) = b (J' v)) {p q : ℕ}
    {L : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {z z' : Z} (hL : corner L = D z)
    (hi : L.IsInvertible) : (complexOrientation hJ hJ' h).sign z' (carried a b L) =
      (complexOrientation hJ hJ' h).sign z L :=
  (isMultiple_complexSigns (𝒟 := {D | IsAlmostComplex J J' D}) (a := a) (b := b) hJ hJ'
    (fun u => (ha u).symm) (fun v => (hb v).symm) (fun _ h => h) L (hL ▸ h z) hi).trans (one_mul _)

/-- The complex sign of a complex linear isomorphism, without parameters and conditions. -/
private theorem signOf_complexOrientation {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [Subsingleton Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ]
    {L : Λ × E →L[ℝ] F × Φ} (hi : L.IsInvertible)
    (hL : (.fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E) ∘L J = J' ∘L .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E) (z : Z) :
    (complexOrientation hJ hJ' h).signOf z L = 1 := by
  have h0 : finrank ℝ Λ = 0 := finrank_zero_of_subsingleton
  have h0' : finrank ℝ Φ = 0 := finrank_zero_of_subsingleton
  refine complexOrientation_sign_eq_one hJ hJ' h (by simp [h0]) (by simp [h0'])
    (isInvertible_bordered hi) (ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_) z
  · have h1 (y : Fin (finrank ℝ Λ) → ℝ) (e : E) : (bordered L (e, y)).1 = (L (0, e)).1 :=
      congrArg (fun l => (L (l, e)).1) (Subsingleton.elim _ _)
    exact (h1 _ _).trans ((DFunLike.congr_fun hL x.1).trans (congrArg J' (h1 _ _).symm))
  · have : IsEmpty (Fin (finrank ℝ Φ)) := h0' ▸ Fin.isEmpty
    exact Subsingleton.elim _ _

end Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

namespace Perturbation

variable {P : Perturbation F} (hP : ∀ A, F.IsConnection A → P.toFun A = 0) {C : ℝ≥0}
  (hC : F.imaginaryForms.IsEmbedded C) {A : M → FormSpace}

include hP hC in
/-- The linearised equation without a perturbation is the deformation operator. -/
theorem fieldOperator_eq_deformationOperator (hA : F.theory.IsField A) :
    P.problem.fieldOperator ((), A) = F.deformationOperator hA.1 hA.2 :=
  (fieldOperator_eq_sliceDeriv hA hC).trans (sliceDeriv_eq_deformationOperator hP hC hA.1 hA.2)

variable (hT : T.IsParallelVector 2) (hT' : T.IsParallelVector 3)

include hP hC in
private theorem fieldOperator_comp_jetTurn (hA : F.theory.IsField A) :
    P.problem.fieldOperator ((), A) ∘L F.jetTurn hT hT' =
      quarterTurn.compLpL 2 T.volume ∘L P.problem.fieldOperator ((), A) := by
  have h := fieldOperator_eq_deformationOperator hP hC hA
  exact (congrArg (· ∘L _) h).trans ((F.deformationOperator_comp_jetTurn hT hT' hA.1 hA.2).trans
    (congrArg (_ ∘L ·) h.symm))

include hP hC in
/-- The linearised equations are complex linear. -/
theorem isAlmostComplex_fieldOperator (z : Unit × (M → FormSpace)) :
    IsAlmostComplex (F.jetTurn hT hT') (quarterTurn.compLpL 2 T.volume)
      (P.problem.fieldOperator z) := by
  obtain ⟨⟨⟩, A⟩ := z
  by_cases hA : F.theory.IsField A
  · exact isAlmostComplex_of_comm (fieldOperator_comp_jetTurn hP hC hT hT' hA)
  · have h : P.problem.fieldOperator ((), A) = 0 := if_neg hA
    exact h ▸ isAlmostComplex_of_comm
      ((ContinuousLinearMap.zero_comp _).trans (ContinuousLinearMap.comp_zero _).symm)

/-- **The complex signs** of the linearised equations without a perturbation, if the last two
vectors of the frame are parallel. -/
def planeSigns (S : Set (M → FormSpace)) : (P.family Unit).Signs S :=
  complexOrientation (comp_self_of_jetValue quarterTurn_comp_self (F.jetValue_jetTurn hT hT'))
    (compLpL_comp_self quarterTurn_comp_self)
    fun z => isAlmostComplex_fieldOperator hP hC hT hT' z.1

variable {S : Set (M → FormSpace)}

/-- Gauge transformations keep the complex signs. -/
theorem isInvariant_planeSigns : (planeSigns hP hC hT hT' S).IsInvariant :=
  fun g _ _ _ _ _ _ _ hL hi => sign_carried_complexOrientation _ _ _ (fun K =>
    F.imaginaryForms.injective_jetValue <| by
      rw [F.jetValue_jetTurn, Family.jetValue_conjugateJets, Family.jetValue_conjugateJets,
        F.jetValue_jetTurn, QuaternionBundle.quarterTurn_conjugateLp])
    (QuaternionBundle.quarterTurn_conjugateLp g.1) hL hi

/-- **Regular anti-self-dual connections of dimension zero** have the complex sign one. -/
theorem sgn_planeSigns (hA : A ∈ S) (hf : F.theory.IsField A) (hr : P.problem.IsRegular ((), A)) :
    (planeSigns hP hC hT hT' S).sgn ((), A) (P.problem.linearization ((), A)) = 1 := by
  obtain ⟨L, hL, hi⟩ := hr
  rw [hL.linearization_eq]
  refine (dif_pos hA).trans (signOf_complexOrientation _ _ _ hi ?_ _)
  have h := fieldOperator_comp_jetTurn hP hC hT hT' hf
  rwa [hL.fieldOperator_eq hf] at h

end Perturbation

end FurtherProofs.InstantonKnot
