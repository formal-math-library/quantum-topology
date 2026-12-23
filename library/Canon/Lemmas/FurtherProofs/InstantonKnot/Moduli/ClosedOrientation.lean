/-
Two orientations of the solutions on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange

/-!
# Orientations over closed manifolds

All connections over a closed four-manifold are joined by lines.  So two orientations of the
linearised equations agree up to one sign, and so do the integrals of all forms.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.exists_integral_eq_mul`: **one sign for all forms**.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F}

/-- **Integrals with two orientations** over a closed manifold agree up to one sign. -/
theorem Perturbation.exists_integral_eq_mul (o o' : (P.family Unit).Signs univ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ {k : ℕ}, (∀ A, F.IsSolution P.toFun A → P.IsRegularPoint k A) →
      ∀ (K : Set (Unit × (M → FormSpace))) [P.problem.IsInvariant K]
        (Ω : PairForm Unit M FormSpace k),
          P.problem.integral K o'.sgn Ω = s * P.problem.integral K o.sgn Ω := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨s, hs, h⟩ := exists_isTurned hC (fun _ _ => mem_univ _) o o'
  refine ⟨s, hs, fun {k} hreg K _ Ω => (integral_congr_ae (.of_forall fun q => ?_)).trans
    (integral_const_mul (s : ℝ) _)⟩
  set z := q.exists_mk_eq.choose
  let y : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ} := ⟨((), z.field), mem_univ _⟩
  have h0 := hreg _ (isSolution_of_problem z.isSolution)
  let L := P.problem.framedLinearization ((), z.field) k
  have h1 : .fst ℝ _ _ ∘L L ∘L .inr ℝ Unit F.imaginaryForms.jets =
      P.problem.fieldOperator ((), z.field) := by
    obtain ⟨L', hL, -⟩ := h0
    rw [hL.fieldOperator_eq z.isSolution.isField, ← hL.linearization_eq]
    rfl
  have h2 : o'.signOf y L = s * o.signOf y L :=
    Eq.trans (congrArg (o'.sign y) (ContinuousLinearMap.ext fun _ => rfl))
      ((h z.field (mem_univ _) z.isSolution.isField.1).sign_carried ((corner_bordered _).trans h1)
        (isInvertible_bordered (h0.isInvertible z.isSolution.isField hC)))
  have h3 (o : (P.family Unit).Signs univ) : o.sgn ((), z.field) L = o.signOf y L :=
    dif_pos (mem_univ _)
  refine Eq.trans (congrArg (fun t : ℤ => (t : ℝ) * Ω ((), z.field) _)
    ((h3 o').trans (h2.trans (congrArg (s * ·) (h3 o).symm)))) ?_
  rw [Int.cast_mul, mul_assoc]
  rfl

end FurtherProofs.InstantonKnot
