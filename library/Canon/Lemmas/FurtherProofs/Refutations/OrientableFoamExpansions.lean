import Canon.Lemmas.StatementNotions.WFoam.NonEvenDuflo
import Canon.Lemmas.WFoam.Classify.Equivalence
import Canon.Lemmas.WFoam.Structure.VertexAutUnique
import Mathlib.Algebra.Field.ULift

/-!
# The printed claim on expansions of orientable w-foams

Theorem 4.23 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, puts the
group-like, v-small homomorphic expansions of the orientable w-foams in bijection with all solutions
`(F, a)` of the Kashiwara–Vergne problem, with `F` attached to the value on the vertex.

**The witness.** A cap with a wen at its end is a cap again, so the value of an expansion on the cap
is fixed by wenjugation and has even wheels only. By the equation between the values on the vertex
and on the cap, the series `a` of the attached solution is even too. But the coefficient of `x ^ 3`
in `a` can have any value in the Kashiwara–Vergne problem (`KV.exists_isDufloFunction_not_even`),
and a solution for which it is not zero is attached to no expansion. This is so over every field of
characteristic zero.

The theorem is true for the operations that its printed proof uses:
`FurtherProofs.expansions_wTFo_equiv_solutions_of_operations`.

## Main results

* `FurtherProofs.exists_isSolution_forall_not_attached`: the solution without an expansion.
* `FurtherProofs.not_expansions_wTFo_equiv_solutions`: the theorem as printed, in our formal reading, has a counterexample in Lean.
-/

universe u

open KV

namespace FurtherProofs

open WFoamB

/-- If an expansion commutes with all operations of the orientable w-foams, then the derivation
attached to its value on the vertex has an even Duflo function. -/
theorem even_of_isVertexTangentialAut {K : Type*} [Field K] [CharZero K]
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    (hv : ArrowSpace.IsVSmall K true Z) {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    (hV : ArrowSpace.IsVertexValue K true Z V) {L : tder K 2} (hL : IsVertexTangentialAut V L)
    {a : PowerSeries K} (ha : IsDufloFunction L a) : PowerSeries.evalNegHom a = a := by
  have hc := ArrowSpace.IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
    ArrowSpace.isOnSkeleton_capGen (hg (capGen true).1 (capGen true).2)
  have hs : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z :=
    ⟨hZ.1, fun β x _ => hZ.2 β x⟩
  obtain ⟨p, h, -, hp⟩ := exists_corresponds_solution hc hv (hs.series_equations hg)
  obtain ⟨V', -, hV', hL', -⟩ := id h
  obtain rfl := ArrowSpace.eq_of_isVertexValue hV hV'
  obtain rfl := StrandWords.isVertexTangentialAut_unique hL hL'
  obtain rfl := eq_of_isDufloFunction ha hp
  exact hZ.evalNegHom_eq hg hv h hp

/-- **The solution without an expansion**, over every field of characteristic zero. -/
theorem exists_isSolution_forall_not_attached (K : Type*) [Field K] [CharZero K] :
    ∃ p : tder K 2 × PowerSeries K, IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
      PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0 ∧
        ∀ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
          IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
            ArrowSpace.IsVSmall K true Z → ∀ V, ArrowSpace.IsVertexValue K true Z V →
              ¬ IsVertexTangentialAut V p.1 := by
  obtain ⟨p, hL, ha, h0, h1, hne⟩ := exists_isDufloFunction_not_even K
  exact ⟨p, hL, ha, h0, h1, fun Z ⟨hZ, hg, hv⟩ V hV h =>
    hne (even_of_isVertexTangentialAut hZ hg hv hV h ha)⟩

/-- **Theorem 4.23 of Bar-Natan–Dancso as printed, in our formal reading, fails in Lean**: no bijection from the expansions that
commute with all operations to all solutions attaches the solutions to the values on the vertex. -/
theorem not_expansions_wTFo_equiv_solutions :
    ¬ ∀ {K : Type u} [Field K] [CharZero K],
      (∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
          IsHomomorphicExpansionO K Z ∧ ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
              IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
                ArrowSpace.IsVSmall K true Z} ≃
            {p : KV.tder K 2 × PowerSeries K // KV.IsSolution p.1 ∧ KV.IsDufloFunction p.1 p.2 ∧
              PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0},
          ∀ Z, ∃ (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) (c : KV.Ass K (Fin 1)),
            ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
              ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
                (GradedCompletion.exp
                  (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
                (ArrowSpace.capValue K true Z.1) ∧
              ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
                (-2 : K) • GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 1)) k c := by
  intro h
  have : CharZero (ULift.{u} ℚ) := algebraRat.charZero _
  obtain ⟨-, e, he⟩ := h (K := ULift.{u} ℚ)
  obtain ⟨p, hL, ha, h0, h1, hno⟩ := exists_isSolution_forall_not_attached (ULift.{u} ℚ)
  obtain ⟨V, -, hV, hVL, -⟩ := he (e.symm ⟨p, hL, ha, h0, h1⟩)
  rw [e.apply_symm_apply] at hVL
  exact hno _ (e.symm ⟨p, hL, ha, h0, h1⟩).2 V hV hVL

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
