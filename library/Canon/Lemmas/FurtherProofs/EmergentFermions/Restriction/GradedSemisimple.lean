/-
The graded objects are a finite semisimple 2-category.
-/
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Finite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedAdjoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedMonads
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedSums

/-!
# Graded objects are finite semisimple

The objects of a fusion 2-category which are covered by points labelled in a finite monoid form a
finite semisimple 2-category: every simple graded object receives a 1-morphism from a labelled unit.

* `FurtherProofs.EmergentFermions.isFiniteSemisimpleTwoCategory_graded`.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  [∀ a b : M, Preadditive (a ⟶ b)] {K : Type w} [Monoid K]
  (R : StepRelation (EndMonoidal MC.tensorUnit.unit) K) [R.IsAdditive] [R.HasDuals]
  {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : IsFusionTwoCategory k MC)

/-- **The graded objects are a finite semisimple 2-category.** -/
theorem isFiniteSemisimpleTwoCategory_graded [IsAlgClosed k] [Finite K]
    [LocallyLinear k (graded R hC.isLinear).Obj] :
    IsFiniteSemisimpleTwoCategory (graded R hC.isLinear).Obj k where
  isFiniteSemisimple := isFiniteSemisimple_graded R hC
  hasAdjoints := hasAdjoints_graded R hC
  hasFiniteDirectSums := hasFiniteDirectSums_graded R hC
  separableMonadsSplit := separableMonadsSplit_graded R hC
  finite_equivalenceClasses := by
    have := hC.isLinear.toLocallyLinear
    have := hC.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums
    have := hasFiniteDirectSums_graded R hC
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
    let U (l : K) : (graded R hC.isLinear).Obj := ⟨MC.tensorUnit.unit, GradedMark.unit R l⟩
    obtain ⟨T⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums (graded R hC.isLinear).Obj (Fin n)
      fun i => U (e.symm i)
    refine finite_equivalenceClasses_of_forall_exists_hom (isFiniteSemisimple_graded R hC)
      (hasAdjoints_graded R hC) T.pt fun X hX => ?_
    obtain ⟨adj, σ, hσ⟩ := X.mark.exists_adjunctions
    -- a point of `X` which is not zero
    obtain ⟨i, hi⟩ : ∃ i, ¬IsZero (X.mark.point i) := by
      by_contra! h
      refine id_nonzero (𝟙 X) (Restriction.Cell.ext (hσ.symm.trans ?_))
      exact Finset.sum_eq_zero fun i _ => by
        rw [(isZero_comp_of_right _ (h i)).eq_of_tgt (σ i) 0, zero_comp]
    let p : U (e.symm (e (X.mark.label i))) ⟶ X := ⟨X.mark.point i, fun _ j => by
      change R.IsStep (e.symm (e _)) _ _
      rw [e.symm_apply_apply]
      exact GradedMark.isStep_of_homMk_eq (X.mark.isStep i j) (Ho.homMk_congr (λ_ _))⟩
    refine ⟨T.π (e (X.mark.label i)) ≫ p, fun h => hi ?_⟩
    have hp : IsZero p := (isZero_comp_of_right (T.incl (e (X.mark.label i))) h).of_iso
      ((λ_ p).symm ≪≫ whiskerRightIso (T.unit _).symm p ≪≫ α_ _ _ _)
    exact (IsZero.iff_id_eq_zero _).2 (congrArg Restriction.Cell.val
      ((IsZero.iff_id_eq_zero _).1 hp))

end FurtherProofs.EmergentFermions
