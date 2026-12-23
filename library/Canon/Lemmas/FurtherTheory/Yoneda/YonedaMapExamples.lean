import Canon.Lemmas.FurtherTheory.Yoneda.EvaluationExists
import Canon.Lemmas.FurtherTheory.Yoneda.MonoidTwistedArrows
import Mathlib.Data.Sign.Basic

/-!
# A Yoneda map remembers the identification

Over the monoid of signs `{-1, 0, 1}` multiplication by `1` and by `-1` give two identifications
of the twisted arrows with the fibration of maps, and a Yoneda map for one is none for the other.
Multiplication by `0` is a map over the base and no identification, so it has no Yoneda map.

## Main results

* `FurtherTheory.exists_isYonedaMap_not_isYonedaMap`
* `FurtherTheory.exists_forall_not_isYonedaMap`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace FurtherTheory

open InfinityFoundations
open MonoidTwistedArrows (C yoneda translate translate_proj vertex middle_vertex)

/-- Base change does not change classes. -/
theorem valueClass_baseChange {B B' : SSet.{w + 1}} (G : B' ⟶ B) (F : B ⟶ kanComplexNerve.{w})
    (v : (classifiedFibration (G ≫ F)) _⦋0⦌) :
    valueClass ((classifiedFibration.baseChange G F).app _ v) = valueClass v :=
  congrArg (fun z => InfinityCat.altSliceUnder.edge z ≫ InfinityCat.componentsMap)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show classifiedFibration.baseChange G F ≫ pullback.snd F pointedSpacesProjection =
          pullback.snd (G ≫ F) pointedSpacesProjection from
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)) (op ⦋0⦌)) v)

/-- Vertices of a pullback are equal when their two projections are. -/
theorem pullback_vertex_ext {X Y Z : SSet.{w}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {v v' : (pullback f g) _⦋0⦌}
    (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ v')
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ v') : v = v' := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    refine SSet.yonedaEquiv.injective ?_
  · refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    exact (congrArg ((pullback.fst f g).app _) (Equiv.apply_symm_apply _ _)).trans
      (h₁.trans (congrArg ((pullback.fst f g).app _) (Equiv.apply_symm_apply _ _)).symm)
  · refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    exact (congrArg ((pullback.snd f g).app _) (Equiv.apply_symm_apply _ _)).trans
      (h₂.trans (congrArg ((pullback.snd f g).app _) (Equiv.apply_symm_apply _ _)).symm)

/-- The signs, one universe up. -/
abbrev Signs : Type w := ULift.{w} SignType

/-- A small infinity-category with a Yoneda embedding, two identifications of its twisted arrows,
and a Yoneda map for the first that is none for the second. -/
theorem exists_isYonedaMap_not_isYonedaMap :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (j : C ⟶ presheaves.{w} C)
      (χ χ' : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j))
      (φ : mapsFromRepresentables j ⟶ classifiedFibration (InfinityFoundations.evaluation C)),
      (∀ n, Small.{w} (C.obj n)) ∧ IsYonedaEmbedding j ∧
        InfinityCat.IsEquivalenceOver (twistedDiagonal C)
          (classifiedFibration.proj (adjointFunctor j)) χ ∧
        InfinityCat.IsEquivalenceOver (twistedDiagonal C)
          (classifiedFibration.proj (adjointFunctor j)) χ' ∧
        IsYonedaMap j χ φ ∧ ¬ IsYonedaMap j χ' φ := by
  let M := Signs.{w}
  let m : M := ULift.up (-1)
  have hm : Function.Injective (m * ·) := fun x y h => by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    have h' : (-1 : SignType) * x = -1 * y := congrArg ULift.down h
    revert h'
    cases x <;> cases y <;> decide
  have h₁ := MonoidTwistedArrows.isEquivalenceOver_translate M (m := 1)
    (fun _ _ h => by simpa using h)
  have h₂ := MonoidTwistedArrows.isEquivalenceOver_translate M hm
  have hj := MonoidTwistedArrows.isYonedaEmbedding_yoneda M
  obtain ⟨φ, hφ⟩ := exists_isYonedaEvaluation_of_over (yoneda M) (translate_proj M 1)
  refine ⟨C M, inferInstance, yoneda M, translate M 1, translate M m, φ,
    MonoidTwistedArrows.small_obj, hj, h₁, h₂, ⟨hj, h₁, hφ.1, hφ.2⟩, fun h => ?_⟩
  have key : ∀ χ : edgewiseSubdivision.obj (C M) ⟶
      classifiedFibration (adjointFunctor (yoneda M)),
      InfinityCat.AreNaturallyEquivalentOver
        (classifiedFibration.proj (InfinityFoundations.evaluation (C M)))
        (mapsFromRepresentables.ofArrows (yoneda M) ≫ φ)
        (χ ≫ classifiedFibration.baseChange ((C M).op ◁ yoneda M)
          (InfinityFoundations.evaluation (C M))) →
      valueClass (χ.app _ (vertex (1 : M))) =
        valueClass ((mapsFromRepresentables.ofArrows (yoneda M) ≫ φ).app _ (vertex (1 : M))) :=
    fun χ hχ => (valueClass_baseChange ((C M).op ◁ yoneda M) _ _).symm.trans
      (valueClass_eq_of_areNaturallyEquivalentOver (χ := 𝟙 _) (Category.id_comp _) hχ
        (vertex (1 : M))).symm
  have e := MonoidTwistedArrows.valueClass_translate_injective M
    ((key _ hφ.2).trans (key _ h.restriction).symm)
  rw [middle_vertex] at e
  exact absurd (congrArg ULift.down e) (by decide)

/-- A small infinity-category with a Yoneda embedding and a map over the base from its twisted
arrows that has no Yoneda map. -/
theorem exists_forall_not_isYonedaMap :
    ∃ (C : SSet.{w + 1}) (_ : Quasicategory C) (j : C ⟶ presheaves.{w} C)
      (χ : edgewiseSubdivision.obj C ⟶ classifiedFibration (adjointFunctor j)),
      (∀ n, Small.{w} (C.obj n)) ∧ IsYonedaEmbedding j ∧
        χ ≫ classifiedFibration.proj (adjointFunctor j) = twistedDiagonal C ∧
        (∃ φ, IsYonedaEvaluation j χ φ) ∧ ∀ φ, ¬ IsYonedaMap j χ φ := by
  let M := Signs.{w}
  let z : M := ULift.up 0
  refine ⟨C M, inferInstance, yoneda M, translate M z, MonoidTwistedArrows.small_obj,
    MonoidTwistedArrows.isYonedaEmbedding_yoneda M, translate_proj M z,
    exists_isYonedaEvaluation_of_over (yoneda M) (translate_proj M z), fun φ h => ?_⟩
  obtain ⟨-, g, -, hg, -⟩ := h.exhibits
  have hz : ∀ x : M, (translate M z).app (op ⦋0⦌) (vertex x) =
      (translate M z).app (op ⦋0⦌) (vertex (1 : M)) := fun x => by
    refine pullback_vertex_ext (Subsingleton.elim _ _) ?_
    refine (MonoidTwistedArrows.translate_snd_app M z (vertex x)).trans
      (Eq.trans ?_ (MonoidTwistedArrows.translate_snd_app M z (vertex (1 : M))).symm)
    · refine congrArg _ (ComposableArrows.ext₀ ?_)
      exact congrArg (MonoidTwistedArrows.element M)
        ((congrArg (z * ·) (middle_vertex x)).trans (ULift.ext _ _ (zero_mul x.down)) |>.trans
          ((congrArg (z * ·) (middle_vertex (1 : M))).trans
            (ULift.ext _ _ (zero_mul (1 : M).down))).symm)
  have key : ∀ x : M, valueClass ((translate M 1).app _ (vertex x)) =
      valueClass ((translate M 1).app _ (g.app _ ((translate M z).app _ (vertex x)))) := fun x =>
    valueClass_eq_of_areNaturallyEquivalentOver (translate_proj M 1) hg (vertex x)
  have e := MonoidTwistedArrows.valueClass_translate_injective M
    (((key z).trans (by rw [hz])).trans (key 1).symm)
  rw [middle_vertex, middle_vertex] at e
  exact absurd (congrArg ULift.down e) (by decide)

end FurtherTheory
