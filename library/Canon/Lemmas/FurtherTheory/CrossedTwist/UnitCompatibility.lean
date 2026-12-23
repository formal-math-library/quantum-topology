/-
Functors of braided crossed categories and the translation by the unit element.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Values

/-!
# The translation by the unit element

The translation by `1` of a braided `G`-crossed category is isomorphic to the identity functor. A
functor of braided `G`-crossed categories carries this isomorphism to the one of its target, and
the twist of an extension by a normalised cocycle has the isomorphism of the extension.

* `FurtherTheory.CrossedTwist.map_unitIso`: compatibility of a functor with the two isomorphisms.
* `FurtherTheory.CrossedTwist.unitIso_cocycleTwist`: the isomorphism of a twist.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat

universe w v v' u u' t

/-- A functor of braided crossed categories carries the isomorphism between the translation by `1`
and the identity to the one of its target. -/
theorem map_unitIso {k : Type w} [Field k] {G : Type t} [Group G]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {D' : Type u'} [Category.{v'} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    {S : BraidedGCrossed k G D} {S' : BraidedGCrossed k G D'} (F : BraidedGCrossed.Hom S S')
    (X : D) :
    F.functor.map (S.action.unitIso.hom.app X) =
      (F.η 1).hom.app X ≫ S'.action.unitIso.hom.app (F.functor.obj X) := by
  have key : ∀ (m : G) (hm : m = 1),
      (F.η m).hom.app X ≫ (S'.action.congrIso hm).hom.app (F.functor.obj X) =
        F.functor.map ((S.action.congrIso hm).hom.app X) ≫ (F.η 1).hom.app X := by
    rintro m rfl
    simp [GroupAction.congrIso]
  refine (S'.action.F 1).map_injective ?_
  rw [← cancel_epi ((F.η 1).hom.app ((S.action.F 1).obj X)), Functor.map_comp,
    GroupAction.map_unitIso_hom_app, NatTrans.comp_app, reassoc_of% (F.η_γ 1 1 X),
    key _ (one_mul 1)]
  refine ((F.η 1).hom.naturality (S.action.unitIso.hom.app X)).symm.trans ?_
  change F.functor.map ((S.action.F 1).map (S.action.unitIso.hom.app X)) ≫ _ = _
  rw [GroupAction.map_unitIso_hom_app, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rfl

/-- The translation by `1` of a twisted extension is identified with the identity as before. -/
theorem unitIso_cocycleTwist {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L)
    {ω : G → G → G → kˣ} (hω : IsNormalizedMulCocycle₃ ω) (X : E.extension.total.carrier) :
    (E.cocycleTwist ω hω).extension.total.crossed.action.unitIso.hom.app X =
      E.extension.total.crossed.action.unitIso.hom.app X := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  exact twistCrossed_unitIso E.extension.total.crossed hω X

end FurtherTheory.CrossedTwist
