import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Identifications with suspension along a section

For a section `s` of the first corner of the suspension squares of a stable ∞-category, the
identifications of an endofunctor of the homotopy category with suspension are exactly its
isomorphisms with the suspension functor `e ∘ s` (compare Lurie, *Higher algebra*, §1.1.2).

## Main definitions

* `InfinityCat.suspensionIsoEquivOfSection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- For a section `s` of the first corner of suspension squares, an identification of `S` with
suspension is the same as an isomorphism of `S` with the suspension functor `e ∘ s` on the
homotopy category. -/
def suspensionIsoEquivOfSection (hC : IsStableCategory C)
    {s : C ⟶ (suspensionDiagrams C : SSet.{u})} (hs : s ≫ suspensionSource C = 𝟙 C)
    (S : hoFunctor.obj C ⥤ hoFunctor.obj C) :
    SuspensionIso C S ≃ (S ≅ (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor) :=
  have := isEquivalence_hoFunctor_suspensionSource hC
  let G := (hoFunctor.map s).toFunctor
  have e₀ : G ⋙ (hoFunctor.map (suspensionSource C)).toFunctor = 𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    rfl
  have : (G ⋙ (hoFunctor.map (suspensionSource C)).toFunctor).IsEquivalence := e₀ ▸ inferInstance
  have : G.IsEquivalence :=
    Functor.isEquivalence_of_comp_right G (hoFunctor.map (suspensionSource C)).toFunctor
  have e₁ : G ⋙ (hoFunctor.map (suspensionTarget C)).toFunctor =
      (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor := by
    rw [Functor.map_comp, Cat.Hom.comp_toFunctor]
  (suspensionIsoEquiv hC S).trans <| (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ (hoFunctor.obj C)).obj G)).isoEquiv.trans
    (Iso.isoCongr ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso e₀) S ≪≫ S.leftUnitor) (eqToIso e₁))

end InfinityCat
