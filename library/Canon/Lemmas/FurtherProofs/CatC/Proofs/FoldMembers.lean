import Canon.Lemmas.FurtherProofs.CatC.HomFunctors

/-!
# Members of 1-morphisms

Functors into categories of families of 1-morphisms are known by their members.

## Main results

* `FurtherProofs.CatC.HomFunctor.postcompIso`: functors on 1-morphisms commute with composition.
* `FurtherProofs.CatC.IsFold.nonempty_iso`: functors with isomorphic members are isomorphic.
* `FurtherProofs.CatC.IsFold.exists_iso`: there are 1-morphisms with given members.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂ u

namespace FurtherProofs.CatC

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Functors on the 1-morphisms commute with composition, naturally in the first factor. -/
def HomFunctor.postcompIso {R : B → C → Prop} (P : HomFunctor B C R) {a b c : B} {a' b' c' : C}
    (ha : R a a') (hb : R b b') (hc : R c c') (g : b ⟶ c) :
    P.functor ha hb ⋙ postcomp a' ((P.functor hb hc).obj g) ≅ postcomp a g ⋙ P.functor ha hc :=
  NatIso.ofComponents (fun f => P.compIso ha hb hc f g) fun φ => P.compIso_left ha hb hc φ g

namespace IsFold

variable {e : B} {e' : C} {ι : Type u} {S : Set ι} {R : ι → B → C → Prop}
  {P : ∀ j, HomFunctor B C (R j)} {T : B → C → Prop} {G : HomFunctor B C T} {a b : B}
  {a' b' : ι → C}

/-- Functors with isomorphic members are isomorphic. -/
theorem nonempty_iso (h : IsFold e e' S P G) (ha : ∀ j, R j a (a' j)) (hb : ∀ j, R j b (b' j))
    {X : Type*} [Category* X] {F F' : X ⥤ (a ⟶ b)}
    (k : ∀ j, Nonempty (F ⋙ (P j).functor (ha j) (hb j) ≅ F' ⋙ (P j).functor (ha j) (hb j))) :
    Nonempty (F ≅ F') := by
  have := h.isEquivalence ha hb
  exact ⟨Functor.fullyFaithfulCancelRight (Functor.pi' fun j => (P j).functor (ha j) (hb j))
    (NatIso.pi' fun j => (k j).some)⟩

/-- There are 1-morphisms with given members. -/
theorem exists_iso (h : IsFold e e' S P G) (ha : ∀ j, R j a (a' j)) (hb : ∀ j, R j b (b' j))
    (u : ∀ j, a' j ⟶ b' j) :
    ∃ f : a ⟶ b, ∀ j, Nonempty (((P j).functor (ha j) (hb j)).obj f ≅ u j) := by
  have := h.isEquivalence ha hb
  let k := (Functor.pi' fun j => (P j).functor (ha j) (hb j)).objObjPreimageIso u
  exact ⟨_, fun j => ⟨(Pi.eval _ j).mapIso k⟩⟩

end IsFold

end FurtherProofs.CatC
