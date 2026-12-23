import Canon.Lemmas.HigherCat.PartTwoMorphisms
import Canon.Lemmas.HigherCat.Proofs.LocallyFullyFaithful

/-!
# Maps that are equivalences on 2-morphisms

A map of multi-fold Segal spaces is an equivalence on 2-morphisms if it is a Dwyer–Kan equivalence
on the space of 2-morphisms between any two 1-morphisms.  Levelwise weak equivalences and parts that
are full on 2-morphisms may be put in front of such a map.

## Main results

* `HigherCat.IsFullOnTwoMorphisms.whiskerRight`: parts in a higher universe.
* `HigherCat.isDwyerKanEquivalence_twoMorphisms_comp`,
  `HigherCat.isDwyerKanEquivalence_twoMorphisms_isIso_comp`: composites.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The lift of a union of components to a higher universe is one. -/
theorem IsComponentwiseMono.uliftFunctor_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : IsComponentwiseMono f) : IsComponentwiseMono (SSet.uliftFunctor.{v}.map f) :=
  ⟨fun L _ _ h ↦ ULift.ext _ _ (hf.1 L (congrArg ULift.down h)), fun L s w ⟨t, ht⟩ ↦
    have ⟨r, hr⟩ := hf.2 L s.down w ⟨t.down, congrArg ULift.down ht⟩
    ⟨ULift.up r, ULift.ext _ _ hr⟩⟩

/-- The lift of a part that is full on 2-morphisms is full on 2-morphisms. -/
theorem IsFullOnTwoMorphisms.whiskerRight {n : ℕ} {Z X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {σ : Z ⟶ X} (h : IsFullOnTwoMorphisms σ) :
    IsFullOnTwoMorphisms (Functor.whiskerRight σ SSet.uliftFunctor.{v}) :=
  fun K c hc ↦
    have ⟨r, hr⟩ := h K c.down fun j ↦
      have ⟨t, ht⟩ := hc j
      ⟨t.down, congrArg ULift.down ht⟩
    ⟨ULift.up r, ULift.ext _ _ hr⟩

/-- A levelwise weak equivalence followed by a map that is an equivalence on spaces of 2-morphisms
is one. -/
theorem isDwyerKanEquivalence_twoMorphisms_comp {n : ℕ}
    {X Y Z : NUpleSimplicialSpace.{u} (n + 1 + 1)} {a : X ⟶ Y} {f : Y ⟶ Z}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (ha : ∀ K, IsWeakEquivalence (a.app K)) (hZ : IsNFoldSegal Z)
    (hf : ∀ x y u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap f x y) u v)) (x y : X.Obj)
    (u v) : IsDwyerKanEquivalence (homSpaceMap (homSpaceMap (a ≫ f) x y) u v) := by
  suffices h : IsDwyerKanEquivalence (homSpaceMap (homSpaceMap a x y ≫ homSpaceMap f _ _) u v) by
    rw [homSpaceMap_comp]
    exact h
  rw [homSpaceMap_comp]
  exact .comp_of_isNFoldSegal (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj kX _ _) _ _)
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj kY _ _) _ _)
    fun K ↦ isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl (kanComplex_homSpace_obj kX _ _)
      (kanComplex_homSpace_obj kY _ _)
      (fun K ↦ isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl kX kY ha K) K)
    (hf _ _ _ _) ((hZ.homSpace _ _).homSpace _ _)

/-- An isomorphism on spaces of 2-morphisms followed by a map that is an equivalence on these is an
equivalence on these. -/
theorem isDwyerKanEquivalence_twoMorphisms_isIso_comp {n : ℕ}
    {X Y Z : NUpleSimplicialSpace.{u} (n + 1 + 1)} (σ : X ⟶ Y) {f : Y ⟶ Z}
    (hf : ∀ x y u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap f x y) u v)) (x y : X.Obj)
    (u v) [IsIso (homSpaceMap (homSpaceMap σ x y) u v)] :
    IsDwyerKanEquivalence (homSpaceMap (homSpaceMap (σ ≫ f) x y) u v) := by
  suffices h : IsDwyerKanEquivalence (homSpaceMap (homSpaceMap σ x y ≫ homSpaceMap f _ _) u v) by
    rw [homSpaceMap_comp]
    exact h
  rw [homSpaceMap_comp]
  exact .isIso_comp _ (hf _ _ _ _)

end HigherCat
