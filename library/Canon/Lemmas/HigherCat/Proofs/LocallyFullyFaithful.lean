import Canon.Lemmas.FurtherProofs.CatC.Proofs.FullyFaithfulExtension

/-!
# Maps that are fully faithful on spaces of arrows

A map of n-fold Segal spaces is fully faithful when it is a Dwyer–Kan equivalence on spaces of
arrows.  A map of complete Segal spaces is fully faithful on every space of arrows as soon as its
composite with a Dwyer–Kan equivalence is.

## Main results

* `HigherCat.fullyFaithful_iff_of_levelwise`: being fully faithful is invariant under levelwise weak
  homotopy equivalences.
* `HigherCat.locallyFullyFaithful_of_comp`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- In a commuting square of Segal spaces whose sides are levelwise weak homotopy equivalences, one
row is fully faithful exactly when the other is. -/
theorem fullyFaithful_iff_of_levelwise {X Y X' Y' : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (w : f ≫ b = a ≫ f') (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) (hX' : IsNFoldSegal X') (hY' : IsNFoldSegal Y')
    (ha : ∀ K, IsWeakEquivalence (a.app K)) (hb : ∀ K, IsWeakEquivalence (b.app K)) :
    (∀ x x', IsDwyerKanEquivalence (homSpaceMap f x x')) ↔
      ∀ x x', IsDwyerKanEquivalence (homSpaceMap f' x x') := by
  have hw : ∀ x, objMap b (objMap f x) = objMap f' (objMap a x) := fun x =>
    congrArg (fun t : X ⟶ Y' => objMap t x) w
  have key : ∀ x x', IsDwyerKanEquivalence (homSpaceMap f x x') ↔
      IsDwyerKanEquivalence (homSpaceMap f' (objMap a x) (objMap a x')) := fun x x' =>
    isDwyerKanEquivalence_homSpaceMapOfEq_iff_of isDwyerKanEquivalence_iff_of_levelwise
      w hX hY hX' hY' ha hb rfl rfl rfl rfl (hw x) (hw x') rfl rfl
  refine ⟨fun h x₀' x₁' => ?_, fun h x x' => (key x x').2 (h _ _)⟩
  have ha₀ := (ha (op (zeroIndex (n + 1)))).bijective_mapπ₀
  obtain ⟨c₀, hc₀⟩ := ha₀.2 (SSet.π₀.mk x₀')
  obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective c₀
  obtain ⟨c₁, hc₁⟩ := ha₀.2 (SSet.π₀.mk x₁')
  obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c₁
  rw [SSet.mapπ₀_mk] at hc₀ hc₁
  exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀
    isDwyerKanEquivalence_iff_of_levelwise f' hX' hY' hc₀ hc₁).1 ((key x₀ x₁).1 (h x₀ x₁))

/-- Whether a map is fully faithful on a space of arrows depends only on the components of the two
objects. -/
theorem locallyFullyFaithful_iff_of_π₀ {X Y : NUpleSimplicialSpace.{u} (n + 1 + 1)} (f : X ⟶ Y)
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) {x₀ x₁ x₀' x₁' : X.Obj}
    (h₀ : SSet.π₀.mk x₀ = SSet.π₀.mk x₀') (h₁ : SSet.π₀.mk x₁ = SSet.π₀.mk x₁') :
    (∀ u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap f x₀ x₁) u v)) ↔
      ∀ u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap f x₀' x₁') u v) := by
  obtain ⟨P, Q, F, e, d, w, kP, kQ, he, hd, hγ⟩ :=
    exists_pathMap f hX.kanComplex_level hY.kanComplex_level
  have hP : IsNFoldSegal P :=
    (isNFoldSegal_iff_of_levelwise (e 0) kP hX.kanComplex_level (he 0)).2 hX
  have hQ : IsNFoldSegal Q :=
    (isNFoldSegal_iff_of_levelwise (d 0) kQ hY.kanComplex_level (hd 0)).2 hY
  obtain ⟨γ₀, p₀, q₀⟩ := hγ x₀ x₀' h₀
  obtain ⟨γ₁, p₁, q₁⟩ := hγ x₁ x₁' h₁
  have key : ∀ i, (∀ u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap F γ₀ γ₁) u v)) ↔
      ∀ u v, IsDwyerKanEquivalence
        (homSpaceMap (homSpaceMap f (objMap (e i) γ₀) (objMap (e i) γ₁)) u v) := fun i => by
    have hev : ∀ γ, objMap (d i) (objMap F γ) = objMap f (objMap (e i) γ) :=
      fun γ => congrArg (fun t : P ⟶ Y => objMap t γ) (w i)
    refine fullyFaithful_iff_of_levelwise (a := homSpaceMap (e i) γ₀ γ₁)
      (b := homSpaceMapOfEq (d i) (hev γ₀) (hev γ₁)) ?_ (hP.homSpace _ _) (hQ.homSpace _ _)
      (hX.homSpace _ _) (hY.homSpace _ _)
      (isWeakEquivalence_homSpaceMapOfEq_app (e i) rfl rfl kP hX.kanComplex_level (he i))
      (isWeakEquivalence_homSpaceMapOfEq_app (d i) (hev γ₀) (hev γ₁) kQ hY.kanComplex_level (hd i))
    refine (homSpaceMapOfEq_comp F (d i) rfl rfl (hev γ₀) (hev γ₁) (hev γ₀) (hev γ₁)).symm.trans ?_
    exact (homSpaceMapOfEq_congr (w i) (hev γ₀) (hev γ₁) rfl rfl).trans (homSpaceMap_comp _ _ _ _)
  have k₀ := key 0
  have k₁ := key 1
  rw [p₀, p₁] at k₀
  rw [q₀, q₁] at k₁
  exact k₀.symm.trans k₁

/-- A map of complete Segal spaces is fully faithful on all spaces of arrows when its composite with
a Dwyer–Kan equivalence is. -/
theorem locallyFullyFaithful_of_comp {X Y Z : NUpleSimplicialSpace.{u} (n + 1 + 1)} {f : X ⟶ Y}
    {g : Y ⟶ Z} (hf : IsDwyerKanEquivalence f) (hX : IsNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (hZ : IsCompleteNFoldSegal Z)
    (h : ∀ x x' u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap (f ≫ g) x x') u v))
    (y y' : Y.Obj) (u v) : IsDwyerKanEquivalence (homSpaceMap (homSpaceMap g y y') u v) := by
  obtain ⟨x, hx⟩ := hf.1 y
  obtain ⟨x', hx'⟩ := hf.1 y'
  refine (locallyFullyFaithful_iff_of_π₀ g hY.1 hZ.1
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx')).1 ?_ u v
  have e := h x x'
  rw [homSpaceMap_comp] at e
  exact FurtherProofs.CatC.isDwyerKanEquivalence_homSpaceMap_of_comp (hf.2 x x')
    (hX.homSpace _ _) (isCompleteNFoldSegal_homSpace hY _ _)
    (isCompleteNFoldSegal_homSpace hZ _ _) e

end HigherCat
