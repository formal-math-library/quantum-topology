import Canon.Lemmas.HigherCat.LoopClasses

/-!
# Components of homotopy fibre products over connected legs

Over connected legs the components of a homotopy fibre product are the double cosets of the
morphisms between two fixed images by the images of the morphisms of the legs.

## Main results

* `HigherCat.exists_doubleCoset_map`: the double cosets.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace HigherCat

variable {A B C : SSet.{u}} (a : A ⟶ C) (b : B ⟶ C) [SSet.KanComplex A] [SSet.KanComplex B]
  [SSet.KanComplex C] [Subsingleton (SSet.π₀ A)] [Subsingleton (SSet.π₀ B)]

/-- **Over connected legs the components of a homotopy fibre product are double cosets.** -/
theorem exists_doubleCoset_map (x : A _⦋0⦌) (y : B _⦋0⦌) :
    ∃ Φ : (hoVertex (a.app _ x) ⟶ hoVertex (b.app _ y)) → SSet.π₀ (hoPullback a b),
      Function.Surjective Φ ∧
        (∀ (v : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ v = x)
          (hy : (hoPullback.snd a b).app _ v = y), Φ (pathClass v hx hy) = SSet.π₀.mk v) ∧
        ∀ m m', Φ m = Φ m' ↔ ∃ (α : hoVertex x ⟶ hoVertex x) (β : hoVertex y ⟶ hoVertex y),
          m ≫ (hoMap b).map β = (hoMap a).map α ≫ m' := by
  choose w hwx hwy hw using fun m : hoVertex (a.app _ x) ⟶ hoVertex (b.app _ y) =>
    exists_pathClass_eq (a := a) (b := b) m
  have key : ∀ (v : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ v = x)
      (hy : (hoPullback.snd a b).app _ v = y),
      SSet.π₀.mk (w (pathClass v hx hy)) = SSet.π₀.mk v := fun v hx hy =>
    SSet.π₀.sound (nonempty_edge_of_pathClass_eq (hwx _) (hwy _) hx hy (hw _)).some
  refine ⟨fun m => SSet.π₀.mk (w m), fun s => ?_, key, fun m m' => ?_⟩
  · obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
    obtain ⟨v', hx, hy, hv⟩ := exists_legs_of_connected (a := a) (b := b) x y v
    exact ⟨pathClass v' hx hy, (key v' hx hy).trans hv.symm⟩
  · change SSet.π₀.mk (w m) = SSet.π₀.mk (w m') ↔ _
    refine (π₀_mk_eq_iff_pathClass (hwx m) (hwy m) (hwx m') (hwy m')).trans
      (exists₂_congr fun α β => ?_)
    rw [hw m]
    exact ⟨fun h => h.trans (congrArg (_ ≫ ·) (hw m')),
      fun h => h.trans (congrArg (_ ≫ ·) (hw m')).symm⟩

end HigherCat

end
