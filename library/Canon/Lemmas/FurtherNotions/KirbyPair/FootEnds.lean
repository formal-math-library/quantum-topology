/-
The end points of a cut ribbon diagram are the legs of its coupons.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.RecolourValue

/-!
# The end points of a cut ribbon diagram

When the coupons of a ribbon diagram are cut out, the ribbons attached to them are led down to the
bottom of the cube.  So the end points of the tangle that is left are, behind those of the bottom of
the diagram, the legs of the coupons, one coupon after the other.

## Main definitions

* `FurtherNotions.KirbyPair.feet`: the legs of a coupon, in the order of their feet.

## Main results

* `FurtherNotions.KirbyPair.drop_faceEnds`: the end points of the tangle of a cut diagram.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram

noncomputable section

namespace FurtherNotions.KirbyPair

/-- The bases of ribbons attached to a coupon, in the order of their feet. -/
def feet (Γ : RibbonGraphB) (c : Fin Γ.coupons) : List (Fin Γ.ribbons × Bool) :=
  (Γ.legs c false).reverse ++ Γ.legs c true

/-- A list whose entries from the place `n` on are the images of the entries of `F` is, without its
first `n` entries, the image of `F`. -/
theorem drop_eq_map {α β : Type*} {L : List β} {F : List α} {ψ : α → β} {n : ℕ}
    (h : L.length = n + F.length) (hL : ∀ j b, F[j]? = some b → L[n + j]? = some (ψ b)) :
    L.drop n = F.map ψ := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_drop, List.getElem?_map]
  by_cases hj : j < F.length
  · rw [List.getElem?_eq_getElem hj]
    exact hL j _ (List.getElem?_eq_getElem hj)
  · rw [List.getElem?_eq_none (not_lt.1 hj), List.getElem?_eq_none (by omega)]
    rfl

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B}

/-- The bases of ribbons at a coupon and their feet are listed in the same order: entries at the
same place belong to one leg. -/
theorem forall₂_footList (τ : D.TailSystem) (c : Fin D.graph.coupons) :
    List.Forall₂ (fun b a => ∃ ℓ, D.graph.legEnd ℓ = b ∧ τ.foot ℓ = a) (feet D.graph c)
      (τ.footList c) := by
  have key : ∀ top, List.Forall₂ (fun b a => ∃ ℓ, D.graph.legEnd ℓ = b ∧ τ.foot ℓ = a)
      (D.graph.legs c top) ((List.finRange (D.graph.legs c top).length).map fun i =>
        τ.foot ⟨c, top, i⟩) := fun top => by
    conv_lhs => rw [← List.map_get_finRange (D.graph.legs c top)]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i _ => ⟨⟨c, top, i⟩, rfl, rfl⟩
  refine List.rel_append ?_ (key true)
  rw [List.map_reverse]
  exact List.rel_reverse (key false)

variable (X : D.Cutting) (hann : ∀ r, D.graph.annular r = false) {δ η : ℝ}
  (hf : X.tails.IsFine δ η) (hA : X.bottom.IsCentred) (hB : B.IsCentred)

/-- **The end points of the tangle of a cut diagram**, behind those of the bottom of the diagram. -/
theorem drop_faceEnds :
    (((X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).tangle rfl hA
      hB).toTangleB.faceEnds false).drop A.pointList.length =
      (X.order.flatMap (feet D.graph)).map fun b : Fin D.graph.ribbons × Bool =>
        (D.graph.cut.arcEquiv.symm (⟨b.1, hann b.1⟩ : {r // D.graph.annular r = false}),
          xor b.2 (D.graph.dir b.1)) := by
  let E := X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq
  have hp := X.tails.pointList_eq X.isFootOrder X.isRightFooted X.isCut.pts_eq
  have hrel : List.Forall₂ (fun b a => ∃ ℓ, D.graph.legEnd ℓ = b ∧ X.tails.foot ℓ = a)
      (X.order.flatMap (feet D.graph)) (X.order.flatMap X.tails.footList) :=
    List.rel_flatMap (R := Eq) (List.forall₂_eq_eq_eq ▸ rfl) fun c _ h => h ▸ forall₂_footList _ c
  have hlen := congrArg List.length
    (E.map_endPoint_faceEnds rfl hA hB E.graph.arcEquiv E.graph.circleEquiv false)
  rw [List.length_map, List.length_map, if_neg Bool.false_ne_true, hp, List.length_append,
    ← hrel.length_eq] at hlen
  refine drop_eq_map hlen fun j b hb => ?_
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  have hj' := hrel.length_eq ▸ hj
  obtain ⟨ℓ, hℓ, ha⟩ := hrel.get hj hj'
  have hP : (if false = true then B else X.bottom).pointList[A.pointList.length + j]? =
      some (X.tails.foot ℓ) := by
    rw [if_neg Bool.false_ne_true, hp, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj', ha]
    rfl
  rw [List.get_eq_getElem] at hℓ
  rw [← hℓ]
  have hi := congrArg Subtype.val (E.graph.arcEquiv.apply_symm_apply
    (⟨(D.graph.legEnd ℓ).1, hann _⟩ : {r // D.graph.annular r = false}))
  have key := E.faceEnds_getElem?_of_strand rfl hA hB E.graph.arcEquiv E.graph.circleEquiv
    (top := false) hP (i := E.graph.arcEquiv.symm
      (⟨(D.graph.legEnd ℓ).1, hann _⟩ : {r // D.graph.annular r = false}))
    (ε := (D.graph.legEnd ℓ).2) (by
      rw [hi]
      exact (TailSystem.cutStrand_level_legEnd hf ℓ).trans (by simp [TailSystem.foot, level]))
  rw [hi] at key
  exact key

end FurtherNotions.KirbyPair
