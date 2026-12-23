import Canon.Other.Proofs.Lemmas.Topology.CyclicCutCover
import Canon.Published2.Covering.CyclicCut

/-!
# Infinite cyclic covers by cutting and pasting

A cut of a space in the proofs on infinite cyclic covers is an official cut, and the cover that the
proofs build from it as a fibre bundle with fibre `ℤ` is the official cover, which is glued together
from the copies of the two pieces. The homeomorphism lies over the space, takes the copies with the
number `i` to the sheets with the label `i`, and carries the official covering transformation to the
one of the proofs.

## Main definitions and results

* `Published2.Links.Covering.cutEquiv`: the cuts of a space are the same.
* `Published2.Links.Covering.coverHomeomorph`: so are their infinite cyclic covers.
* `Published2.Links.Covering.proj_coverHomeomorph`,
  `Published2.Links.Covering.coverHomeomorph_shift`
* `Published2.Links.Covering.localTriv_coverHomeomorph_piece`,
  `Published2.Links.Covering.localTriv_coverHomeomorph_collar`
-/

noncomputable section

open Set Topology

namespace Published2.Links.Covering

variable {X : Type} [TopologicalSpace X]

/-- The cuts of a space in the proofs are the official ones: the sides `P` and `Q` of the collar are
the ones above and below the hypersurface. -/
def cutEquiv (X : Type) [TopologicalSpace X] :
    Canon.CyclicCut X ≃ Published2.Covering.CyclicCut X where
  toFun c := ⟨c.M, c.N, c.P, c.Q, c.isOpen_M, c.isOpen_N, c.isOpen_P, c.isOpen_Q, c.union_eq,
    c.inter_eq, c.disjoint⟩
  invFun c := ⟨c.piece, c.collar, c.above, c.below, c.isOpen_piece, c.isOpen_collar,
    c.isOpen_above, c.isOpen_below, c.piece_union_collar, c.piece_inter_collar,
    c.disjoint_above_below⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (c : Canon.CyclicCut X)

/-- The copies of the two pieces, as the sheets of the cover of the proofs. -/
def sheets : (c.M × ℤ) ⊕ (c.N × ℤ) → c.Cover :=
  Sum.elim (fun p ↦ c.sheetM p.2 p.1) fun p ↦ c.sheetN p.2 p.1

/-- The official cover, mapped to the cover of the proofs: a point of the copy `i` of a piece goes
to the point of the sheet with the label `i`. -/
def coverMap : (cutEquiv X c).Cover → c.Cover :=
  Quot.lift (sheets c) fun _ _ h ↦ by
    obtain ⟨x, y, i, hxy, rfl, h⟩ := h
    obtain ⟨y, hy⟩ := y
    obtain rfl : (x : X) = y := hxy
    refine (c.sheetM_eq_sheetN i x.2 hy).trans ?_
    obtain ⟨hx, rfl⟩ | ⟨hx, rfl⟩ := h
    · rw [c.shift_of_mem_P hx, add_zero]
      rfl
    · rw [c.shift_of_mem hx]
      rfl

/-- The copies of the pieces map to the cover continuously. -/
theorem continuous_sheets : Continuous (sheets c) :=
  continuous_sumElim.2 ⟨continuous_prod_of_discrete_right.2 fun k ↦ (c.sheetM k).continuous,
    continuous_prod_of_discrete_right.2 fun k ↦ (c.sheetN k).continuous⟩

/-- The copies of the pieces map to the cover openly. -/
theorem isOpenMap_sheets : IsOpenMap (sheets c) :=
  IsOpenMap.sumElim
    (isOpenMap_prod_of_discrete_right.2 fun k ↦ (c.isOpenEmbedding_sheet true k).isOpenMap)
    (isOpenMap_prod_of_discrete_right.2 fun k ↦ (c.isOpenEmbedding_sheet false k).isOpenMap)

/-- Every point of the cover of the proofs lies in a sheet. -/
theorem surjective_sheets : Function.Surjective (sheets c) := fun e ↦ by
  by_cases he : c.proj e ∈ c.M
  · exact ⟨Sum.inl (⟨c.proj e, he⟩, c.label true e), c.sheet_label true he⟩
  · exact ⟨Sum.inr (⟨c.proj e, c.mem_N_of_notMem_M he⟩, c.label false e),
      c.sheet_label false (c.mem_N_of_notMem_M he)⟩

/-- A point of a copy of the big piece and a point of a copy of the collar that lie at the same
place of the cover of the proofs are identified in the official cover. -/
theorem glue_of_sheetM_eq {x : c.M} {y : c.N} {i j : ℤ} (h : c.sheetM i x = c.sheetN j y) :
    (cutEquiv X c).Glue (Sum.inl (x, i)) (Sum.inr (y, j)) := by
  obtain ⟨y, hy⟩ := y
  obtain rfl : (x : X) = y :=
    (c.proj_sheetM i x).symm.trans ((congrArg c.proj h).trans (c.proj_sheetN j _))
  have hj : i + c.shift x = j := by
    rw [← c.label_sheet false (i + c.shift x) ⟨x, hy⟩, ← c.label_sheet false j ⟨x, hy⟩]
    exact congrArg (c.label false) ((c.sheetM_eq_sheetN i x.2 hy).symm.trans h)
  refine ⟨x, ⟨x, hy⟩, i, rfl, rfl, ?_⟩
  rcases (show (x : X) ∈ c.P ∪ c.Q from c.inter_eq ▸ ⟨x.2, hy⟩) with hx | hx
  · rw [c.shift_of_mem_P hx, add_zero] at hj
    subst hj
    exact Or.inl ⟨hx, rfl⟩
  · rw [c.shift_of_mem hx] at hj
    subst hj
    exact Or.inr ⟨hx, rfl⟩

/-- The map from the official cover is injective. -/
theorem injective_coverMap : Function.Injective (coverMap c) := by
  have hs : ∀ (b : Bool) (i j : ℤ) (x y : c.core.baseSet b), c.sheet b i x = c.sheet b j y →
      x = y ∧ i = j := fun b i j x y h ↦
    ⟨Subtype.ext ((c.proj_sheet b i x).symm.trans ((congrArg c.proj h).trans (c.proj_sheet b j y))),
      (c.label_sheet b i x).symm.trans ((congrArg (c.label b) h).trans (c.label_sheet b j y))⟩
  rintro ⟨⟨x, i⟩ | ⟨x, i⟩⟩ ⟨⟨y, j⟩ | ⟨y, j⟩⟩ h
  · obtain ⟨rfl, rfl⟩ := hs true i j x y h
    rfl
  · exact Quot.sound (glue_of_sheetM_eq c h)
  · exact (Quot.sound (glue_of_sheetM_eq c h.symm)).symm
  · obtain ⟨rfl, rfl⟩ := hs false i j x y h
    rfl

/-- The official infinite cyclic cover is homeomorphic to the one of the proofs, for every cut. -/
def coverHomeomorph : (cutEquiv X c).Cover ≃ₜ c.Cover :=
  (Equiv.ofBijective (coverMap c) ⟨injective_coverMap c, fun e ↦
    let ⟨p, hp⟩ := surjective_sheets c e
    ⟨Quot.mk _ p, hp⟩⟩).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ (continuous_sheets c)) fun U hU ↦ by
      have h : coverMap c '' U = sheets c '' (Quot.mk _ ⁻¹' U) := by
        ext e
        constructor
        · rintro ⟨⟨p⟩, hp, rfl⟩
          exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨Quot.mk _ p, hp, rfl⟩
      exact h ▸ isOpenMap_sheets c _ (hU.preimage continuous_quot_mk)

/-- The homeomorphism lies over the space. -/
theorem proj_coverHomeomorph (q : (cutEquiv X c).Cover) :
    c.proj (coverHomeomorph c q) = (cutEquiv X c).proj q := by
  obtain ⟨⟨x, i⟩ | ⟨x, i⟩⟩ := q
  exacts [c.proj_sheetM i x, c.proj_sheetN i x]

/-- The homeomorphism carries the official covering transformation, which moves every copy up by
one, to the one of the proofs. -/
theorem coverHomeomorph_shift (q : (cutEquiv X c).Cover) :
    coverHomeomorph c ((cutEquiv X c).shift q) = c.deck (coverHomeomorph c q) := by
  obtain ⟨⟨x, i⟩ | ⟨x, i⟩⟩ := q
  exacts [(c.translate_sheet 1 true i x).symm, (c.translate_sheet 1 false i x).symm]

/-- In the chart over the big piece of the fibre bundle of the proofs the point `x` of the official
copy `i` has the coordinates `x` and `i`. -/
theorem localTriv_coverHomeomorph_piece (x : c.M) (i : ℤ) :
    c.core.localTriv true (coverHomeomorph c (Quot.mk _ (Sum.inl (x, i)))) = ((x : X), i) :=
  (c.core.localTriv true).apply_symm_apply (c.mem_target (i := true) x.2 i)

/-- In the chart over the collar of the fibre bundle of the proofs the point `x` of the official
copy `i` of the collar has the coordinates `x` and `i`. -/
theorem localTriv_coverHomeomorph_collar (x : c.N) (i : ℤ) :
    c.core.localTriv false (coverHomeomorph c (Quot.mk _ (Sum.inr (x, i)))) = ((x : X), i) :=
  (c.core.localTriv false).apply_symm_apply (c.mem_target (i := false) x.2 i)

end Published2.Links.Covering

end
