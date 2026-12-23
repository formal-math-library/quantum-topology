/-
Exchanges, tubes and squares as isomorphisms of degree zero, and the circle as a splitting.
-/
import Canon.Lemmas.FoamCategories.Sl2.RungAdjunction
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweInverses

/-!
# The elementary moves of thin ladders, with degrees

Rungs at different nodes that are not neighbours in one direction exchange by an isomorphism of
degree zero, so do opposite rungs between two uprights labelled `1`; a digon between labels
differing by `1` is isomorphic to no rungs, and a circle on a sheet labelled `2` is the sum of
the shifts by `1` and `-1` of no rungs.

## Main results

* `FoamCat.Sl2.ladderIso_of_units`: composites that are signs give an isomorphism.
* `FoamCat.Sl2.ladderIso_exchange`, `FoamCat.Sl2.ladderIso_square`, `FoamCat.Sl2.ladderIso_tube`.
* `FoamCat.Sl2.splitsTwo_circle`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x : Option (Labels m)} {u v : List (Rung m)}

/-- Foams of degree zero whose composites are signs give an isomorphism. -/
theorem ladderIso_of_units {α β : Cell m} (hα : α ∈ cellsDeg x u v 0) (hβ : β ∈ cellsDeg x v u 0)
    {r r' : ℤ} (hr : r * r = 1) (hr' : r' * r' = 1) (h1 : α * β - r • 1 ∈ foamIdeal x u u)
    (h2 : β * α - r' • 1 ∈ foamIdeal x v v) : LadderIso x u v := by
  refine ⟨α, hα, r • β, Submodule.smul_mem _ r hβ, ?_, ?_⟩
  · rw [mul_smul_comm]
    exact smul_sub_one_mem hr h1
  have ha : β * (α * β - r • 1) * α - (β * α - r' • 1) * (β * α) =
      (r' - r) • (β * α) := by
    simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, sub_smul, one_mul,
      mul_assoc]
    abel
  have hb : (r' - r) • (β * α) ∈ foamIdeal x v v := by
    rw [← ha]
    exact sub_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hβ.1 h1) hα.1)
      (mul_mem_ideal_of_mem_cells h2 (mul_mem_cells hβ.1 hα.1))
  have e : r • β * α - 1 = -((r' - r) • (β * α)) + r' • (β * α - r' • 1) := by
    rw [smul_mul_assoc, smul_sub, smul_smul, hr', one_smul, sub_smul]
    abel
  rw [e]
  exact add_mem (neg_mem hb) (Submodule.smul_mem _ r' h2)

/-- Rungs at different nodes that are not neighbours in one direction exchange. -/
theorem ladderIso_exchange (a b : Step m) (h : a.2 ≠ b.2) (h' : ¬Adjacent a b) :
    LadderIso x [.single a, .single b] [.single b, .single a] := by
  have h'' : ¬Adjacent b a := fun e => h' ⟨e.1.symm, e.2.symm⟩
  have ha : foamCell x [] (.exchange a b) [] ∈
      cellsDeg x [.single a, .single b] [.single b, .single a] 0 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => if_neg h'
  have hb : foamCell x [] (.exchange b a) [] ∈
      cellsDeg x [.single b, .single a] [.single a, .single b] 0 :=
    foamCell_mem_cellsDeg rfl rfl fun _ _ => if_neg h''
  exact ⟨_, ha, _, hb,
    mem_of_isotopy (.exchange_inverse a b h h' ·)
      (sub_mem (mul_mem_cells ha.1 hb.1) (one_mem_cells _ _)),
    mem_of_isotopy (.exchange_inverse b a (Ne.symm h) h'' ·)
      (sub_mem (mul_mem_cells hb.1 ha.1) (one_mem_cells _ _))⟩

/-- Opposite rungs between two uprights labelled `1` exchange. -/
theorem ladderIso_square (a : Step m) {ℓ : Labels m} (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    LadderIso (some ℓ) [.single a, .single a.reverse] [.single a.reverse, .single a] := by
  have hm : ∀ b : Step m, sideways (some ℓ) b ∈ cellsDeg (some ℓ)
      [.single b, .single b.reverse] [.single b.reverse, .single b] 0 := fun b =>
    ⟨sideways_mem_cells b, sideways_mem b⟩
  have hb := hm a.reverse
  rw [Step.reverse_reverse] at hb
  refine ⟨_, hm a, _, hb, FoamRelations.square a rfl hs ht, ?_⟩
  have h := FoamRelations.square a.reverse (x := some ℓ) rfl (by rw [a.source_reverse, ht])
    (by rw [a.target_reverse, hs])
  rwa [Step.reverse_reverse] at h

variable {a : Step m} {ℓ : Labels m}

omit [FoamRelations m] in
/-- The degree of a creation over the labels it stands on. -/
theorem create_mem_cellsDeg {d : ℤ} (hd : 1 - ((ℓ a.target : ℤ) - ℓ a.source) = d) :
    foamCell (some ℓ) [] (.create a) [] ∈
      cellsDeg (some ℓ) [] [.single a, .single a.reverse] d := by
  refine foamCell_mem_cellsDeg rfl rfl fun ν hν => ?_
  obtain rfl : ℓ = ν := Option.some.inj hν
  rw [degree_create, hd]

omit [FoamRelations m] in
/-- The degree of an annihilation over the labels it stands on. -/
theorem annihilate_mem_cellsDeg {d : ℤ} (hd : 1 - ((ℓ a.target : ℤ) - ℓ a.source) = d) :
    foamCell (some ℓ) [] (.annihilate a) [] ∈
      cellsDeg (some ℓ) [.single a, .single a.reverse] [] d := by
  refine foamCell_mem_cellsDeg rfl rfl fun ν hν => ?_
  obtain rfl : ℓ = ν := Option.some.inj hν
  rw [degree_annihilate, hd]

/-- A digon between labels differing by `1` is isomorphic to no rungs. -/
theorem ladderIso_tube (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    LadderIso (some ℓ) [.single a, .single a.reverse] [] := by
  have hd : 1 - ((ℓ a.target : ℤ) - ℓ a.source) = 0 := by omega
  exact ladderIso_of_units (annihilate_mem_cellsDeg hd) (create_mem_cellsDeg hd)
    (digonSign_mul_self a ℓ) (digonSign_mul_self a ℓ) (FoamRelations.tube a rfl h)
    (FoamRelations.bubble a rfl h)

/-- A circle on a sheet labelled `2` is the sum of the two shifts of no rungs. -/
theorem splitsTwo_circle (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    SplitsTwo (some ℓ) [.single a, .single a.reverse] [] := by
  have hd : 1 - ((ℓ a.target : ℤ) - ℓ a.source) = -1 := by rw [hs, ht]; simp
  set A := foamCell (some ℓ) [] (.annihilate a) []
  set C := foamCell (some ℓ) [] (.create a) []
  set X := foamCell (some ℓ) [] (.rungDot a) [.single a.reverse]
  set Y := foamCell (some ℓ) [.single a] (.rungDot a.reverse) []
  set s := digonSign a ℓ
  have hA : A ∈ cellsDeg (some ℓ) [.single a, .single a.reverse] [] (-1) :=
    annihilate_mem_cellsDeg hd
  have hC : C ∈ cellsDeg (some ℓ) [] [.single a, .single a.reverse] (-1) :=
    create_mem_cellsDeg hd
  have hX : X ∈ cellsDeg (some ℓ) [.single a, .single a.reverse]
      [.single a, .single a.reverse] 2 := foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  have hY : Y ∈ cellsDeg (some ℓ) [.single a, .single a.reverse]
      [.single a, .single a.reverse] 2 := foamCell_mem_cellsDeg rfl rfl fun _ _ => rfl
  obtain ⟨h0, hf, hg⟩ := digon_two_bubbles hs ht
  have h2 := create_two_dots_annihilate hs ht
  have hss : s * s = 1 := digonSign_mul_self a ℓ
  refine ⟨X * A, cellsDeg_of_eq (mul_mem_cellsDeg hX hA) (by norm_num), s • C,
    Submodule.smul_mem _ s hC, A, hA, s • (C * Y),
    Submodule.smul_mem _ s (cellsDeg_of_eq (mul_mem_cellsDeg hC hY) (by norm_num)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, ← mul_assoc]
    exact smul_sub_one_mem hss hf
  · rw [smul_mul_assoc]
    exact smul_sub_one_mem hss hg
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ s h0
  · rw [smul_mul_assoc, ← mul_assoc]
    exact Submodule.smul_mem _ s h2
  · have e : X * A * (s • C) + A * (s • (C * Y)) = s • (A * C * Y + X * A * C) := by
      simp only [mul_smul_comm, smul_add, mul_assoc, add_comm]
    rw [e]
    exact smul_sub_one_mem hss (FoamRelations.neck a rfl hs ht)

end FoamCat.Sl2
