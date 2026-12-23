/-
Webs that contain sums of shifts of ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderStrips
import Canon.Lemmas.FoamCategories.Sl2.Webs.PaddedLadders

/-!
# Ladders that are sums, in a web

If a ladder is a sum of shifts of another one, then a web that contains it is the sum of shifts of
the web that contains the other ladder.

* `FoamCat.Sl2.withLadder`: the web with a ladder put into it.
* `FoamCat.Sl2.IsMultiple.exists_stripMultiple`: **the sum of shifts.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ ℓ' : Labels m}
  {u v w : List (Rung m)} {W : ℤ × ℤ → ℤ}

section Ends

variable [FoamRelations m]

/-- The identity foam of a ladder is not zero. -/
theorem one_notMem_foamIdeal (hw : wordAct Rung.act w (some ℓ) = some ℓ') :
    (1 : Cell m) ∉ foamIdeal (some ℓ) w w := fun h => by
  obtain ⟨s, P, hP⟩ := exists_sorting ℓ
  obtain ⟨t, Q, hQ⟩ := exists_sorting ℓ'
  refine (exists_reduces hw hP hQ).live.2 ?_
  have hx := hP.inversePair.act'
  rw [← hx] at h
  have h' := whisk_mem_ideal (R := FoamRelations.rel) Q (revWord P) h
  rw [map_one] at h'
  exact h'

/-- Ladders that are not zero and have a foam that is not zero between them have the same ends. -/
theorem act_eq_of_mul_sub_one {x : Option (Labels m)} {a b : Cell m} (ha : a ∈ foamCells x u v)
    (h : b * a - 1 ∈ foamIdeal x v v) (hv : (1 : Cell m) ∉ foamIdeal x v v) :
    wordAct Rung.act u x = wordAct Rung.act v x := by
  rcases eq_zero_or_act_eq ha with rfl | h'
  · exact absurd (by simpa using neg_mem h) hv
  · exact h'

/-- The ends of a ladder that is a sum of shifts. -/
theorem IsMultiple.act_eq (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (h : IsMultiple (some ℓ) v w) : wordAct Rung.act w (some ℓ) = some ℓ' := by
  induction h with
  | iso h =>
    obtain ⟨α, hα, β, hβ, -, h₂⟩ := h
    exact (act_eq_of_mul_sub_one hα.1 h₂ (one_notMem_foamIdeal hv)).trans hv
  | split h _ ih =>
    obtain ⟨p, hp, q, -, -, -, -, -, h₁, -⟩ := h
    exact (act_eq_of_mul_sub_one hp.1 h₁ (one_notMem_foamIdeal ih)).trans ih

end Ends

/-- The web `W` with a ladder put into the columns `0, …, m`. -/
def withLadder (ℓ : Labels m) (w : Rows m) (W : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℤ :=
  if 0 ≤ z.1 ∧ z.1 ≤ m then W (0, 0) + ladderWeb ℓ w z else W z

/-- In the columns `0` and `m` of the web `W` the heights are constant, and between them there is
room for the labels `ℓ`. -/
structure HasRoom (ℓ : Labels m) (W : ℤ × ℤ → ℤ) : Prop where
  /-- The height on the left. -/
  left : ∀ j, W (0, j) = W (0, 0)
  /-- The height on the right. -/
  right : ∀ j, W (m, j) = W (0, 0) + labelSum ℓ m

/-- The outer columns stay as they are. -/
theorem HasRoom.withLadder_eq {p : Rows m} (h : HasRoom ℓ W)
    (hp : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ') {z : ℤ × ℤ}
    (hz : z.1 ≤ 0 ∨ m ≤ z.1) : withLadder ℓ p W z = W z := by
  obtain ⟨i, j⟩ := z
  rw [withLadder]
  split_ifs with hi
  · rcases hz with hz | hz
    · obtain rfl : i = 0 := le_antisymm hz hi.1
      rw [ladderWeb_of_nonpos _ _ le_rfl, h.left j, add_zero]
    · obtain rfl : i = m := le_antisymm hi.2 hz
      rw [ladderWeb_of_le hp le_rfl, h.right j]
  · rfl

/-- There is room for other ladders. -/
theorem HasRoom.withLadder {p : Rows m} (h : HasRoom ℓ W)
    (hp : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ') :
    HasRoom ℓ (withLadder ℓ p W) :=
  ⟨fun j => (h.withLadder_eq hp (.inl le_rfl)).trans
      ((h.left j).trans (h.withLadder_eq hp (.inl le_rfl)).symm),
    fun j => (h.withLadder_eq hp (.inr le_rfl)).trans
      ((h.right j).trans (congrArg (· + _) (h.withLadder_eq hp (.inl le_rfl)).symm))⟩

/-- A ladder instead of another one. -/
theorem HasRoom.withLadder_withLadder {p q : Rows m} (h : HasRoom ℓ W)
    (hp : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ') :
    Sl2.withLadder ℓ q (Sl2.withLadder ℓ p W) = Sl2.withLadder ℓ q W := by
  funext z
  rw [Sl2.withLadder, h.withLadder_eq hp (z := (0, 0)) (.inl le_rfl)]
  by_cases hz : 0 ≤ z.1 ∧ z.1 ≤ m
  · rw [if_pos hz, Sl2.withLadder, if_pos hz]
  · rw [if_neg hz, Sl2.withLadder, Sl2.withLadder, if_neg hz, if_neg hz]

/-- The web with a ladder has labels at most `2`. -/
theorem IsPlaneWeb.withLadder {p : Rows m} (hW : IsPlaneWeb W) (h : HasRoom ℓ W)
    (hp : wordAct Rung.act p.reduceOption (some ℓ) = some ℓ') :
    IsPlaneWeb (withLadder ℓ p W) := fun s => by
  have e := leftBrick_cases s
  by_cases hs : (0 ≤ (leftBrick s).1 ∧ (leftBrick s).1 ≤ m) ∧
    0 ≤ (rightBrick s).1 ∧ (rightBrick s).1 ≤ m
  · rw [Sl2.withLadder, Sl2.withLadder, if_pos hs.1, if_pos hs.2, add_sub_add_left_eq_sub]
    exact isPlaneWeb_ladderWeb hp s
  · rw [h.withLadder_eq hp, h.withLadder_eq hp]
    · exact hW s
    all_goals rcases e with e | e | e <;> rw [Prod.ext_iff] at e <;> simp only at e <;> omega

/-- Two webs with ladders, drawn in rows enough. -/
theorem HasRoom.exists_shownAt (h : HasRoom ℓ W) (hu : wordAct Rung.act u (some ℓ) = some ℓ')
    (hv : wordAct Rung.act v (some ℓ) = some ℓ') (N : ℕ) : ∃ (p q : Rows m) (x : ℤ × ℤ),
      p.reduceOption = u ∧ q.reduceOption = v ∧ N ≤ p.length ∧
        ShownAt ℓ p q x (Sl2.withLadder ℓ (u.map some) W) (Sl2.withLadder ℓ (v.map some) W) := by
  rw [← reduceOption_map_some u] at hu
  rw [← reduceOption_map_some v] at hv
  obtain ⟨p, q, x, hp, hq, hl, hs⟩ := Sl2.exists_shownAt (a := 0) (b := 0) (c := W (0, 0)) hu hv
    (W := Sl2.withLadder ℓ (u.map some) W) (W' := Sl2.withLadder ℓ (v.map some) W)
    (fun i j hi hi' => by simp [Sl2.withLadder, hi, hi'])
    (fun z hz => (h.withLadder_eq hv hz).trans (h.withLadder_eq hu hz).symm) N
  exact ⟨p, q, x, hp.trans (reduceOption_map_some u), hq.trans (reduceOption_map_some v), hl, hs⟩

variable [FoamRelations m]

/-- **A web that contains a sum of shifts of a ladder** is the sum of the shifts of the web that
contains the ladder. -/
theorem IsMultiple.exists_stripMultiple (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hv : wordAct Rung.act v (some ℓ) = some ℓ') (h : IsMultiple (some ℓ) v w) (hW : IsPlaneWeb W)
    (hr : HasRoom ℓ W) : ∃ n, StripMultiple φ (Sl2.withLadder ℓ (v.map some) W)
      (Sl2.withLadder ℓ (w.map some) W) n := by
  have hact : ∀ {w : List (Rung m)}, wordAct Rung.act w (some ℓ) = some ℓ' →
      wordAct Rung.act (w.map some).reduceOption (some ℓ) = some ℓ' := fun hw => by
    rwa [reduceOption_map_some]
  induction h with
  | @iso w h =>
    have hw := (IsMultiple.iso h).act_eq hv
    obtain ⟨N, hN⟩ := h.exists_stripIso hφ h0 hw hv
    obtain ⟨p, q, x, hp, hq, hl, hs⟩ := hr.exists_shownAt hw hv N
    exact ⟨0, .iso (hW.withLadder hr (hact hw)) (hN p q x _ _ hp hq hl hs)⟩
  | @split w w' h h' ih =>
    have hw := (IsMultiple.split h h').act_eq hv
    have hw' := h'.act_eq hv
    obtain ⟨n, ih⟩ := ih
    obtain ⟨N, hN⟩ := h.exists_stripSplits hφ h0 hw hw'
    obtain ⟨p, q, x, hp, hq, hl, hs⟩ := hr.exists_shownAt hw hw' N
    exact ⟨n + 1, .split (hW.withLadder hr (hact hw)) (hN p q x _ _ hp hq hl hs) ih⟩

end FoamCat.Sl2
