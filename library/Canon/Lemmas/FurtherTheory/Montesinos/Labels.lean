/-
Labels of the regions of a tangle diagram made of bands.
-/
import Canon.Lemmas.Diagram.Montesinos.RowEdges
import Canon.Diagram.TwistRegions

/-!
# Labels of the regions of a tangle diagram

The corners of the crossings of a tangle diagram and its four sides are labelled by the regions in
which they lie.  Labels for which any two crossings with a common pair of opposite regions are
strung together by bigons extend over one more crossing at a side of the tangle, provided the
crossings between the two neighbouring sides are strung together with one at that side.  The same
holds if only the pairs of regions at some of the corners matter, for instance those on the left and
on the right of a crossing.

## Main definitions

* `FurtherTheory.Montesinos.IsTwist`: one more crossing at a side of a tangle.
* `FurtherTheory.Montesinos.IsStrung`: the labels.
* `FurtherTheory.Montesinos.IsNear`, `FurtherTheory.Montesinos.IsFar`: what the crossings between
  two opposite sides look like.

## Main results

* `FurtherTheory.Montesinos.IsTwist.exists_isStrung`: labels for a tangle with one more crossing.
-/

namespace FurtherTheory.Montesinos

open Diagram Diagram.Montesinos
open Sum (inl inr)

/-- The ends of a tangle diagram in their counterclockwise order, from NW. -/
def corner : ZMod 4 → Fin 2 ⊕ Fin 2 := ![endNW, endSW, endSE, endNE]

/-- The place of an end in the counterclockwise order. -/
def place : Fin 2 ⊕ Fin 2 → ZMod 4 := Sum.elim ![1, 2] ![0, 3]

/-- The end at a place has this place. -/
theorem place_corner : ∀ j, place (corner j) = j := by decide

/-- The end at the place of an end is this end. -/
theorem corner_place : ∀ z, corner (place z) = z := by decide

variable {T A : TangleB.PD 2 2} {s : ZMod 4} {ι : T.Crossing → A.Crossing} {z : A.Crossing}
  {K : T.Dart → A.Dart}

/-- `A` is the tangle `T` with one more crossing `z` at its side `s`, the side between the ends
`s - 1` and `s`; the old crossings are placed by `ι`, and `K` follows the old points. -/
structure IsTwist (T A : TangleB.PD 2 2) (s : ZMod 4) (ι : T.Crossing → A.Crossing)
    (z : A.Crossing) (K : T.Dart → A.Dart) : Prop where
  /-- The old arcs stay. -/
  edge : ∀ x, A.edge (K x) = K (T.edge x)
  /-- The old crossings stay. -/
  crossing : ∀ c i, K (inl (c, i)) = inl (ι c, i)
  /-- The arcs that ended at the side `s` now end at `z`. -/
  inner : K (inr (corner s)) = inl (z, s + 1) ∧ K (inr (corner (s - 1))) = inl (z, s + 2)
  /-- The two other ends stay. -/
  keep : ∀ j, j = s + 1 ∨ j = s + 2 → K (inr (corner j)) = inr (corner j)
  /-- The two new arcs join `z` to the ends at the side `s`. -/
  outer : A.edge (inl (z, s)) = inr (corner s) ∧ A.edge (inl (z, s - 1)) = inr (corner (s - 1))
  /-- Different crossings stay different. -/
  injective : ι.Injective
  /-- The crossing `z` is new. -/
  ne : ∀ c, ι c ≠ z
  /-- There are no further crossings. -/
  eq_or : ∀ c, c = z ∨ ∃ c', c = ι c'

/-- A crossing added by the general construction at the side `s`. -/
theorem exists_isTwist_addCrossing (T : TangleB.PD 2 2) {κ : ZMod 4 → ZMod 4} (s : ZMod 4)
    (hκ : ∀ i, κ (κ i) = i) (hκ' : ∀ i, κ i ≠ i) (h₁ : κ s = s + 1) (h₂ : κ (s - 1) = s + 2)
    {pos : Bool} {hP} :
    ∃ ι z K, IsTwist T (addCrossing T κ hκ hκ' (corner s) (corner (s - 1)) s (s - 1) pos hP) s
      ι z K := by
  have hd : ∀ s : ZMod 4, corner s ≠ corner (s - 1) ∧ s ≠ s - 1 ∧ s + 1 ≠ s - 1 ∧
    ∀ j, j = s + 1 ∨ j = s + 2 → corner j ≠ corner s ∧ corner j ≠ corner (s - 1) := by decide
  obtain ⟨K, hK, hKs, hKo, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' (hd s).1 (hd s).2.1
      (h₁ ▸ (hd s).2.2.1)
  exact ⟨Fin.castSucc, Fin.last _, K, hK, hKs, ⟨h₁ ▸ hK₁, h₂ ▸ hK₂⟩,
    fun j hj => hKo _ ((hd s).2.2.2 j hj).1 ((hd s).2.2.2 j hj).2, ⟨hD₁, hD₂⟩,
    Fin.castSucc_injective _, Fin.castSucc_ne_last,
    fun c => Fin.lastCases (.inl rfl) (fun c => .inr ⟨c, rfl⟩) c⟩

/-- The crossing added at the side `s`: on top, on the left, at the bottom, on the right. -/
def sideTwist (pos : Bool) (T : TangleB.PD 2 2) : ZMod 4 → TangleB.PD 2 2 :=
  ![vTwist pos T, leftTwist pos T, bottomTwist pos T, hTwist pos T]

/-- The four ways of adding a crossing at a side. -/
theorem exists_isTwist (pos : Bool) (T : TangleB.PD 2 2) :
    ∀ s : ZMod 4, ∃ ι z K, IsTwist T (sideTwist pos T s) s ι z K
  | 0 => exists_isTwist_addCrossing T 0 (by decide) (by decide) (by decide) (by decide)
  | 1 => exists_isTwist_addCrossing T 1 (by decide) (by decide) (by decide) (by decide)
  | 2 => exists_isTwist_addCrossing T 2 (by decide) (by decide) (by decide) (by decide)
  | 3 => exists_isTwist_addCrossing T 3 (by decide) (by decide) (by decide) (by decide)

/-- Every point of the new tangle is an old one followed, or lies on one of the two new arcs. -/
theorem IsTwist.cases (h : IsTwist T A s ι z K) (x : A.Dart) :
    (∃ y, x = K y) ∨ (x = inl (z, s) ∨ x = inr (corner s)) ∨
      (x = inl (z, s - 1) ∨ x = inr (corner (s - 1))) := by
  have hi : ∀ s i : ZMod 4, i = s ∨ i = s - 1 ∨ i = s + 1 ∨ i = s + 2 := by decide
  rcases x with ⟨c, i⟩ | e
  · rcases h.eq_or c with rfl | ⟨c, rfl⟩
    · rcases hi s i with rfl | rfl | rfl | rfl
      exacts [.inr (.inl (.inl rfl)), .inr (.inr (.inl rfl)), .inl ⟨_, h.inner.1.symm⟩,
        .inl ⟨_, h.inner.2.symm⟩]
    · exact .inl ⟨_, (h.crossing c i).symm⟩
  · rw [← corner_place e]
    rcases hi s (place e) with he | he | he | he <;> rw [he]
    exacts [.inr (.inl (.inr rfl)), .inr (.inr (.inr rfl)), .inl ⟨_, (h.keep _ (.inl rfl)).symm⟩,
      .inl ⟨_, (h.keep _ (.inr rfl)).symm⟩]

/-- The crossings `c` and `c'` of a tangle bound a bigon. -/
def Bigon (T : TangleB.PD 2 2) (c c' : T.Crossing) : Prop :=
  ∃ i j, T.edge (inl (c, i)) = inl (c', j) ∧ T.edge (inl (c', j + 1)) = inl (c, i - 1)

/-- The labels at the two sides of a point, for labels `γ` at the corners of the crossings and `u`
outside the four sides. -/
def sides (γ : T.Crossing → ZMod 4 → ℕ) (u : ZMod 4 → ℕ) : T.Dart → ℕ × ℕ :=
  Sum.elim (fun d => (γ d.1 d.2, γ d.1 (d.2 + 1))) fun e => (u (place e + 1), u (place e))

/-- Labels of the regions of a tangle that show that crossings with a common pair of opposite
regions, at corners in `S`, are strung together by bigons. -/
structure IsStrung (S : Set (ZMod 4)) (T : TangleB.PD 2 2) (γ : T.Crossing → ZMod 4 → ℕ)
    (u : ZMod 4 → ℕ) : Prop where
  /-- The regions on the two sides of an arc are the same at its two ends. -/
  edge : ∀ x, sides γ u (T.edge x) = (sides γ u x).swap
  /-- The regions outside the four sides are different. -/
  injective : u.Injective
  /-- The regions at opposite corners of a crossing are different. -/
  ne : ∀ c i, γ c i ≠ γ c (i + 2)
  /-- A corner can lie outside the side that it faces or the opposite one only. -/
  parity : ∀ c i j, γ c i = u j → j = i ∨ j = i + 2
  /-- Crossings with a common pair of opposite regions are strung together. -/
  strung : ∀ c c' j, ∀ i ∈ S, γ c i = γ c' j → γ c (i + 2) = γ c' (j + 2) →
    Relation.EqvGen (Bigon T) c c'

/-- The crossings that lie between the regions on both sides of the side `s`, at corners in `S`, are
strung together with one that can be twisted about that side. -/
def IsNear (S : Set (ZMod 4)) (T : TangleB.PD 2 2) (γ : T.Crossing → ZMod 4 → ℕ) (u : ZMod 4 → ℕ)
    (s : ZMod 4) : Prop :=
  ∀ c, ∀ i ∈ S, γ c i = u (s + 1) → γ c (i + 2) = u (s - 1) → ∃ c' j,
    T.edge (inl (c', j)) = inr (corner s) ∧ T.edge (inl (c', j - 1)) = inr (corner (s - 1)) ∧
      Relation.EqvGen (Bigon T) c c'

/-- No crossing lies between the region outside the side `s` and the one outside the opposite
side. -/
def IsFar (γ : T.Crossing → ZMod 4 → ℕ) (u : ZMod 4 → ℕ) (s : ZMod 4) : Prop :=
  ∀ c i, γ c i = u s → γ c (i + 2) ≠ u (s + 2)

/-- Strung crossings stay strung. -/
theorem IsTwist.bigon (h : IsTwist T A s ι z K) {c c' : T.Crossing}
    (hc : Relation.EqvGen (Bigon T) c c') : Relation.EqvGen (Bigon A) (ι c) (ι c') := by
  induction hc with
  | rel c c' hc =>
    obtain ⟨i, j, h₁, h₂⟩ := hc
    refine .rel _ _ ⟨i, j, ?_, ?_⟩
    · rw [← h.crossing, h.edge, h₁, h.crossing]
    · rw [← h.crossing, h.edge, h₂, h.crossing]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- **One more crossing.**  Labels for which crossings with a common pair of opposite regions are
strung together extend over a crossing at a side where the tangle can be twisted. -/
theorem IsTwist.exists_isStrung (h : IsTwist T A s ι z K) {S : Set (ZMod 4)}
    (hS : ∀ i ∈ S, i + 2 ∈ S) {γ : T.Crossing → ZMod 4 → ℕ} {u : ZMod 4 → ℕ}
    (hγ : IsStrung S T γ u) (hs : IsNear S T γ u s) :
    ∃ γ' u', IsStrung S A γ' u' ∧ IsNear S A γ' u' s ∧ IsFar γ' u' s := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ Set.range u ∪ Set.range fun d : T.Crossing × ZMod 4 => γ d.1 d.2 :=
    Set.Finite.exists_notMem ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨hfu, hfγ⟩ : (∀ j, u j ≠ f) ∧ ∀ c i, γ c i ≠ f := by
    simp only [Set.mem_union, Set.mem_range, not_or, not_exists, Prod.forall] at hf
    exact hf
  let new : ZMod 4 → ℕ := fun i => if i = s then f else if i = s + 2 then u s else u i
  let γ' : A.Crossing → ZMod 4 → ℕ := Function.extend ι γ fun _ => new
  let u' : ZMod 4 → ℕ := Function.update u s f
  have hι : ∀ c, γ' (ι c) = γ c := fun c => h.injective.extend_apply _ _ _
  have hz : γ' z = new := Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => h.ne c hc
  have hus : u' s = f := Function.update_self ..
  have hu : ∀ j, j ≠ s → u' j = u j := fun j hj => Function.update_of_ne hj ..
  have hn₀ : new s = f := if_pos rfl
  have hd : ∀ s : ZMod 4, s + 1 ≠ s ∧ s + 2 ≠ s ∧ s - 1 ≠ s ∧ s + 1 ≠ s + 2 ∧ s - 1 ≠ s + 2 ∧
      s + 1 ≠ s - 1 ∧ s + 2 + 2 = s ∧ s + 1 + 1 = s + 2 ∧ s + 2 + 1 = s - 1 ∧ s - 1 + 1 = s ∧
      s + 1 + 2 = s - 1 ∧ s - 1 + 2 = s + 1 := by decide
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, e₁, e₂, e₃, e₄, e₅, e₆⟩ := hd s
  have hn₂ : new (s + 2) = u s := (if_neg d₂).trans (if_pos rfl)
  have hn₁ : new (s + 1) = u (s + 1) := (if_neg d₁).trans (if_neg d₄)
  have hn₃ : new (s - 1) = u (s - 1) := (if_neg d₃).trans (if_neg d₅)
  have hall : ∀ s i : ZMod 4, i = s ∨ i = s + 1 ∨ i = s + 2 ∨ i = s - 1 := by decide
  have hK : ∀ x, sides γ' u' (K x) = sides γ u x := by
    rintro (⟨c, i⟩ | e)
    · rw [h.crossing]
      exact Prod.ext (congrFun (hι c) i) (congrFun (hι c) (i + 1))
    · rw [← corner_place e]
      rcases hall s (place e) with he | he | he | he <;> rw [he]
      · rw [h.inner.1]
        simp only [sides, Sum.elim_inl, Sum.elim_inr, place_corner, hz, e₂, hn₁, hn₂]
      · rw [h.keep _ (.inl rfl)]
        simp only [sides, Sum.elim_inr, place_corner, e₂, hu _ d₁, hu _ d₂]
      · rw [h.keep _ (.inr rfl)]
        simp only [sides, Sum.elim_inr, place_corner, e₃, hu _ d₂, hu _ d₃]
      · rw [h.inner.2]
        simp only [sides, Sum.elim_inl, Sum.elim_inr, place_corner, hz, e₃, e₄, hn₂, hn₃]
  have hnew : ∀ i, γ' z i = f → i = s := by
    intro i hi
    rw [hz] at hi
    rcases hall s i with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (hn₁.symm.trans hi) (hfu _)
    · exact absurd (hn₂.symm.trans hi) (hfu _)
    · exact absurd (hn₃.symm.trans hi) (hfu _)
  have hfar : IsFar γ' u' s := by
    intro c i hi
    rw [hus] at hi
    rcases h.eq_or c with rfl | ⟨c, rfl⟩
    · rw [hnew i hi, hz, hn₂, hu _ d₂]
      exact fun hh => d₂ (hγ.injective hh).symm
    · exact absurd ((congrFun (hι c) i).symm.trans hi) (hfγ _ _)
  have hbig : ∀ c j, T.edge (inl (c, j)) = inr (corner s) →
      T.edge (inl (c, j - 1)) = inr (corner (s - 1)) → Bigon A (ι c) z := fun c j h₁ h₂ => by
    refine ⟨j, s + 1, ?_, ?_⟩
    · rw [← h.crossing, h.edge, h₁, h.inner.1]
    · rw [e₂, ← h.inner.2, h.edge, ← h₂, T.edge_edge, h.crossing]
  have hmem : ∀ c i j, γ c i = u j → i ∈ S ∨ j ∈ S → i ∈ S := by
    rintro c i j hc (hi | hj)
    · exact hi
    · rcases hγ.parity c i j hc with rfl | rfl
      · exact hj
      · have := hS _ hj
        rwa [(by decide : ∀ i : ZMod 4, i + 2 + 2 = i) i] at this
  have hmix : ∀ c i j, i ∈ S ∨ j ∈ S → γ c i = γ' z j → γ c (i + 2) = γ' z (j + 2) →
      Relation.EqvGen (Bigon A) (ι c) z := by
    intro c i j hij h₁ h₂
    have key : ∀ i ∈ S, γ c i = u (s + 1) → γ c (i + 2) = u (s - 1) →
        Relation.EqvGen (Bigon A) (ι c) z := fun i hi h₁ h₂ => by
      obtain ⟨c', k, h₃, h₄, h₅⟩ := hs c i hi h₁ h₂
      exact .trans _ _ _ (h.bigon h₅) (.rel _ _ (hbig c' k h₃ h₄))
    rw [hz] at h₁ h₂
    rcases hall s j with rfl | rfl | rfl | rfl
    · exact absurd (h₁.trans hn₀) (hfγ _ _)
    · rw [e₅, hn₃] at h₂
      exact key i (hmem c i _ (h₁.trans hn₁) hij) (h₁.trans hn₁) h₂
    · rw [e₁, hn₀] at h₂
      exact absurd h₂ (hfγ _ _)
    · rw [e₆, hn₁] at h₂
      refine key (i + 2) (hS _ (hmem c i _ (h₁.trans hn₃) hij)) h₂ ?_
      rw [(by decide : ∀ i : ZMod 4, i + 2 + 2 = i) i, h₁, hn₃]
  have hout₁ : sides γ' u' (inr (corner s)) = (sides γ' u' (inl (z, s))).swap := by
    simp only [sides, Sum.elim_inl, Sum.elim_inr, place_corner, hz, hn₀, hn₁, hus, hu _ d₁,
      Prod.swap_prod_mk]
  have hout₂ : sides γ' u' (inr (corner (s - 1))) = (sides γ' u' (inl (z, s - 1))).swap := by
    simp only [sides, Sum.elim_inl, Sum.elim_inr, place_corner, hz, e₄, hn₀, hn₃, hus, hu _ d₃,
      Prod.swap_prod_mk]
  refine ⟨γ', u', ⟨fun x => ?_, fun i j hij => ?_, fun c i hc => ?_, fun c i j hc => ?_,
    fun c c' j i hi h₁ h₂ => ?_⟩, fun c i hi h₁ h₂ => ?_, hfar⟩
  · rcases h.cases x with ⟨y, rfl⟩ | (rfl | rfl) | (rfl | rfl)
    · rw [h.edge, hK, hK, hγ.edge]
    · rw [h.outer.1, hout₁]
    · rw [← h.outer.1, A.edge_edge, h.outer.1, hout₁, Prod.swap_swap]
    · rw [h.outer.2, hout₂]
    · rw [← h.outer.2, A.edge_edge, h.outer.2, hout₂, Prod.swap_swap]
  · by_cases hi : i = s <;> by_cases hj : j = s
    · rw [hi, hj]
    · rw [hi, hus, hu _ hj] at hij
      exact absurd hij.symm (hfu _)
    · rw [hj, hus, hu _ hi] at hij
      exact absurd hij (hfu _)
    · rw [hu _ hi, hu _ hj] at hij
      exact hγ.injective hij
  · rcases h.eq_or c with rfl | ⟨c, rfl⟩
    · rw [hz] at hc
      rcases hall s i with rfl | rfl | rfl | rfl
      · exact hfu _ ((hn₀.symm.trans (hc.trans hn₂)).symm)
      · rw [hn₁, e₅, hn₃] at hc
        exact d₆ (hγ.injective hc)
      · rw [hn₂, e₁, hn₀] at hc
        exact hfu _ hc
      · rw [hn₃, e₆, hn₁] at hc
        exact d₆ (hγ.injective hc).symm
    · rw [hι] at hc
      exact hγ.ne c i hc
  · by_cases hj : j = s
    · subst hj
      rw [hus] at hc
      rcases h.eq_or c with rfl | ⟨c, rfl⟩
      · exact .inl (hnew i hc).symm
      · exact absurd ((congrFun (hι c) i).symm.trans hc) (hfγ _ _)
    rw [hu _ hj] at hc
    rcases h.eq_or c with rfl | ⟨c, rfl⟩
    · rw [hz] at hc
      rcases hall s i with rfl | rfl | rfl | rfl
      · exact absurd (hc.symm.trans hn₀) (hfu _)
      · exact .inl (hγ.injective (hn₁.symm.trans hc)).symm
      · exact absurd (hγ.injective (hn₂.symm.trans hc)).symm hj
      · exact .inl (hγ.injective (hn₃.symm.trans hc)).symm
    · exact hγ.parity c i j ((congrFun (hι c) i).symm.trans hc)
  · rcases h.eq_or c with rfl | ⟨c, rfl⟩ <;> rcases h.eq_or c' with rfl | ⟨c', rfl⟩
    · exact .refl _
    · rw [hι] at h₁ h₂
      exact .symm _ _ (hmix c' j i (.inr hi) h₁.symm h₂.symm)
    · rw [hι] at h₁ h₂
      exact hmix c i j (.inl hi) h₁ h₂
    · rw [hι, hι] at h₁ h₂
      exact h.bigon (hγ.strung c c' j i hi h₁ h₂)
  · refine ⟨z, s, h.outer.1, h.outer.2, ?_⟩
    rw [hu _ d₁] at h₁
    rw [hu _ d₃] at h₂
    rcases h.eq_or c with rfl | ⟨c, rfl⟩
    · exact .refl _
    · rw [hι] at h₁ h₂
      refine hmix c i (s + 1) (.inl hi) ?_ ?_
      · rw [h₁, hz, hn₁]
      · rw [h₂, hz, e₅, hn₃]

end FurtherTheory.Montesinos
