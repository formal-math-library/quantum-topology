/-
The strands just below and just above a level.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepChain
import Mathlib.Data.List.GetD

/-!
# Ladders of levels

What happens at a level is determined by its event: which of the strands below and of those above
pass through one point, and the thicknesses, with their signs, of those above.  So two webs with
the same events look alike level by level.

## Main definitions

* `GlFoam.eventShape`: the strands left of an event, below at it and above at it.
* `GlFoam.collapse`: the position of a strand among the points of a level.
* `GlFoam.nextWeights`: the signed thicknesses after an event.
* `GlFoam.PlaneWeb.IsKind`: the event of a level.

## Main results

* `GlFoam.PlaneWeb.IsLevelList.exists_next`: the strands above a level.
-/

namespace GlFoam

/-- The numbers of strands left of an event, of strands that reach it and of those that leave it. -/
def eventShape : Option SliceEvent → ℕ × ℕ × ℕ
  | none => (0, 1, 1)
  | some (.merge k) => (k, 2, 1)
  | some (.cap k) => (k, 2, 0)
  | some (.split k _) => (k, 1, 2)
  | some (.cup k _) => (k, 0, 2)

/-- The position among the points of a level of the `k`-th strand, if the `d` strands from the
`a`-th on meet in one point. -/
def collapse (a d k : ℕ) : ℕ :=
  if k < a then k else if k < a + d then a else k + 1 - d

/-- One strand alone does not collapse. -/
@[simp]
theorem collapse_one (a k : ℕ) : collapse a 1 k = k := by
  unfold collapse
  split_ifs <;> omega

/-- The position of a strand below a level, or above it. -/
def strandPosition (K : Option SliceEvent) (above : Bool) (k : ℕ) : ℕ :=
  collapse (eventShape K).1 (cond above (eventShape K).2.2 (eventShape K).2.1) k

/-- The signed thicknesses of the strands above an event from those below. -/
def nextWeights : Option SliceEvent → List ℤ → List ℤ
  | none, w => w
  | some (.merge k), w => w.take k ++ ((w.drop k).take 2).sum :: w.drop (k + 2)
  | some (.cap k), w => w.take k ++ w.drop (k + 2)
  | some (.split k M), w =>
    w.take k ++ (-(w.take k).sum - M) :: (((w.drop k).take 1).sum - (-(w.take k).sum - M)) ::
      w.drop (k + 1)
  | some (.cup k M), w =>
    w.take k ++ (-(w.take k).sum - M) :: ((w.take k).sum + M) :: w.drop k

namespace PlaneWeb

variable (Γ : PlaneWeb) (ε : ℝ)

/-- The event at the height `c`: that of the end point there, none if there is no such point. -/
def IsKind (c : ℝ) (K : Option SliceEvent) : Prop :=
  (∀ p ∈ Γ.points, level ε p = c → Γ.eventAt ε p = K) ∧
    ((∀ p ∈ Γ.points, level ε p ≠ c) → K = none)

variable {Γ ε}

/-- The value at the position of a strand in three parts with the middle one collapsed. -/
theorem getD_collapse {α : Type*} (x : α → ℝ) (z : ℝ) {A D B : List α}
    (hD : ∀ e ∈ D, x e = z) {k : ℕ} {e : α} (hk : (A ++ D ++ B)[k]? = some e) :
    collapse A.length D.length k < (A.map x ++ z :: B.map x).length ∧
      x e = (A.map x ++ z :: B.map x).getD (collapse A.length D.length k) 0 := by
  rw [List.getD_eq_getElem?_getD]
  unfold collapse
  simp only [List.append_assoc] at hk
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1] at hk
    rw [List.getElem?_append_left (by simpa using h1), List.getElem?_map, hk]
    simp; omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)] at hk
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
    simp [hD e (List.mem_of_getElem? hk)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)] at hk
    have hlt : k - A.length - D.length < B.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hk
      exact Option.some_ne_none e hk.symm
    rw [List.getElem?_append_right (by simp; omega), List.length_map,
      show k + 1 - D.length - A.length = k - A.length - D.length + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_map, hk]
    simp; omega

/-- Values at positions of a strictly increasing list compare as the positions do. -/
theorem getD_lt_iff {X : List ℝ} (hX : X.Pairwise (· < ·)) {i j : ℕ} (hi : i < X.length)
    (hj : j < X.length) : X.getD i 0 < X.getD j 0 ↔ i < j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  refine ⟨fun h => ?_, List.pairwise_iff_getElem.1 hX i j hi hj⟩
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.1 hc) with rfl | hlt
  · exact lt_irrefl _ h
  · exact (List.pairwise_iff_getElem.1 hX j i hj hi hlt).not_gt h

/-- The strands above a level: their signed thicknesses, and which strands below and above pass
through the same point of it, in which order. -/
theorem IsLevelList.exists_next (h : Γ.IsSweep ε) {c t c' : ℝ} {l : List (Fin Γ.numEdges)}
    (hl : Γ.IsLevelList ε c l) (hc : c < t) (hc' : t < c')
    (hsep : ∀ q ∈ Γ.points, level ε q < c ∨ level ε q = t ∨ c' < level ε q)
    {K : Option SliceEvent} (hK : Γ.IsKind ε t K) :
    ∃ l', Γ.IsLevelList ε c' l' ∧
      l'.map (Γ.signedThickness ε) = nextWeights K (l.map (Γ.signedThickness ε)) ∧
      ∀ (s s' : Bool) (k k' : ℕ) (e e' : Fin Γ.numEdges), (cond s l' l)[k]? = some e →
        (cond s' l' l)[k']? = some e' →
        (Γ.abscissa ε t e < Γ.abscissa ε t e' ↔
          strandPosition K s k < strandPosition K s' k') := by
  by_cases hpt : ∀ p ∈ Γ.points, level ε p ≠ t
  · obtain rfl := hK.2 hpt
    have hout : ∀ q ∈ Γ.points, level ε q < c ∨ c' < level ε q := fun q hq => by
      rcases hsep q hq with h' | h' | h'
      exacts [Or.inl h', absurd h' (hpt q hq), Or.inr h']
    have hmem : ∀ e, ∀ r ∈ Set.Icc c c', (e ∈ Γ.crossing ε r ↔ e ∈ Γ.crossing ε c) := by
      intro e r hr
      rcases hout _ (tail_mem_points e) with ht | ht <;>
        rcases hout _ (head_mem_points e) with hh | hh <;>
        simp only [mem_crossing] <;> constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        first
          | (exfalso; linarith [hr.1, hr.2])
          | exact Or.inl ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
          | exact Or.inr ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
    have hord : ∀ r ∈ Set.Icc c c', l.Pairwise fun e e' =>
        Γ.abscissa ε r e < Γ.abscissa ε r e' := fun r hr =>
      hl.1.imp_of_mem fun {a b} ha hb hlt => by
        refine abscissa_lt_of_lt (fun u hu => ?_) hlt
        have hu' : u ∈ Set.Icc c c' := by
          rw [Set.uIcc_of_ge hr.1] at hu
          exact ⟨hu.1, hu.2.trans hr.2⟩
        refine abscissa_ne h (fun hab => (lt_irrefl _) (hab ▸ hlt))
          ((hmem a u hu').2 ((hl.2 a).1 ha)) ?_
        rcases mem_crossing.1 ((hmem b u hu').2 ((hl.2 b).1 hb)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Set.mem_uIcc_of_le h1.le h2.le
        · exact Set.mem_uIcc_of_ge h1.le h2.le
    refine ⟨l, ⟨hord c' ⟨(hc.trans hc').le, le_rfl⟩, fun e => ?_⟩, rfl,
      fun s s' k k' e e' hk hk' => ?_⟩
    · rw [hl.2, hmem e c' ⟨(hc.trans hc').le, le_rfl⟩]
    · have hk₁ : l[k]? = some e := by cases s <;> exact hk
      have hk₂ : l[k']? = some e' := by cases s' <;> exact hk'
      have hX := List.pairwise_map.2 (hord t ⟨hc.le, hc'.le⟩)
      obtain ⟨hi, hie⟩ := List.getElem?_eq_some_iff.1 hk₁
      obtain ⟨hj, hje⟩ := List.getElem?_eq_some_iff.1 hk₂
      have := getD_lt_iff hX (i := k) (j := k') (by simpa using hi) (by simpa using hj)
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hj),
        List.getElem_map, List.getElem_map, hie, hje] at this
      cases s <;> cases s' <;> simpa [strandPosition, eventShape] using this
  simp only [not_forall, not_not] at hpt
  obtain ⟨p, hp, rfl⟩ := hpt
  obtain rfl := hK.1 p hp rfl
  obtain ⟨A, D, U, B, rfl, hl', hA, hAsum, hD, hU, hDU, habove, hpair, hlt, hgt, hmid⟩ :=
    hl.exists_split h hp hc hc' fun q hq hqp => by
      rcases hsep q hq with h' | h' | h'
      exacts [Or.inl h', absurd (h.injOn hq hp h') hqp, Or.inr h']
  refine ⟨A ++ U ++ B, hl', ?_⟩
  set x := Γ.abscissa ε (level ε p) with hx
  have hX : (A.map x ++ p.1 :: B.map x).Pairwise (· < ·) := by
    obtain ⟨hA', hB', hAB⟩ := List.pairwise_append.1 hpair
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 hA', List.pairwise_cons.2
      ⟨fun y hy => ?_, List.pairwise_map.2 hB'⟩, fun y hy y' hy' => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact hgt b hb
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      rcases List.mem_cons.1 hy' with rfl | hy'
      · exact hlt a ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy'
        exact hAB a ha b hb
  have hdeg := h.card_lowerEnds_add hp
  have hup := h.upper p
  have hlow := h.lower p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  suffices key : (∀ k, strandPosition (Γ.eventAt ε p) false k = collapse A.length D.length k) ∧
      (∀ k, strandPosition (Γ.eventAt ε p) true k = collapse A.length U.length k) ∧
      (A ++ U ++ B).map (Γ.signedThickness ε) =
        nextWeights (Γ.eventAt ε p) ((A ++ D ++ B).map (Γ.signedThickness ε)) by
    refine ⟨key.2.2, fun s s' k k' e e' hk hk' => ?_⟩
    have hpos : ∀ {u : Bool} {i : ℕ} {d : Fin Γ.numEdges},
        (cond u (A ++ U ++ B) (A ++ D ++ B))[i]? = some d →
        strandPosition (Γ.eventAt ε p) u i < (A.map x ++ p.1 :: B.map x).length ∧
          x d = (A.map x ++ p.1 :: B.map x).getD (strandPosition (Γ.eventAt ε p) u i) 0 := by
      intro u i d hi
      cases u
      · rw [key.1]
        exact getD_collapse x p.1 (fun e he => hmid e (Or.inl he)) hi
      · rw [key.2.1]
        exact getD_collapse x p.1 (fun e he => hmid e (Or.inr he)) hi
    obtain ⟨hb1, he1⟩ := hpos hk
    obtain ⟨hb2, he2⟩ := hpos hk'
    rw [he1, he2, getD_lt_iff hX hb1 hb2]
  simp only [List.map_append]
  have htake : ∀ X : List ℤ, (A.map (Γ.signedThickness ε) ++ X).take A.length =
      A.map (Γ.signedThickness ε) := fun X => by
    rw [List.take_left' (by simp)]
  have hdrop : ∀ X : List ℤ, (A.map (Γ.signedThickness ε) ++ X).drop A.length = X := fun X => by
    rw [List.drop_left' (by simp)]
  have hdrop' : ∀ (m : ℕ) (X : List ℤ),
      (A.map (Γ.signedThickness ε) ++ X).drop (A.length + m) = X.drop m := fun m X => by
    rw [← List.drop_drop, hdrop]
  match D, hD, U, hU, hDU, habove with
  | [d], hD, [u], hU, hDU, _ =>
    simp only [List.length_cons, List.length_nil, zero_add] at hD hU
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp [eventAt, ← hD, ← hU, strandPosition, eventShape, nextWeights, hDU]
  | [d₁, d₂], hD, [u], hU, hDU, _ =>
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp [eventAt, ← hD, ← hU, ← hA, strandPosition, eventShape, nextWeights, htake, hdrop,
      hdrop', hDU]
  | [d₁, d₂], hD, [], hU, hDU, _ =>
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp [eventAt, ← hD, ← hU, ← hA, strandPosition, eventShape, nextWeights, htake, hdrop']
  | [d], hD, [u, v], hU, hDU, habove =>
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp [eventAt, ← hD, ← hU, ← hA, strandPosition, eventShape, nextWeights, htake, hdrop,
      hdrop', hAsum, habove u v rfl, hDU]
  | [], hD, [u, v], hU, hDU, habove =>
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hD hU
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hDU
    simp [eventAt, ← hD, ← hU, ← hA, strandPosition, eventShape, nextWeights, htake, hdrop,
      hAsum, habove u v rfl]
    omega
  | [], hD, [], hU, _, _ => simp at hD hU; omega
  | [], hD, [u], hU, _, _ => simp at hD hU; omega
  | [d], hD, [], hU, _, _ => simp at hD hU; omega
  | [d₁, d₂], hD, [u, v], hU, _, _ => simp at hD hU; omega
  | _ :: _ :: _ :: _, hD, _, _, _, _ => simp at hD; omega
  | _, _, _ :: _ :: _ :: _, hU, _, _ => simp at hU; omega

end PlaneWeb

end GlFoam
