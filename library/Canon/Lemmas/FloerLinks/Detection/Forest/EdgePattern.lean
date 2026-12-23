/-
Lemmas only: pairs and single points on an edge refined nine times.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.SharePairing

/-!
# Single points on an edge refined nine times

On an edge refined nine times some of the ends are claimed and at most two squares want a single
point, as many modulo `2` as ends are claimed.  Then the singles can be placed at the places `3`
to `6` so that the other points within the edge and the claimed ends are paired with neighbours
along it (`FloerLinks.Detection.exists_edgePlaces`).
-/

namespace FloerLinks.Detection

/-- The singles for the claims at the two ends, one or two of them if any. -/
def edgeSingles (cu cw : Bool) (two : Bool) : List ℕ :=
  match cu, cw, two with
  | true, false, _ => [4]
  | false, true, _ => [5]
  | true, true, true => [4, 5]
  | false, false, true => [3, 6]
  | _, _, _ => []

/-- The pairs along the edge. -/
def edgePairs (cu cw : Bool) (two : Bool) : List (ℕ × ℕ) :=
  match cu, cw, two with
  | true, false, _ => [(0, 1), (2, 3), (5, 6), (7, 8)]
  | false, true, _ => [(1, 2), (3, 4), (6, 7), (8, 9)]
  | true, true, true => [(0, 1), (2, 3), (6, 7), (8, 9)]
  | true, true, false => [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]
  | false, false, true => [(1, 2), (4, 5), (7, 8)]
  | false, false, false => [(1, 2), (3, 4), (5, 6), (7, 8)]

/-- The mate of a place in a list of pairs. -/
def pairMate (L : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  match L.find? fun p => p.1 == m || p.2 == m with
  | some p => if p.1 = m then p.2 else p.1
  | none => m

/-- The pairs cover the claimed ends and the points within other than the singles. -/
theorem pairMate_table : ∀ cu cw two : Bool, ∀ m < 10,
    (m = 0 → cu = true) → (m = 9 → cw = true) → m ∉ edgeSingles cu cw two →
      pairMate (edgePairs cu cw two) m < 10 ∧
        (pairMate (edgePairs cu cw two) m = 0 → cu = true) ∧
        (pairMate (edgePairs cu cw two) m = 9 → cw = true) ∧
        pairMate (edgePairs cu cw two) m ∉ edgeSingles cu cw two ∧
        pairMate (edgePairs cu cw two) (pairMate (edgePairs cu cw two) m) = m ∧
        (pairMate (edgePairs cu cw two) m = m + 1 ∨
          m = pairMate (edgePairs cu cw two) m + 1) := by
  intro cu cw two m hm
  interval_cases m <;> cases cu <;> cases cw <;> cases two <;> decide

/-- **Places for singles.**  At most two squares get one place each among `3` to `6` so that the
claimed ends and the other points within the edge are paired with neighbours along it. -/
theorem exists_edgePlaces {ι : Type*} (W : Finset ι) (cu cw : Bool) (hcard : W.card ≤ 2)
    (hpar : W.card % 2 = (cu.toNat + cw.toNat) % 2) :
    ∃ place : ι → ℕ, (∀ r ∈ W, 3 ≤ place r ∧ place r ≤ 6) ∧ Set.InjOn place ↑W ∧
      HasMates (fun m m' => m' = m + 1 ∨ m = m' + 1)
        {m | m ≤ 9 ∧ (m = 0 → cu = true) ∧ (m = 9 → cw = true) ∧ ∀ r ∈ W, m ≠ place r} := by
  classical
  set two := decide (W.card = 2) with htwo
  have hlen : (edgeSingles cu cw two).length = W.card := by
    rcases (show W.card = 0 ∨ W.card = 1 ∨ W.card = 2 by omega) with e | e | e <;>
      cases cu <;> cases cw <;> simp_all [edgeSingles]
  let e : ι → ℕ := fun r => (edgeSingles cu cw two).getD (W.toList.idxOf r) 0
  have hidx : ∀ r ∈ W, W.toList.idxOf r < (edgeSingles cu cw two).length := fun r hr => by
    rw [hlen, ← Finset.length_toList]
    exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 hr)
  have hmem : ∀ r ∈ W, e r ∈ edgeSingles cu cw two := fun r hr => by
    simp [e, List.getD, hidx r hr]
  have hsurj : ∀ x ∈ edgeSingles cu cw two, ∃ r ∈ W, e r = x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < W.toList.length := by rw [Finset.length_toList]; omega
    refine ⟨W.toList[i], Finset.mem_toList.1 (List.getElem_mem _), ?_⟩
    simp [e, List.getD, (Finset.nodup_toList W).idxOf_getElem, hi]
  have hrange : ∀ x ∈ edgeSingles cu cw two, 3 ≤ x ∧ x ≤ 6 := by
    cases cu <;> cases cw <;> cases two <;> simp [edgeSingles]
  refine ⟨e, fun r hr => hrange _ (hmem r hr), fun r hr r' hr' he => ?_, ?_⟩
  · have hnd : (edgeSingles cu cw two).Nodup := by
      cases cu <;> cases cw <;> cases two <;> simp [edgeSingles]
    simp only [e, List.getD, List.getElem?_eq_getElem (hidx r hr),
      List.getElem?_eq_getElem (hidx r' hr'), Option.getD_some, hnd.getElem_inj_iff] at he
    exact List.idxOf_inj (Finset.mem_toList.2 hr) |>.1 he
  · refine ⟨pairMate (edgePairs cu cw two), fun m ⟨hm, h0, h9, hne⟩ => ?_⟩
    have hnot : m ∉ edgeSingles cu cw two := fun hx => by
      obtain ⟨r, hr, he⟩ := hsurj m hx
      exact hne r hr he.symm
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := pairMate_table cu cw two m (by omega) h0 h9 hnot
    exact ⟨⟨by omega, h₂, h₃, fun r hr e' => h₄ (e' ▸ hmem r hr)⟩, h₅, h₆, by omega⟩

end FloerLinks.Detection
