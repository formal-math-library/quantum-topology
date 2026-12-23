/-
The circles of the resolutions of the trefoil.
-/
import Canon.Lemmas.FoamCategories.KhRTwo.LabelledCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidDrawingCode

/-!
# The circles of the resolutions of the trefoil

The trefoil is drawn as the closure of a braid with three crossings.  A resolution with thick edges
at two or three of them has the parts of the closed braid between the crossings as its circles,
where the two parts at a smoothed crossing are one.

## Main definitions

* `Supplements.trefoil`: the drawn diagram.
* `Supplements.Trefoil.regionOf`: the part of the closed braid in which a segment starts.

## Main results

* `Supplements.Trefoil.isCircleMap_trefoil`: the circles.
-/

open GlFoam BraidDrawing Relation

namespace Supplements

/-- The braid word whose closure is the trefoil with three positive crossings. -/
def trefoilWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]

/-- The trefoil with three positive crossings, drawn as the closure of a braid. -/
noncomputable abbrev trefoil : DrawnDiagram := diagram trefoilWord

theorem isUncoloured_trefoil : trefoil.IsUncoloured := fun _ => rfl

namespace Trefoil

/-- The segment of the trefoil in the row `j` that starts at the position `p`. -/
def row (j : Fin 11) (p : Fin 2) : Fin trefoil.numEdges := seg trefoilWord j p

/-- Every segment is one of these. -/
theorem exists_row (e : Fin trefoil.numEdges) : ∃ j p, row j p = e := exists_seg trefoilWord e

/-- What follows a segment. -/
theorem succEdge_row (j : Fin 11) (p : Fin 2) : trefoil.succEdge (row j p) =
    row (j + 1) (if j.1 % 2 = 0 ∧ j.1 < 6 then p + 1 else p) := by
  have h₁ : ∀ j : Fin 11, (next trefoilWord j).1 = (j + 1).1 := by decide
  have h₂ : ∀ (j : Fin 11) (p : Fin 2), shift trefoilWord j p =
    if j.1 % 2 = 0 ∧ j.1 < 6 then p + 1 else p := by decide
  refine (trefoil.follows_iff.1 ((follows_seg_iff trefoilWord).2 rfl)).trans ?_
  exact congrArg₂ (seg trefoilWord) (Fin.ext (h₁ j)) (h₂ j p)

/-- The segments that take part in no crossing. -/
theorem isPlain_row_iff {j : Fin 11} {p : Fin 2} :
    trefoil.IsPlain (row j p) ↔ ¬(j.1 % 2 = 0 ∧ j.1 < 6) := by
  refine (isPlain_seg_iff trefoilWord j p).trans ⟨fun h hj => ?_, fun hj c hc => absurd ⟨?_, ?_⟩ hj⟩
  · exact h ⟨j.1 / 2, by simp [trefoilWord]; omega⟩ (by dsimp only; omega)
      (by have := p.isLt; simp [Braid.Touches]; omega)
  · omega
  · have : c.1 < 3 := c.isLt
    omega

/-- The row of a crossing. -/
def crossingRow (c : Fin 3) : Fin 11 := ⟨2 * c, by omega⟩

/-- The segments at the corners of a crossing. -/
theorem cornerSegment_trefoil (c : Fin 3) : cornerSegment trefoil c =
    ![row (crossingRow c) 1, row (crossingRow c) 0, row (crossingRow c + 1) 0,
      row (crossingRow c + 1) 1] := by
  have h₁ : trefoil.strand (c, true) = row (crossingRow c) 1 :=
    (leftStrand_eq trefoilWord c).trans
      (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by simp [fromRight]))))
  have h₂ : trefoil.strand (c, false) = row (crossingRow c) 0 :=
    (rightStrand_eq trefoilWord c).trans
      (congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by simp [fromLeft]))))
  have h : (crossingRow c).1 % 2 = 0 ∧ (crossingRow c).1 < 6 := by
    simp only [crossingRow]
    omega
  change ![trefoil.strand (c, true), trefoil.strand (c, false),
    trefoil.succEdge (trefoil.strand (c, true)), trefoil.succEdge (trefoil.strand (c, false))] = _
  rw [h₁, h₂, succEdge_row, succEdge_row, if_pos h, if_pos h]
  rfl

/-- The part of the closed braid in which a row lies: the part `a` runs from the crossing `a` to the
next one. -/
def region : Fin 11 → Fin 3 := ![2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2]

/-- The part in which a segment starts. -/
def regionOf (e : Fin trefoil.numEdges) : Fin 3 :=
  region (finProdFinEquiv.symm e : Fin 11 × Fin 2).1

theorem regionOf_row (j : Fin 11) (p : Fin 2) : regionOf (row j p) = region j :=
  congrArg (fun x : Fin 11 × Fin 2 => region x.1) (finProdFinEquiv.symm_apply_apply (j, p))

/-- The parts beneath a crossing and above the next one. -/
theorem region_crossingRow : ∀ a : Fin 3,
    region (crossingRow (a + 1)) = a ∧ region (crossingRow a + 1) = a := by
  decide

variable {r : trefoil.State}

/-- Plain segments that follow each other are joined. -/
theorem joined_run (p : Fin 2) (j : Fin 11) (n : ℕ)
    (h : ∀ i < n, ¬(((· + 1)^[i] j).1 % 2 = 0 ∧ ((· + 1)^[i] j).1 < 6)) :
    EqvGen (Joined r) (row j p) (row ((· + 1)^[n] j) p) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have := Joined.plain (r := r) _ (isPlain_row_iff (p := p).2 (h n (by omega)))
    rw [succEdge_row, if_neg (h n (by omega))] at this
    rw [Function.iterate_succ_apply']
    exact (ih fun i hi => h i (by omega)).trans _ _ _ (.rel _ _ this)

/-- Every segment is joined to the start of its part, at its position. -/
theorem joined_start (j : Fin 11) (p : Fin 2) :
    EqvGen (Joined r) (row (crossingRow (region j) + 1) p) (row j p) := by
  have key : ∀ j : Fin 11, ∃ n : Fin 7, (∀ i < n.1,
      ¬(((· + 1)^[i] (crossingRow (region j) + 1)).1 % 2 = 0 ∧
        ((· + 1)^[i] (crossingRow (region j) + 1)).1 < 6)) ∧
      (· + 1)^[n.1] (crossingRow (region j) + 1) = j := by
    decide
  obtain ⟨n, h, hn⟩ := key j
  have := joined_run (r := r) p _ n.1 h
  rwa [hn] at this

/-- The two positions of a part are joined if one of the crossings at its ends has a thick edge. -/
theorem joined_positions {a : Fin 3} (h : (r a : ℕ) = 1 ∨ (r (a + 1 : Fin 3) : ℕ) = 1) :
    EqvGen (Joined r) (row (crossingRow a + 1) 0) (row (crossingRow a + 1) 1) := by
  rcases h with h | h
  · have := Joined.crossing (r := r) a 2
    rw [cornerSegment_trefoil, h] at this
    exact .rel _ _ this
  · have h' := Joined.crossing (r := r) (a + 1 : Fin 3) 1
    rw [cornerSegment_trefoil, h] at h'
    have h₀ := joined_start (r := r) (crossingRow (a + 1)) 0
    have h₁ := joined_start (r := r) (crossingRow (a + 1)) 1
    rw [(region_crossingRow a).1] at h₀ h₁
    exact (h₀.trans _ _ _ (.rel _ _ h')).trans _ _ _ h₁.symm

variable {C : Type*} {π : Fin 3 → C}

/-- **The circles of the resolutions with at most one smoothed crossing**: the parts of the closed
braid, where those at a smoothed crossing are one. -/
theorem isCircleMap_trefoil (hr : ∀ a : Fin 3, (r a : ℕ) = 1 ∨ (r (a + 1 : Fin 3) : ℕ) = 1)
    (hs : Function.Surjective π)
    (hπ : ∀ a b, π a = π b ↔ EqvGen (fun a b : Fin 3 => (r b : ℕ) = 0 ∧ b = a + 1) a b) :
    FoamCat.KhRTwo.IsCircleMap (Γ := trefoil.resolution r)
      fun e => pieceLabel (fun e => π (regionOf e)) (trefoil.pieceAt r e.1) := by
  have base : ∀ e, EqvGen (Joined r) (row (crossingRow (regionOf e) + 1) 0) e := fun e => by
    obtain ⟨j, p, rfl⟩ := exists_row e
    rw [regionOf_row]
    have hp : p = 0 ∨ p = 1 := by revert p; decide
    rcases hp with rfl | rfl
    · exact joined_start j 0
    · exact (joined_positions (hr _)).trans _ _ _ (joined_start j 1)
  refine isCircleMap_pieceLabel isUncoloured_trefoil (hs.comp fun a => ?_) fun e f => ⟨fun h => ?_,
    fun h => ?_⟩
  · exact ⟨row (crossingRow a + 1) 0, (regionOf_row _ _).trans (region_crossingRow a).2⟩
  · refine ((base e).symm.trans _ _ _ ?_).trans _ _ _ (base f)
    have := (hπ _ _).1 h
    generalize regionOf e = a at this
    generalize regionOf f = b at this
    induction this with
    | rel a b h =>
      obtain ⟨h, rfl⟩ := h
      have h' := Joined.crossing (r := r) (a + 1 : Fin 3) 1
      rw [cornerSegment_trefoil, h] at h'
      have h₀ := joined_start (r := r) (crossingRow (a + 1)) 0
      rw [(region_crossingRow a).1] at h₀
      exact h₀.trans _ _ _ (.rel _ _ h')
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  · induction h with
    | rel e f h =>
      rcases h with ⟨e, he⟩ | ⟨c, i⟩
      · obtain ⟨j, p, rfl⟩ := exists_row e
        have key : ∀ j : Fin 11, ¬(j.1 % 2 = 0 ∧ j.1 < 6) → region j = region (j + 1) := by decide
        rw [succEdge_row, regionOf_row, regionOf_row, key j (isPlain_row_iff.1 he)]
      · change Fin 3 at c
        obtain ⟨a, rfl⟩ : ∃ a : Fin 3, c = a + 1 := ⟨c - 1, by simp⟩
        have k₀ := (region_crossingRow a).1
        have k₁ := (region_crossingRow (a + 1)).2
        rw [cornerSegment_trefoil]
        rcases FloerLinks.TraceMatching.state_eq_zero_or_one (r := r) (c := (a + 1 : Fin 3))
          isUncoloured_trefoil with h | h
        · have := (hπ a (a + 1)).2 (.rel _ _ ⟨h, rfl⟩)
          rw [h]
          fin_cases i <;> simp [partner, regionOf_row, k₀, k₁, this]
        · rw [h]
          fin_cases i <;> simp [partner, regionOf_row, k₀, k₁]
    | refl e => rfl
    | symm e f _ ih => exact ih.symm
    | trans e f g _ _ ih ih' => exact ih.trans ih'

end Trefoil

end Supplements
