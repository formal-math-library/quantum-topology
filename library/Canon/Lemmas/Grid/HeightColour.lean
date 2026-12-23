/-
Coloured heights for the rows of a labelled grid diagram.
-/
import Canon.Lemmas.Grid.EventBraidWord
import Canon.Lemmas.Grid.StrandLabel
import Mathlib.Data.List.GetD
import Mathlib.NumberTheory.Real.Irrational

/-!
# Coloured heights for the rows of a labelled grid diagram

A grid diagram is recorded by the list of its columns, each with the heights of its `X` and of
its `O` (`Grid.Diagram.eventsAt`).  To record a labelling of the diagram that is constant on its
components as well, the real line is coloured once and for all, every colour occurring between
any two heights (`Grid.Events.DenseColours`), and the rows are put at heights whose colours are
their labels.

## Main results

* `Grid.Events.exists_denseColours`: the real line has a colouring by `l ≥ 1` colours in which
  every colour occurs between any two heights.
* `Grid.Events.exists_strictMono_colour`: increasing heights with prescribed colours.
* `Grid.Diagram.exists_mem_init_eventsAt_colour`: the strand in position `a` of the list of the
  columns of a diagram, with coloured heights, has the colour `G.strandLabel lab a`.
-/

namespace Grid

namespace Events

/-- The real line has a colouring by `l ≥ 1` colours in which every colour occurs between any
two heights: the numbers `q + i √2` with `q` rational have the colour `i`. -/
theorem exists_denseColours {l : ℕ} (hl : 0 < l) : ∃ χ : ℝ → Fin l, DenseColours χ := by
  classical
  have huniq : ∀ (x : ℝ) (i j : Fin l), (∃ q : ℚ, x = q + ((i : ℕ) : ℝ) * √2) →
      (∃ q : ℚ, x = q + ((j : ℕ) : ℝ) * √2) → i = j := by
    rintro x i j ⟨q, hq⟩ ⟨q', hq'⟩
    by_contra hij
    have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
    refine irrational_sqrt_two.intCast_mul hne ⟨q' - q, ?_⟩
    push_cast
    linarith
  refine ⟨fun x => if h : ∃ i : Fin l, ∃ q : ℚ, x = q + ((i : ℕ) : ℝ) * √2 then h.choose
    else ⟨0, hl⟩, fun k a b hab => ?_⟩
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_sub_right hab (((k : ℕ) : ℝ) * √2))
  have h : ∃ i : Fin l, ∃ q' : ℚ, (q : ℝ) + ((k : ℕ) : ℝ) * √2 = q' + ((i : ℕ) : ℝ) * √2 :=
    ⟨k, q, rfl⟩
  refine ⟨q + ((k : ℕ) : ℝ) * √2, by linarith, by linarith, ?_⟩
  simp only [dif_pos h]
  exact huniq _ _ _ h.choose_spec ⟨q, rfl⟩

/-- For a colouring of the real line in which every colour occurs between any two heights there
are increasing heights with prescribed colours. -/
theorem exists_strictMono_colour {κ : Type*} {χ : ℝ → κ} (hc : DenseColours χ) {n : ℕ}
    (rowlab : Fin n → κ) : ∃ β : Fin n → ℝ, StrictMono β ∧ ∀ r, χ (β r) = rowlab r := by
  choose β hβ₁ hβ₂ hχ using fun r : Fin n =>
    hc (rowlab r) ((r : ℕ) : ℝ) ((r : ℕ) + 1) (lt_add_one _)
  refine ⟨β, fun r s hrs => ?_, hχ⟩
  have h1 := hβ₂ r
  have h2 := hβ₁ s
  have h3 : (((r : ℕ) : ℝ) + 1) ≤ ((s : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hrs
  linarith

end Events

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- The rows that carry a strand on the left of the first column of the list of the columns of
a diagram are the heights of the rows met before the first column. -/
theorem init_eventsAt_eq_image {β : Fin n → ℝ} (hβ : StrictMono β) :
    Events.init (G.eventsAt β) = (G.rowsBefore 0).image β := by
  rw [G.init_eventsAt hβ.injective, rowsBefore_eq]

/-- **The colours of the strands of the list of the columns.**  Let the rows of a grid diagram,
whose columns are labelled by `lab`, lie at increasing heights `β` such that the colour of the
height of a row is the label of the column of its `O`.  Then the height that carries the strand
in position `a`, the one with `a` occupied heights below it, has the colour
`G.strandLabel lab a`. -/
theorem exists_mem_init_eventsAt_colour {κ : Type*} {χ : ℝ → κ} {lab : Fin n → κ}
    {β : Fin n → ℝ} (hβ : StrictMono β) (hc : ∀ r, χ (β r) = lab (G.O.symm r))
    (a : Fin G.braidStrands) :
    ∃ x ∈ Events.init (G.eventsAt β),
      ((Events.init (G.eventsAt β)).filter (· < x)).card = (a : ℕ) ∧
        χ x = G.strandLabel lab a := by
  refine ⟨β (G.strandRow a), ?_, ?_, ?_⟩
  · rw [G.init_eventsAt_eq_image hβ]
    exact Finset.mem_image_of_mem _ (G.strandRow_mem a)
  · rw [G.init_eventsAt_eq_image hβ, Events.card_filter_lt_image hβ]
    exact G.rankBefore_strandRow a
  · rw [hc, strandLabel]

/-- With coloured heights as in `Grid.Diagram.exists_mem_init_eventsAt_colour`, for a labelling
that is constant on the components, every column of the list of the columns joins two heights
of one colour, the label of the column. -/
theorem colour_eventsAt {κ : Type*} {χ : ℝ → κ} {lab : Fin n → κ}
    (hlab : ∀ j, lab (G.next j) = lab j) {β : Fin n → ℝ}
    (hc : ∀ r, χ (β r) = lab (G.O.symm r)) (j : Fin n) :
    χ (β (G.X j)) = lab j ∧ χ (β (G.O j)) = lab j := by
  refine ⟨?_, ?_⟩
  · rw [hc, ← G.lab_symm_X_eq hlab, Equiv.symm_apply_apply]
  · rw [hc, Equiv.symm_apply_apply]

/-- The height that the column `j` leaves, read off the list of the columns. -/
theorem getD_eventsAt_fst (β : Fin n → ℝ) (j : Fin n) :
    ((G.eventsAt β).getD (j : ℕ) 0).1 = β (G.X j) := by
  have hj : (j : ℕ) < (G.eventsAt β).length := by
    rw [length_eventsAt]
    exact j.isLt
  rw [List.getD_eq_getElem _ _ hj, G.getElem_eventsAt β j j.isLt]

end Diagram

end Grid
