/-
Tilde homology of the grid with the axis in its extreme axis grading.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisTilde

/-!
# The top of tilde homology in the extreme axis grading

If the complex outside the axis is exact exactly off an interval of total Alexander gradings, the
slice is exact exactly off that interval lengthened by `n` at the top
(`Grid.BraidGrid.isExactOn_axisSlice_interval`).  So in the extreme grading of the axis tilde
homology vanishes above the new top and not at it (`Grid.BraidGrid.gridHomology_axisSlice_top`).

## Main results

* `Grid.BraidGrid.alexander_axisComponent_eq_iff`
* `Grid.BraidGrid.isExactOn_axisSlice_interval`
* `Grid.BraidGrid.gridHomology_axisSlice_top`
-/

open Finset FloerLinks.Detection

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m) (r : Fin w.length → Bool)
  (e : Bool) {k : Type*} [Field k] (hn : 0 < n) (S : SignAssignment (size w + 2))
  (T' : SignAssignment (size w - n + 1))

/-- The identities inside and outside give a state of the slice. -/
theorem inAxisSlice_axisState (p : Equiv.Perm (Fin (n + 1)) × Equiv.Perm (Fin (size w - n + 1))) :
    InAxisSlice w n (axisState w hnm p) :=
  (inAxisSlice_iff_exists w hnm _).2 ⟨_, _, rfl⟩

/-- **The slice is one extreme grading of the axis.** -/
theorem alexander_axisComponent_eq_iff (x : Equiv.Perm (Fin (size w + 2))) :
    (axisDiagram w hnm r e).alexander x (axisComponent w hnm r e) =
        (axisDiagram w hnm r e).alexander (axisState w hnm (1, 1)) (axisComponent w hnm r e) ↔
      InAxisSlice w n x := by
  rw [← sub_eq_zero, alexander_axisComponent_sub, inAxisSlice_iff w hnm,
    (inAxisSlice_iff w hnm _).1 (inAxisSlice_axisState w hnm (1, 1))]
  cases e <;> simp [sub_eq_zero] <;> norm_cast; exact eq_comm

variable {L : ℕ} {s₀ : ℤ}
  (hout : ∀ a, IsExactOn (weightedMatrix T'
      (forbidWeight (axisOuterCells w hnm hn r) (1 : Fin _ × Fin _ → k)))
      {v | (axisDiagram w hnm r e).totalAlexander (axisState w hnm (1, v)) = a} ↔
    a < s₀ - L ∨ s₀ < a)

include hout

/-- **The slice is exact exactly off the interval lengthened by `n`.** -/
theorem isExactOn_axisSlice_interval (a : ℤ) :
    IsExactOn (weightedMatrix S
          (forbidWeight (axisDiagram w hnm r e).markCells (1 : Fin _ × Fin _ → k)))
        {x | InAxisSlice w n x ∧ (axisDiagram w hnm r e).totalAlexander x = a} ↔
      a < s₀ - L ∨ s₀ + n < a := by
  rw [isExactOn_axisSlice_iff w hnm r e hn S T' a]
  have key : ∀ s : Finset (Fin n), IsExactOn (weightedMatrix T'
      (forbidWeight (axisOuterCells w hnm hn r) (1 : Fin _ × Fin _ → k)))
      {v | (axisDiagram w hnm r e).totalAlexander (axisState w hnm (1, v)) + s.card = a} ↔
      a - s.card < s₀ - L ∨ s₀ < a - s.card := fun s => by
    rw [← hout]
    refine iff_of_eq (congrArg _ (Set.ext fun v => ?_))
    simp only [Set.mem_ofPred_eq]
    omega
  simp only [key]
  constructor
  · intro h
    by_contra hc
    obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (n := (a - s₀).toNat) (by rw [card_univ, Fintype.card_fin]; omega)
    have := h s
    rw [hs] at this
    omega
  · intro h s
    have : s.card ≤ n := (card_le_univ s).trans (Fintype.card_fin n).le
    omega

/-- **In the extreme grading of the axis tilde homology has its top at `s₀ + n`.** -/
theorem gridHomology_axisSlice_top :
    (∀ d s, s (axisComponent w hnm r e) = (axisDiagram w hnm r e).alexander
          (axisState w hnm (1, 1)) (axisComponent w hnm r e) →
        ((s₀ + n : ℤ) : ℚ) < ∑ c, s c →
        Subsingleton ((axisDiagram w hnm r e).gridHomology k S.sign Finset.univ d s)) ∧
      ∃ d s, s (axisComponent w hnm r e) = (axisDiagram w hnm r e).alexander
          (axisState w hnm (1, 1)) (axisComponent w hnm r e) ∧
        ∑ c, s c = ((s₀ + n : ℤ) : ℚ) ∧
        Nontrivial ((axisDiagram w hnm r e).gridHomology k S.sign Finset.univ d s) := by
  classical
  set G := axisDiagram w hnm r e
  have hQ := G.containsMarks_markCells
  constructor
  · intro d s hs hlt
    refine (G.subsingleton_gridHomology_univ_iff (S.isSignFunction k) d s).2
      (isExactAt_of_isExactOn hQ (fun z hz => by
        simp only [Set.mem_ofPred_eq, (hQ.grading_tgt z hz).2]) ?_ d)
    by_cases hex : ∃ x, G.alexander x = s
    swap
    · intro z hz _
      refine ⟨0, by simp, fun y hy => absurd ⟨y, hy⟩ hex⟩
    obtain ⟨x₀, hx₀⟩ := hex
    have hta : ((s₀ + n : ℤ) : ℚ) < G.totalAlexander x₀ := by
      rw [Diagram.totalAlexander_cast, hx₀]
      exact hlt
    refine ((isExactOn_axisSlice_interval w hnm r e hn S T' hout (G.totalAlexander x₀)).2
      (Or.inr (by exact_mod_cast hta))).of_summand (fun x hx => ?_) fun x _ y _ h => ?_
    · have hx : G.alexander x = s := hx
      refine ⟨(alexander_axisComponent_eq_iff w hnm r e x).1 (by rw [hx]; exact hs), ?_⟩
      rw [Diagram.totalAlexander, Diagram.totalAlexander, hx, hx₀]
    · show G.alexander x = s ↔ G.alexander y = s
      rw [(grading_eq_of_ne_zero (G := G) S h).2.1]
  · by_contra! hno
    have hnot : ¬ IsExactOn (weightedMatrix S (forbidWeight G.markCells (1 : Fin _ × Fin _ → k)))
        {x | InAxisSlice w n x ∧ G.totalAlexander x = s₀ + n} := fun h => by
      have := (isExactOn_axisSlice_interval w hnm r e hn S T' hout (s₀ + n)).1 h
      omega
    refine hnot (isExactOn_of_isExactAt hQ (fun x y hxy hx => ?_) fun x hx d => ?_)
    · refine ⟨(alexander_axisComponent_eq_iff w hnm r e y).1 ?_, ?_⟩
      · rw [← hxy]
        exact (alexander_axisComponent_eq_iff w hnm r e x).2 hx.1
      · rw [Diagram.totalAlexander, ← hxy]
        exact hx.2
    · refine (G.subsingleton_gridHomology_univ_iff (S.isSignFunction k) d _).1
        (not_nontrivial_iff_subsingleton.1 fun hne => ?_)
      refine not_nontrivial_iff_subsingleton.2 (hno d (G.alexander x)
        ((alexander_axisComponent_eq_iff w hnm r e x).2 hx.1) ?_) hne
      rw [← Diagram.totalAlexander_cast, hx.2]

end Grid.BraidGrid
