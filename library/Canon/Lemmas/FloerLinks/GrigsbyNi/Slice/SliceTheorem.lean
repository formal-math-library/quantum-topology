/-
Tilde homology of a word with its axis in the extreme grading of the axis, from the bound on the
gathered marks.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisSliceTop
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusOuter
import Canon.Lemmas.Grid.SpinSign

/-!
# The extreme slice of a word with its axis

Let every component of the closed word run through a cut position and let the gathered marks have
one class at most.  Then in the extreme grading of the axis the slice is exact exactly off an
interval of total Alexander gradings that begins `size w - n` below some `s` and ends at `s + n`,
so tilde homology there has its top at `s + n`.  A word on the cut strands appended moves
`2 s - l` down by its exponent sum, `l` the number of components with the axis.

## Main definitions and results

* `Grid.BraidGrid.HasOneMarkClass`, `Grid.BraidGrid.IsSliceTop`
* `Grid.BraidGrid.exists_isSliceTop`
* `Grid.BraidGrid.IsSliceTop.two_mul_append`
-/

open Module FloerLinks.Detection

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m) (e : Bool)

/-- The gathered marks of the designed grid of the word have one class at most. -/
def HasOneMarkClass (n : ℕ) : Prop :=
  ∃ T : SignAssignment (size w - n + 1),
    let D := (weightedMatrix T (foldWeight (fusedCol w (n := n)) (fusedRow w)
      (cutHom w n ∘ (diagram w (crossings w)).markWeight ℚ))).vecMulLinear.restrictScalars ℚ
    Module.Finite ℚ (↥(LinearMap.ker D) ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) ∧
      finrank ℚ (↥(LinearMap.ker D) ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) ≤ 1

/-- Over `ℚ` the slice of the grid with the axis is exact exactly off the interval of total
Alexander gradings from `s - (size w - n)` to `s + n`, and tilde homology in the extreme grading
of the axis has its top at `s + n`. -/
structure IsSliceTop (n : ℕ) (hnm : n ≤ m) (e : Bool) (s : ℤ) : Prop where
  /-- The slice is exact exactly off the interval. -/
  exact_iff : ∀ (S : SignAssignment (size w + 2)) (a : ℤ),
    IsExactOn (weightedMatrix S (forbidWeight (axisDiagram w hnm (crossings w) e).markCells
          (1 : Fin _ × Fin _ → ℚ)))
        {x | InAxisSlice w n x ∧ (axisDiagram w hnm (crossings w) e).totalAlexander x = a} ↔
      a < s - (size w - n : ℕ) ∨ s + n < a
  /-- Above the top tilde homology of the extreme axis grading vanishes. -/
  subsingleton : ∀ (S : SignAssignment (size w + 2)) d t,
    t (axisComponent w hnm (crossings w) e) =
        (axisDiagram w hnm (crossings w) e).alexander (axisState w hnm (1, 1))
          (axisComponent w hnm (crossings w) e) →
      ((s + n : ℤ) : ℚ) < ∑ c, t c →
      Subsingleton ((axisDiagram w hnm (crossings w) e).gridHomology ℚ S.sign Finset.univ d t)
  /-- At the top it does not vanish. -/
  exists_nontrivial : ∀ S : SignAssignment (size w + 2), ∃ d t,
    t (axisComponent w hnm (crossings w) e) =
        (axisDiagram w hnm (crossings w) e).alexander (axisState w hnm (1, 1))
          (axisComponent w hnm (crossings w) e) ∧
      ∑ c, t c = ((s + n : ℤ) : ℚ) ∧
      Nontrivial ((axisDiagram w hnm (crossings w) e).gridHomology ℚ S.sign Finset.univ d t)

variable {w hnm e}

/-- The top is determined. -/
theorem IsSliceTop.unique {s s' : ℤ} (h : IsSliceTop w n hnm e s)
    (h' : IsSliceTop w n hnm e s') : s = s' := by
  obtain ⟨S⟩ := nonempty_signAssignment (size w + 2)
  have h₁ := (h.exact_iff S (s + n)).symm.trans (h'.exact_iff S (s + n))
  have h₂ := (h.exact_iff S (s' + n)).symm.trans (h'.exact_iff S (s' + n))
  omega

variable (w hnm e)

/-- **The extreme slice has one interval**, whose place is read off the outer Euler
characteristic. -/
theorem exists_isSliceTop_outerEuler (hn : 0 < n)
    (hcut : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w (crossings w)).comp c = (diagram w (crossings w)).comp (colIdx w (.left k)))
    (hone : HasOneMarkClass w n) :
    ∃ s, IsSliceTop w n hnm e s ∧ ∃ u : ℤˣ, outerEuler w hnm e Fin.revPerm =
      (u : ℤ) • (LaurentPolynomial.T s * (1 - LaurentPolynomial.T (-1)) ^ (size w - n)) := by
  obtain ⟨T, hfin, hle⟩ := hone
  obtain ⟨s, hout, hu⟩ := exists_outer_exact w hn hnm e Fin.revPerm hcut T hfin hle
  replace hout : ∀ a, IsExactOn (weightedMatrix T
      (forbidWeight (axisOuterCells w hnm hn (crossings w)) (1 : Fin _ × Fin _ → ℚ)))
      {v | (axisDiagram w hnm (crossings w) e).totalAlexander (axisState w hnm (1, v)) = a} ↔
      a < s - (size w - n : ℕ) ∨ s < a := by
    simpa only [axisState, mul_one] using hout
  exact ⟨s, ⟨fun S a => isExactOn_axisSlice_interval w hnm (crossings w) e hn S T hout a,
    fun S => (gridHomology_axisSlice_top w hnm (crossings w) e hn S T hout).1,
    fun S => (gridHomology_axisSlice_top w hnm (crossings w) e hn S T hout).2⟩, hu⟩

/-- **The extreme slice is exact exactly off one interval**, not exact at its top. -/
theorem exists_isSliceTop (hn : 0 < n)
    (hcut : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w (crossings w)).comp c = (diagram w (crossings w)).comp (colIdx w (.left k)))
    (hone : HasOneMarkClass w n) : ∃ s, IsSliceTop w n hnm e s :=
  (exists_isSliceTop_outerEuler w hnm e hn hcut hone).imp fun _ h => h.1

/-- **A word on the cut strands moves the top affinely.** -/
theorem IsSliceTop.two_mul_append (hn : 0 < n) (v : List (Fin (m - 1) × Bool))
    (hv : ∀ l ∈ v, (l.1 : ℕ) + 1 < n)
    (hcut : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w (crossings w)).comp c = (diagram w (crossings w)).comp (colIdx w (.left k)))
    (hcut' : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧ (diagram (w ++ v) (crossings (w ++ v))).comp c =
      (diagram (w ++ v) (crossings (w ++ v))).comp (colIdx (w ++ v) (.left k)))
    (hone : HasOneMarkClass w n) (hone' : HasOneMarkClass (w ++ v) n) {s s' : ℤ}
    (hs : IsSliceTop w n hnm e s) (hs' : IsSliceTop (w ++ v) n hnm e s') :
    2 * s' - Fintype.card (axisDiagram (w ++ v) hnm (crossings (w ++ v)) e).Component =
      2 * s - Fintype.card (axisDiagram w hnm (crossings w) e).Component -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
          (Braid.BraidGroup.mk m (FreeGroup.mk v))) := by
  obtain ⟨s₀, h₀, u, hu⟩ := exists_isSliceTop_outerEuler w hnm e hn hcut hone
  obtain ⟨s₁, h₁, u', hu'⟩ := exists_isSliceTop_outerEuler (w ++ v) hnm e hn hcut' hone'
  rw [hs.unique h₀, hs'.unique h₁]
  exact two_mul_place_append w hnm e hn _ v hv hu hu'

end Grid.BraidGrid
