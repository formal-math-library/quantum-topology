/-
The link of a planar grid diagram is a closed braid of the braid word of the diagram.
-/
import Canon.Lemmas.Grid.CylinderFlip
import Canon.Lemmas.Grid.CylinderReading
import Canon.Lemmas.Grid.CylinderWindows
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.Bend

/-!
# The link of a grid diagram as a closed braid

A link in grid position for a planar grid diagram `G` is isotopic to a closed braid of the braid
word `Grid.Diagram.braidWord G`, about an axis parallel to the columns of the diagram.

The isotopy is made of five steps.  The link is isotopic to the standard link of the diagram
(`Grid.Diagram.isotopic_of_isGridCurve`).  The standard link is bent onto a cylinder of large
radius about the third coordinate axis (`Knot.Link.exists_isotopic_bend`), the columns becoming
half-planes through the axis.  On the cylinder, the horizontal segments whose `X` lies on the left
of their `O` are turned around the back of the cylinder (`Grid.Diagram.isotopic_bent_flipped`);
the angle about the axis is then made strictly increasing, keeping every vertical segment in a
small window of angles around its column (`Grid.Diagram.exists_windows_isotopic_flipped`); and
such a link is read as a closed braid
(`Grid.Diagram.exists_isClosedBraidFrom_isotopic_of_windows`).

## Main results

* `Grid.Diagram.exists_isClosedBraidFrom_isotopic`, `Grid.Diagram.exists_isClosedBraid_isotopic`:
  a link in grid position for `G` is isotopic to a closed braid of `G.braidWord`; the slots of
  the components of the closed braid are read off the rows met before the first column.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Every sequence of integers indexed by the integers is the sequence of the increments of
another one. -/
theorem exists_forall_add_one_eq_add (δ : ℤ → ℤ) : ∃ W : ℤ → ℤ, ∀ q, W (q + 1) = W q + δ q := by
  refine ⟨fun q => ∑ j ∈ Finset.range q.toNat, δ j -
    ∑ j ∈ Finset.range (-q).toNat, δ (-(j : ℤ) - 1), fun q => ?_⟩
  rcases le_or_gt 0 q with hq | hq
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    have h1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have h2 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have h3 : (-(m : ℤ)).toNat = 0 := by omega
    simp only [h1, h2, h3, Int.toNat_natCast, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = -(m : ℤ) - 1 := ⟨(-q - 1).toNat, by omega⟩
    have h1 : (-(m : ℤ) - 1 + 1).toNat = 0 := by omega
    have h2 : (-(m : ℤ) - 1).toNat = 0 := by omega
    have h3 : (-(-(m : ℤ) - 1 + 1)).toNat = m := by omega
    have h4 : (-(-(m : ℤ) - 1)).toNat = m + 1 := by omega
    simp only [h1, h2, h3, h4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring

/-- **The link of a grid diagram is a closed braid of its braid word, with the slots of its
components.**  A link of `ℝ³` in grid position for the planar grid diagram `G` is isotopic to a
closed braid of the braid word of `G`: bent onto a cylinder of large radius about an axis
parallel to the columns, with the horizontal segments that run towards the left turned around
the back of the cylinder, the link winds around the axis with increasing angle, and the
crossings that it makes in the columns are the letters of the word.  The numbering of the
components is kept: the strand in a row `j` met before the first column sits in the slot
`rankBefore 0 j`, and this slot lies on the cycle of the slot `f c` in which the component `c`
of the closed braid starts, where `c` is the component of the diagram that has the `O` of the
row `j` in one of its columns. -/
theorem exists_isClosedBraidFrom_isotopic (G : Diagram n) {l : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (start : Fin l → Fin n)
    (hL : G.IsGridLink L start) :
    ∃ (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (f : Fin l → Fin G.braidStrands),
      Braid.IsClosedBraidFrom G.braidWord f C ∧ L.IsotopicB C ∧
      ∀ (j : Fin n) (hj : j ∈ G.rowsBefore 0), ∃ (c : Fin l) (q : ℕ),
        j = G.O ((G.next ^ q) (start c)) ∧
        (Braid.strandPerm G.braidWord).SameCycle (f c)
          ⟨G.rankBefore 0 j, G.rankBefore_lt (Nat.zero_le n) hj⟩ := by
  obtain ⟨hstart, hgrid⟩ := hL
  -- the link is isotopic to the standard link of the diagram
  have h₁ : L.IsotopicB (G.gridLink start hstart.1) :=
    isotopic_of_isGridCurve hstart.1 hgrid (isGridCurve_gridLink G start hstart.1)
  -- the standard link is bent onto a cylinder of radius `1 / κ`, for a small `κ`
  obtain ⟨κ₀, hκ₀, hbend⟩ := (G.gridLink start hstart.1).exists_isotopic_bend
  set κ : ℝ := min κ₀ (min (1 / 2) (π / (n + 1))) with hκdef
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hκ : 0 < κ := lt_min hκ₀ (lt_min (by norm_num) (div_pos pi_pos hn1))
  have hκhalf : κ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκn : κ * n < π := by
    have h1 : κ * (n + 1) ≤ π := (le_div_iff₀ hn1).1 ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hr₀ : 1 < 1 / κ := by
    rw [lt_div_iff₀ hκ]
    linarith
  obtain ⟨L₀, hL₀, h₂⟩ := hbend κ hκ (min_le_left _ _)
  -- the numbers of turns made by the components around the back of the cylinder
  have hW : ∀ k : Fin l, ∃ W : ℤ → ℤ, ∀ q, W (q + 1) = W q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0 :=
    fun k => exists_forall_add_one_eq_add _
  choose W hW using hW
  -- the segments that run towards the left are turned around the back
  obtain ⟨F, hF, h₃⟩ := G.isotopic_bent_flipped start hstart hκ hκn hr₀ W hW L₀ hL₀
  -- the angle is made increasing, in windows of half-width `κ / 4` around the columns
  obtain ⟨Θ, L₁, hΘ, hΘ', hΘper, hwin, hL₁, h₄⟩ :=
    G.exists_windows_isotopic_flipped start hstart hκ hκn (w := κ / 4) (by positivity)
      (by linarith) hr₀ W hW F hF
  -- the link is read as a closed braid
  obtain ⟨C, f, hC, h₅, hslot⟩ := G.exists_isClosedBraidFrom_isotopic_of_windows start hstart hκ
    (hκn.le.trans (by linarith [pi_pos])) (w := κ / 4) (by positivity) (by linarith) hr₀ Θ W hW
    hΘ hΘ' hΘper hwin L₁ hL₁
  exact ⟨C, f, hC, h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))), hslot⟩

/-- **The link of a grid diagram is a closed braid of its braid word.**  A link of `ℝ³` in grid
position for the planar grid diagram `G` is isotopic to a closed braid of the braid word of
`G`. -/
theorem exists_isClosedBraid_isotopic (G : Diagram n) {l : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (start : Fin l → Fin n)
    (hL : G.IsGridLink L start) :
    ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      Braid.IsClosedBraid G.braidWord C ∧ L.IsotopicB C := by
  obtain ⟨C, f, hC, hiso, -⟩ := G.exists_isClosedBraidFrom_isotopic L start hL
  exact ⟨C, ⟨f, hC⟩, hiso⟩

end Diagram

end Grid
