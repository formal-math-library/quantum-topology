/-
The genus and the four-ball genus of the closure of a positive braid word.
-/
import Canon.Knot.FourBallGenus
import Canon.Lemmas.Lee.KnotValues

/-!
# The genus of the closure of a positive braid

The closure diagram of a positive braid word with `c` letters on `n` strands is positive, has `c`
crossings and `n` Seifert circles.  So a knot that is the closure of such a word is positive and
Rasmussen's invariant shows that its genus and its four-ball genus are both `(c - n + 1) / 2`.

## Main results

* `GridConcordance.isDiagramOfSphere_closureDiagram`: the closure diagram of a word is a diagram
  of every link of the sphere isotopic to a closed braid of the word.
* `GridConcordance.two_mul_genus_of_isClosedBraid_positive`: twice the genus is `c - n + 1`.
* `GridConcordance.fourBallGenus_eq_genus_of_isClosedBraid_positive`: the four-ball genus is the
  genus.
* `GridConcordance.exists_isClosedBraid_of_isClosure`: a closure of the braid of a word is a
  closed braid of that word, up to isotopy.
-/

open scoped Manifold

namespace GridConcordance

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The closure diagram of a braid word, directed along the braid, is a diagram of every link of
the three-sphere that is isotopic to the image of a closed braid of the word. -/
theorem isDiagramOfSphere_closureDiagram {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hL : Braid.IsClosedBraid w L) (hK : L.toSphere.IsotopicB K) :
    (Braid.closureDiagram w).IsDiagramOfSphere (Braid.closureOrientation w) K :=
  hL.isDiagramOf.toSphere.of_isotopic hK

/-- The closure diagram of a positive braid word is a positive diagram. -/
theorem isPositive_closureDiagram (hw : ∀ a ∈ w, a.2 = true) :
    (Braid.closureDiagram w).IsPositive (Braid.closureOrientation w) :=
  fun c => (Braid.sign_closureOrientation w c).trans (if_pos (hw _ (List.get_mem w c)))

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot that is the closure of a positive braid word is a positive knot. -/
theorem isPositive_of_isClosedBraid_positive (hw : ∀ a ∈ w, a.2 = true)
    (hL : Braid.IsClosedBraid w L) (hK : L.toSphere.IsotopicB K) : Knot.IsPositive K :=
  ⟨_, _, isDiagramOfSphere_closureDiagram hL hK, isPositive_closureDiagram hw⟩

/-- A knot that is the closure of a positive braid word has four-ball genus equal to its genus,
as every positive knot does. -/
theorem fourBallGenus_eq_genus_of_isClosedBraid_positive (hw : ∀ a ∈ w, a.2 = true)
    (hL : Braid.IsClosedBraid w L) (hK : L.toSphere.IsotopicB K) :
    Knot.fourBallGenus K = Knot.genus K :=
  (KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere
    (isPositive_of_isClosedBraid_positive hw hL hK) (isDiagramOfSphere_closureDiagram hL hK)).2

/-- **The genus of the closure of a positive braid.**  If a knot is the closure of a positive
word of `c` letters on `n` strands, twice its genus is `c - n + 1`: Rasmussen's invariant of the
closure diagram is `c - n + 1`, and for a positive knot it is twice the genus. -/
theorem two_mul_genus_of_isClosedBraid_positive (hw : ∀ a ∈ w, a.2 = true)
    (hL : Braid.IsClosedBraid w L) (hK : L.toSphere.IsotopicB K) :
    2 * (Knot.genus K : ℤ) = (w.length : ℤ) - n + 1 := by
  have hd := isDiagramOfSphere_closureDiagram hL hK
  have hpos := isPositive_closureDiagram (n := n) hw
  have hs : KhovanovB.rasmussenS (Braid.closureDiagram w) (Braid.closureOrientation w) =
      (w.length : ℤ) - n + 1 := by
    rw [KhovanovB.rasmussenS_of_isPositive _ hd.isPlanar hd.numComponents_eq hpos,
      Braid.numCircles_closureDiagram_of_forall_eq_true hw]
    rfl
  obtain ⟨h1, h2⟩ := KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere
    (isPositive_of_isClosedBraid_positive hw hL hK) hd
  rw [h2] at h1
  exact h1.symm.trans hs

/-- A closure of the braid that a word represents gives a knot isotopic to a closed braid of
that word. -/
theorem exists_isClosedBraid_of_isClosure
    (h : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid w L' ∧ L'.IsotopicB L := by
  obtain ⟨w₀, L₀, hw₀, hL₀, hiso⟩ := h
  obtain ⟨L', hL', hiso'⟩ := hL₀.exists_isotopic_of_mk_eq hw₀
  exact ⟨L', hL', hiso'.symm.trans hiso⟩

end GridConcordance
