/-
The link homology of Khovanov and Rozansky for n = 2 does not depend on the diagram.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Khovanov.RationalCoefficients
import Canon.Lemmas.KhovanovRozansky.ClosedDiagram
import Canon.Lemmas.KhovanovRozansky.SlTwoKhovanov
import Canon.Lemmas.KhovanovRozansky.UnknotDiagram
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Independence of the diagram for `n = 2`

For `n = 2` the homology of an oriented link diagram is the rational Khovanov homology of the
mirror image of the diagram with the second degree reversed, and Khovanov homology is invariant
under the Reidemeister moves.  So two diagrams of isotopic links have isomorphic homology in
every bidegree.

## Main results

* `KhovanovRozansky.nonempty_linkHomology_two_linearEquiv_of_isDiagramOf`: two oriented diagrams
  of isotopic links have isomorphic homology for `n = 2`.
* `KhovanovRozansky.nonempty_linkHomology_two_linearEquiv_rat_tensor`: the homology for `n = 2`
  of a diagram of `L` is the Khovanov homology of any diagram of the mirror image of `L`,
  tensored with `ℚ`, with the second degree reversed.
* `KhovanovRozansky.subsingleton_linkHomology_two_of_lt`: for `n = 2` the homology of a planar
  diagram vanishes in the cohomological degrees above the number of the crossings that are
  positive in the mirror image.
* `KhovanovRozansky.finrank_linkHomology_of_isDiagramOf_unknot`: the homology of a diagram of the
  unknot without crossings, for every `n`; `KhovanovRozansky.exists_isDiagramOf_unknot`: there is
  such a diagram.
* `KhovanovRozansky.finrank_linkHomology_of_numCrossings_eq_zero_of_loops_eq_zero`: the homology
  of a diagram without crossings and without loops.
-/

open scoped Manifold TensorProduct

namespace KhovanovRozansky

attribute [local instance 2000] chartedSpaceSelf

variable {k : ℕ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}

/-- For `n = 2` the homology of a diagram of `L` is the rational Khovanov homology, with the
second degree reversed, of every diagram of the mirror image of `L`. -/
theorem nonempty_linkHomology_two_linearEquiv_homology_of_isDiagramOf_mirror
    (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L.mirror) (i j : ℤ) :
    Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ] KhovanovB.homology ℚ D' o' i (-j)) := by
  obtain ⟨e₁⟩ := nonempty_linkHomology_linearEquiv_homology_mirror D o hD.isPlanar i j
  obtain ⟨e₂⟩ := KhovanovB.nonempty_homologyEquiv_of_planarChain ℚ (hD.mirror.planarChain hD') i
    (-j)
  exact ⟨e₁.trans e₂⟩

/-- For `n = 2` the homology of a diagram of `L` is the Khovanov homology with integer
coefficients of every diagram of the mirror image of `L`, tensored with `ℚ`, with the second
degree reversed. -/
theorem nonempty_linkHomology_two_linearEquiv_rat_tensor
    (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L.mirror) (i j : ℤ) :
    Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ] ℚ ⊗[ℤ] KhovanovB.homology ℤ D' o' i (-j)) := by
  obtain ⟨e₁⟩ := nonempty_linkHomology_two_linearEquiv_homology_of_isDiagramOf_mirror hD hD' i j
  obtain ⟨e₂⟩ := KhovanovB.nonempty_rat_tensor_homology_linearEquiv D' o' i (-j)
  exact ⟨e₁.trans e₂.symm⟩

/-- For `n = 2` two oriented diagrams of isotopic links have isomorphic homology in every
bidegree. -/
theorem nonempty_linkHomology_two_linearEquiv_of_isDiagramOf
    (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L') (hL : L.IsotopicB L') (i j : ℤ) :
    Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ] linkHomology 2 D' o' i j) := by
  obtain ⟨e₁⟩ := nonempty_linkHomology_two_linearEquiv_homology_of_isDiagramOf_mirror
    (hD.of_isotopic hL) hD'.mirror i j
  obtain ⟨e₂⟩ := nonempty_linkHomology_linearEquiv_homology_mirror D' o' hD'.isPlanar i j
  exact ⟨e₁.trans e₂.symm⟩

/-- For `n = 2` the homology of a planar diagram vanishes in the cohomological degree `i` when
`i`, raised by the number of the crossings that are negative in the mirror image, exceeds the
number of crossings: the Khovanov bracket of the mirror image has no chains there. -/
theorem subsingleton_linkHomology_two_of_lt (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsPlanar) {i : ℤ} (j : ℤ)
    (hi : (D.mirror.numCrossings : ℤ) < i + (Finset.univ.filter fun c : Fin D.mirror.numCrossings =>
      D.mirror.sign ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = -1).card) :
    Subsingleton (linkHomology 2 D o i j) := by
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv_homology_mirror D o hD i j
  have : Subsingleton (KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i
      (-j)) :=
    KhovanovB.subsingleton_bracketHomology_of_gt ℚ D.mirror _ hi
  exact e.toEquiv.subsingleton

/-- The homology of a diagram of the unknot without crossings is one-dimensional in the
cohomological degree `0` and the degrees `1 - n, 3 - n, …, n - 1`, and zero otherwise. -/
theorem finrank_linkHomology_of_isDiagramOf_unknot (hD : D.IsDiagramOf o Knot.unknot)
    (hc : D.numCrossings = 0) (n : ℕ) (i j : ℤ) :
    Module.finrank ℚ (linkHomology n D o i j)
      = if i = 0 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  have hl := loops_eq_of_isDiagramOf_of_numCrossings_eq_zero hD hc
  have h0 := finite_and_finrank_homology_complex_of_loops_eq_one D (linkOrientation D o) hc hl n
    (fun _ => false) _ 0 j (linkComplex n D o 0 j) rfl i
  have h1 := finite_and_finrank_homology_complex_of_loops_eq_one D (linkOrientation D o) hc hl n
    (fun _ => false) _ 1 j (linkComplex n D o 1 j) rfl i
  have hF0 := h0.1
  have hF1 := h1.1
  show Module.finrank ℚ (((linkComplex n D o 0 j).homology i) ×
    ((linkComplex n D o 1 j).homology i)) = _
  rw [Module.finrank_prod, h0.2, h1.2]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [h01]

/-- The homology of a diagram without crossings and without loops is the ground field in the
bidegree `(0, 0)`, and zero otherwise. -/
theorem finrank_linkHomology_of_numCrossings_eq_zero_of_loops_eq_zero (D : Diagram.PD)
    (o : D.Orientation) (hc : D.numCrossings = 0) (hl : D.loops = 0) (n : ℕ) (i j : ℤ) :
    Module.finrank ℚ (linkHomology n D o i j) = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h0 := finite_and_finrank_homology_complex_of_loops_eq_zero D (linkOrientation D o) hc hl n
    (fun _ => false) _ 0 j (linkComplex n D o 0 j) rfl i
  have h1 := finite_and_finrank_homology_complex_of_loops_eq_zero D (linkOrientation D o) hc hl n
    (fun _ => false) _ 1 j (linkComplex n D o 1 j) rfl i
  have hF0 := h0.1
  have hF1 := h1.1
  show Module.finrank ℚ (((linkComplex n D o 0 j).homology i) ×
    ((linkComplex n D o 1 j).homology i)) = _
  rw [Module.finrank_prod, h0.2, h1.2]
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  simp [h10]

end KhovanovRozansky
