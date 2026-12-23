/-
The Khovanov stable homotopy type: the theorem of Lipshitz and Sarkar from its blocks.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Homology
import Canon.Khovanov.Spectrum
import Canon.Khovanov.SpectrumLeft
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The Khovanov stable homotopy type from its blocks

The theorem of Lipshitz and Sarkar on the Khovanov spectra of an oriented link diagram has four
parts: the spectra exist; their reduced cohomology is Khovanov homology; any two spectra of one
diagram are stably homotopy equivalent, whatever functor, dimension and little boxes were chosen
and whichever of the two ladybug matchings was used; and the spectra of two diagrams of one link
are stably homotopy equivalent.  This file derives the theorem from three blocks, taken as
hypotheses:

* the cohomology of a Khovanov spectrum is the Khovanov homology of the diagram;
* two Khovanov spectra of one diagram are stably homotopy equivalent;
* for a relabelling of a diagram and for each of the three Reidemeister moves, some Khovanov
  spectrum of the one diagram is stably homotopy equivalent to some Khovanov spectrum of the
  other.

The remaining steps are proved here.  Existence is that of the Khovanov functor and of its
spatial refinements (`KhovanovB.exists_isSpectrum`).  A chain of relabellings and Reidemeister
moves through planar codes joins two diagrams of one link
(`Diagram.PD.IsDiagramOf.planarChain`), and the spectra are carried along the chain by the third
block and the second.  The spectra made with the left pair are the
spectra of the diagram turned over (`KhovanovB.isSpectrumLeft_iff_turnOver`), which is a diagram
of the same link (`Diagram.PD.planarChain_turnOver`).

## Main results

* `KhovanovB.stablyEquivalent_of_planarChain_of_steps`: invariance along a chain of moves, from
  invariance under each step.
* `KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent_of_blocks`: the theorem, from the
  three blocks.
-/

open scoped Manifold

open CategoryTheory Diagram

namespace KhovanovB

section Blocks

variable {j : ℤ}
  (hind : ∀ (D : PD) (o : D.Orientation) (X X' : Topology.FormalSuspension.{0}),
    IsSpectrum D o {j} X → IsSpectrum D o {j} X' → X.StablyEquivalent X')
  (hiso : ∀ X Y : Σ D : PD, D.Orientation, PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out →
    ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T)
  (hcurl : ∀ (ccw firstOver : Bool) (X Y : Σ D : PD, D.Orientation),
    PD.AddsOrientedCurl ccw firstOver X Y →
      ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T)
  (hbigon : ∀ (parallel firstPositive : Bool) (X Y : Σ D : PD, D.Orientation),
    PD.AddsOrientedBigon parallel firstPositive X Y → PD.SameGenus X.1 Y.1 →
      ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T)
  (htriangle : ∀ (tm tb mb : Bool) (X Y : Σ D : PD, D.Orientation),
    PD.FlipsOrientedTriangle tm tb mb X Y →
      ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T)

include hind hiso hcurl hbigon htriangle

/-- **Invariance along a chain of moves.**  Suppose that two Khovanov spectra of one diagram in
the quantum grading `j` are always stably homotopy equivalent, and that for every relabelling
and for every oriented Reidemeister move, of each of the three kinds, some Khovanov spectrum of
the diagram before is stably homotopy equivalent to some Khovanov spectrum of the diagram after.
Then along every chain of relabellings and Reidemeister moves through planar codes, every
Khovanov spectrum of the first diagram is stably homotopy equivalent to every Khovanov spectrum
of the last. -/
theorem stablyEquivalent_of_planarChain_of_steps {X Y : Σ D : PD, D.Orientation}
    (h : PD.PlanarChain X Y) {S T : Topology.FormalSuspension.{0}}
    (hS : IsSpectrum X.1 X.2 {j} S) (hT : IsSpectrum Y.1 Y.2 {j} T) : S.StablyEquivalent T := by
  have hmove : ∀ (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)
      (X Y : Σ D : PD, D.Orientation), PD.IsOrientedMove τ X Y →
      ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T := by
    rintro (⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩) X Y hm
    · exact hcurl ccw firstOver X Y hm
    · exact hbigon parallel firstPositive X Y hm.1 hm.2
    · exact htriangle tm tb mb X Y hm
  have key : ∀ X Y : Σ D : PD, D.Orientation, PD.PlanarChain X Y →
      ∀ S T : Topology.FormalSuspension.{0}, IsSpectrum X.1 X.2 {j} S →
        IsSpectrum Y.1 Y.2 {j} T → S.StablyEquivalent T := by
    intro X Y h
    refine PD.PlanarChain.rel (R := fun X Y => ∀ S T : Topology.FormalSuspension.{0},
      IsSpectrum X.1 X.2 {j} S → IsSpectrum Y.1 Y.2 {j} T → S.StablyEquivalent T)
      (fun X S T hS hT => hind X.1 X.2 S T hS hT) ?_ ?_ h
    · intro X Y Z hXY hYZ S T hS hT
      obtain ⟨U, hU⟩ := exists_isSpectrum Y.1 Y.2 {j}
      exact (hXY S U hS hU).trans (hYZ U T hU hT)
    · intro X Y hstep S T hS hT
      have hex : ∃ S' T', IsSpectrum X.1 X.2 {j} S' ∧ IsSpectrum Y.1 Y.2 {j} T' ∧
          S'.StablyEquivalent T' := by
        obtain ⟨-, -, hi | ⟨τ, hm | hm⟩⟩ := hstep
        · exact hiso X Y hi
        · exact hmove τ X Y hm
        · obtain ⟨T', S', hT', hS', hTS⟩ := hmove τ Y X hm
          exact ⟨S', T', hS', hT', hTS.symm⟩
      obtain ⟨S', T', hS', hT', hST⟩ := hex
      exact ((hind X.1 X.2 S S' hS hS').trans hST).trans (hind Y.1 Y.2 T' T hT' hT)
  exact key X Y h S T hS hT

/-- **The Khovanov stable homotopy type, from its blocks.**  Suppose that, in the quantum
grading `j`, the reduced cohomology of every Khovanov spectrum of a diagram is the Khovanov
homology of the diagram, that two Khovanov spectra of one diagram are always stably homotopy
equivalent, and that for every relabelling and every oriented Reidemeister move some Khovanov
spectrum of the diagram before is stably homotopy equivalent to some Khovanov spectrum of the
diagram after.  Then every oriented diagram `(D, o)` has Khovanov spectra in the quantum grading
`j`, for both ladybug matchings, and every Khovanov spectrum `X` of `(D, o)` has the Khovanov
homology of `(D, o)` as its reduced cohomology and is stably homotopy equivalent to every
Khovanov spectrum of `(D, o)`, to every Khovanov spectrum of `(D, o)` made with the left pair,
and to every Khovanov spectrum of every oriented diagram of a link equivalent to a link of which
`(D, o)` is a diagram. -/
theorem isSpectrum_reducedCohomology_and_stablyEquivalent_of_blocks
    (hcoh : ∀ (D : PD) (o : D.Orientation) (X : Topology.FormalSuspension.{0}),
      IsSpectrum D o {j} X →
        ∀ i : ℤ, Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ D o i j))
    (D : PD) (o : D.Orientation) :
    (∃ X, IsSpectrum D o {j} X) ∧ (∃ X, IsSpectrumLeft D o {j} X) ∧
      ∀ X, IsSpectrum D o {j} X →
        (∀ i : ℤ, Nonempty (X.reducedCohomology ℤ ℤ i ≃ₗ[ℤ] homology ℤ D o i j)) ∧
        (∀ X', IsSpectrum D o {j} X' → X.StablyEquivalent X') ∧
        (∀ X', IsSpectrumLeft D o {j} X' → X.StablyEquivalent X') ∧
        ∀ {k : ℕ}
          (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
          K.Equivalent K' → D.IsDiagramOf o K →
            ∀ (D' : PD) (o' : D'.Orientation), D'.IsDiagramOf o' K' →
              (∃ X', IsSpectrum D' o' {j} X') ∧
                ∀ X', IsSpectrum D' o' {j} X' → X.StablyEquivalent X' := by
  refine ⟨exists_isSpectrum D o {j}, exists_isSpectrumLeft D o {j}, fun X hX =>
    ⟨hcoh D o X hX, fun X' hX' => hind D o X X' hX hX', fun X' hX' => ?_,
      fun {k} K K' hKK' hD D' o' hD' => ⟨exists_isSpectrum D' o' {j}, fun X' hX' => ?_⟩⟩⟩
  · exact stablyEquivalent_of_planarChain_of_steps hind hiso hcurl hbigon htriangle
      (X := ⟨D, o⟩) (Y := ⟨D.turnOver, o.turnOver⟩) (PD.planarChain_turnOver D o) hX
      ((isSpectrumLeft_iff_turnOver D o {j} X').1 hX')
  · obtain ⟨σ, hσ⟩ := hKK'
    exact stablyEquivalent_of_planarChain_of_steps hind hiso hcurl hbigon htriangle
      (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) (((hD.reindex σ).of_isotopic hσ).planarChain hD') hX
      hX'

end Blocks

end KhovanovB
