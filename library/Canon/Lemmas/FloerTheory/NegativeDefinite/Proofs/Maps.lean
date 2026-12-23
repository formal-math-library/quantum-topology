/-
The maps of one knot from which the two inequalities over the field with two elements follow.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.NegativeDefiniteFilling.DegreeShift
import Canon.Lemmas.NegativeDefiniteFilling.HatBijective

/-!
# The maps of one knot

A two-handle cobordism raises correction terms over the field with two elements when every
`Spin^c` structure of it is realised by a chain map of `CF^∞` of two diagrams, of the degree
`(c₁² + b₂) / 4` and onto on homology, at paths with any generic properties; it attains them when
over each structure of the incoming end one is realised by a map bijective at multiplicity zero.
These two notions are what the counts of triangles have to deliver.

## Main definitions

* `FloerTheory.NegativeDefinite.HasOntoMaps M N t t' r`, `HasHatBijectiveMaps M N t t' r`: maps of
  degree `r` between the structures `t` and `t'`.

## Main results

* `FloerTheory.NegativeDefinite.raises_modTwo_of_hasOntoMaps`: the inequality.
* `FloerTheory.NegativeDefinite.attains_modTwo_of_hasHatBijectiveMaps`: the opposite one.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer AlgebraicTopology FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.NegativeDefinite

variable (M N : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
  (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) (r : ℚ)

/-- The coefficients of the differential of the generators of `t` in the diagram at a path. -/
abbrev spinCount {M : BordismB.ClosedOrientedManifold 3} (D : AnalyticDiagram M.orientation)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (J : D.StructurePath)
    (x y : D.spinGenerators t) : ℤ → ZMod 2 :=
  levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
    (x.1 : D.SymProduct) (y.1 : D.SymProduct)

/-- At the paths coefficients between the generators of `t` and `t'` give a chain map of `CF^∞`
whose non-zero entries raise the degree by `r + 2 n` and which is onto on homology. -/
def HasOntoMapAt {M N : BordismB.ClosedOrientedManifold 3} (deg : DegreeFamily)
    (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier)
    (r : ℚ) (J : D.StructurePath) (J' : D'.StructurePath) : Prop :=
  ∃ φ : D.spinGenerators t → D'.spinGenerators t' → ℤ → ZMod 2,
    (∀ x y n, n < 0 → φ x y n = 0) ∧
    (∀ x y n, φ x y n ≠ 0 → deg D' y.1 - deg D x.1 = r + 2 * n) ∧
    (∀ v, levelDifferential (spinCount D' t' J') Flavour.infinity.levels
        (levelMap φ Flavour.infinity.levels v) =
      levelMap φ Flavour.infinity.levels
        (levelDifferential (spinCount D t J) Flavour.infinity.levels v)) ∧
    ∀ v', levelDifferential (spinCount D' t' J') Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (spinCount D t J) Flavour.infinity.levels v = 0 ∧
        levelMap φ Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (spinCount D' t' J') Flavour.infinity.levels)

/-- For every absolute grading there are diagrams of `M` and `N` with generators of `t` and `t'`
such that at some paths with any generic properties coefficients between these generators give a
chain map of `CF^∞` whose non-zero entries raise the degree by `r + 2 n` and which is onto on
homology. -/
def HasOntoMaps : Prop :=
  ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
    ∃ (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation),
      0 < D.genus ∧ (D.spinGenerators t).Nonempty ∧
      0 < D'.genus ∧ (D'.spinGenerators t').Nonempty ∧
      ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
        D.HoldsForGenericPath P → D'.HoldsForGenericPath P' → ∃ J J', P J ∧ P' J' ∧
          HasOntoMapAt deg D D' t t' r J J'

/-- The same with a map bijective at multiplicity zero. -/
def HasHatBijectiveMaps : Prop :=
  ∀ deg : DegreeFamily, IsAbsoluteGrading deg →
    ∃ (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation),
      0 < D.genus ∧ (D.spinGenerators t).Nonempty ∧
      0 < D'.genus ∧ (D'.spinGenerators t').Nonempty ∧
      ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
        D.HoldsForGenericPath P → D'.HoldsForGenericPath P' → ∃ J J', P J ∧ P' J' ∧
          ∃ φ : D.spinGenerators t → D'.spinGenerators t' → ℤ → ZMod 2,
            (∀ x y n, n < 0 → φ x y n = 0) ∧
            (∀ x y n, φ x y n ≠ 0 → deg D' y.1 - deg D x.1 = r + 2 * n) ∧
            (∀ v, levelDifferential (spinCount D' t' J') Flavour.infinity.levels
                (levelMap φ Flavour.infinity.levels v) =
              levelMap φ Flavour.infinity.levels
                (levelDifferential (spinCount D t J) Flavour.infinity.levels v)) ∧
            Function.Bijective (levelMap φ Flavour.hat.levels)

variable {M N}

/-- **The inequality from onto maps.** -/
theorem raises_modTwo_of_hasOntoMaps {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (h : ∀ (s : SpinCStructure W.orientation) t t' q,
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
      IsChernSquare W.orientation s q → HasOntoMaps M N t t'
        ((q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) / 4)) :
    Raises modTwoCorrectionTerms W := by
  intro s t t' hin hout d d' q hd hd' hq
  obtain ⟨deg, hdeg⟩ := hd.2.1
  obtain ⟨D, D', hg, hne, hg', hne', hmaps⟩ := h s t t' q hin hout hq deg hdeg
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨J, J', ⟨A, a, hA, hb⟩, ⟨A', a', hA', hb'⟩, φ, hneg, hdeg', hcomm, honto⟩ := hmaps _ _
    (CorrectionTerm.holdsForGenericPath_bottom hM hdeg D hg hd)
    (CorrectionTerm.holdsForGenericPath_bottom hN hdeg D' hg' hd')
  have := GradedTower.bottom_add_le_of_degree
    (GradedTower.isGradedBy_levelCount J hA.1
      (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _))
    (GradedTower.isGradedBy_levelCount J' hA'.1
      (RationalGrading.gradingIndeterminacy_eq_zero hN D' hg' _)) hneg hcomm honto
    (fun x y n hn => by
      have := hdeg' x y n hn
      rw [hA.2 x.1 x.2, hA'.2 y.1 y.2] at this
      exact this) hb hb'
  linarith

/-- **The opposite inequality from maps bijective at multiplicity zero.** -/
theorem attains_modTwo_of_hasHatBijectiveMaps {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (h : ∀ t, ∃ (s : SpinCStructure W.orientation)
      (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) (q : ℚ),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' ∧
      IsChernSquare W.orientation s q ∧ HasHatBijectiveMaps M N t t'
        ((q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) / 4)) :
    Attains modTwoCorrectionTerms W := by
  intro t
  obtain ⟨s, t', q, hin, hout, hq, hm⟩ := h t
  refine ⟨s, t', q, hin, hout, hq, fun d d' hd hd' => ?_⟩
  obtain ⟨deg, hdeg⟩ := hd.2.1
  obtain ⟨D, D', hg, hne, hg', hne', hmaps⟩ := hm deg hdeg
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  obtain ⟨J, J', ⟨A, a, hA, hb⟩, ⟨A', a', hA', hb'⟩, φ, hneg, hdeg', hcomm, hhat⟩ := hmaps _ _
    (CorrectionTerm.holdsForGenericPath_bottom hM hdeg D hg hd)
    (CorrectionTerm.holdsForGenericPath_bottom hN hdeg D' hg' hd')
  have := GradedTower.bottom_le_of_degree
    (GradedTower.isGradedBy_levelCount J hA.1
      (RationalGrading.gradingIndeterminacy_eq_zero hM D hg _))
    (GradedTower.isGradedBy_levelCount J' hA'.1
      (RationalGrading.gradingIndeterminacy_eq_zero hN D' hg' _)) hneg hcomm hhat
    (fun x y n hn => by
      have := hdeg' x y n hn
      rw [hA.2 x.1 x.2, hA'.2 y.1 y.2] at this
      exact this) hb hb'
  linarith

end FloerTheory.NegativeDefinite

end
