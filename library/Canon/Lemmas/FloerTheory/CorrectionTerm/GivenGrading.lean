/-
Lemmas only: the bottom of the tower in a given absolute grading, and the correction term.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.FloerTheory.CorrectionTerm.ReductionModTwo
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership

/-!
# The bottom of the tower in a given grading

Proofs read the bottom of the tower of `HF⁺` over the integers in one absolute grading at a time.
When any two gradings agree on the generators it is the bottom of the tower, and the correction term
of a rational homology sphere is the number that every grading, diagram, system of orientations and
generic path give.

## Main definitions

* `FloerTheory.CorrectionTerm.IsBottomIn deg or J t d`: the bottom in the grading `deg`.

## Main results

* `FloerTheory.CorrectionTerm.IsBottomIn.congr`: agreeing gradings have the same bottom.
* `FloerTheory.CorrectionTerm.IsBottomIn.isTowerBottom`: it is the bottom of the tower.
* `FloerTheory.CorrectionTerm.isCorrectionTerm_iff`: the correction term from these bottoms.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The rational `d` is the bottom of the tower of `HF⁺(Y, t)` over the integers in the absolute
grading `deg`, read from the diagram, the orientations and the path. -/
def IsBottomIn (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) {D : AnalyticDiagram o}
    (or : D.Orientations) (J : D.StructurePath) (t : Manifold.VectorFieldClass (𝓡 3) Y) (d : ℚ) :
    Prop :=
  IsTowerDatum D J t ∧ IsTowerBottomIn deg.1 or J t d

variable {deg deg' : {deg : DegreeFamily // IsAbsoluteGrading deg}} {D : AnalyticDiagram o}
  {or : D.Orientations} {J : D.StructurePath} {d : ℚ}

/-- Agreeing gradings have the same bottom of the tower. -/
theorem IsBottomIn.congr (h : ∀ x ∈ D.spinGenerators t, deg.1 D x = deg'.1 D x)
    (hd : IsBottomIn deg or J t d) : IsBottomIn deg' or J t d := by
  obtain ⟨hJ, M, a, hM, hd⟩ := hd
  exact ⟨hJ, M, a, ⟨hM.1, fun x hx => (h x hx).symm.trans (hM.2 x hx), hM.3⟩, hd⟩

/-- **The bottom in one grading is the bottom of the tower** when absolute gradings agree. -/
theorem IsBottomIn.isTowerBottom (hagree : ∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg →
      IsAbsoluteGrading deg' → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x)
    (hd : IsBottomIn deg or J t d) : IsTowerBottom or J t d :=
  ⟨hd.1, ⟨deg.1, deg.2⟩, fun deg' h' =>
    (hd.congr (deg' := ⟨deg', h'⟩) (hagree _ _ deg.2 h')).2⟩

/-- **The correction term from the bottoms in all gradings**, on a rational homology sphere whose
signed counts give complexes. -/
theorem isCorrectionTerm_iff (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (h0 : ∀ D : AnalyticDiagram o, 0 < D.genus →
      D.gradingIndeterminacy (D.spinGenerators t) = 0)
    (hs : ∀ D : AnalyticDiagram o, 0 < D.genus → D.HoldsForGenericPath fun J =>
      ∀ or : D.Orientations,
        (∀ v, levelDifferential (integralCoefficients or J (D.spinGenerators t))
            Flavour.infinity.levels
            (levelDifferential (integralCoefficients or J (D.spinGenerators t))
              Flavour.infinity.levels v) = 0) ∧
        castTwo (integralCoefficients or J (D.spinGenerators t)) =
          fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
            (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) :
    IsCorrectionTerm o t d ↔ (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
      ∀ deg : {deg : DegreeFamily // IsAbsoluteGrading deg}, HoldsOnEveryDiagram o t fun D =>
        ∀ or : D.Orientations, D.HoldsForGenericPath fun J => IsBottomIn deg or J t d := by
  have hs' : ∀ D : AnalyticDiagram o, 0 < D.genus → HasSignedComplexes D t := fun D hg or =>
    AnalyticDiagram.holdsForGenericPath_mono (hs D hg) fun J hJ =>
      ⟨(hJ or).1, fun x y n => congrFun (congrFun (congrFun (hJ or).2 x) y) n⟩
  refine ⟨fun ⟨_, hdeg, ⟨D₀, hD₀, _⟩, h⟩ => ⟨hdeg, fun deg => ⟨⟨D₀, hD₀⟩, fun D hD or =>
    AnalyticDiagram.holdsForGenericPath_mono (FlavourLevels.holdsForGenericPath_and D
      (FurtherNotions.GenericPaths.holdsForGenericPath_mem D)
      ((h deg.1 D deg.2 hD (hs' D hD.1)).2 or)) fun J ⟨hJ, M, a, hM, hd⟩ =>
        ⟨⟨hY, hD.1, hD.2, hJ⟩, ⟨M, hM.1, h0 D hD.1⟩, a, hM, hd⟩⟩⟩, fun ⟨⟨deg₀, hdeg₀⟩, h⟩ => ?_⟩
  obtain ⟨⟨D₀, hD₀⟩, -⟩ := h ⟨deg₀, hdeg₀⟩
  exact ⟨hY, ⟨deg₀, hdeg₀⟩, ⟨D₀, hD₀, hs' D₀ hD₀.1⟩, fun deg D hdeg hD _ => ⟨h0 D hD.1, fun or =>
    AnalyticDiagram.holdsForGenericPath_mono ((h ⟨deg, hdeg⟩).2 D hD or)
      fun J ⟨_, M, a, hM, hd⟩ => ⟨M.1, a, hM, hd⟩⟩⟩

end FloerTheory.CorrectionTerm

end
