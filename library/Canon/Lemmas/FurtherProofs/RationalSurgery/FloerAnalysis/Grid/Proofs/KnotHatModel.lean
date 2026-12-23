/-
For generic paths the hat complex of a doubly pointed diagram is the hat complex of the knot.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.GridConcordance.Symmetry.Reverse
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.SphereInduction
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.GradingUnique
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.KnotComplexOfCopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.KnotDiagramData
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.TauToGrid

/-!
# Hat complexes of doubly pointed diagrams are models of the grid hat complex

Given the comparison of the tilde complex of a grid diagram with the hat complexes of the doubly
pointed diagrams of its knot, and independence of the data, every doubly pointed diagram with
arbitrary data for nearly symmetric structures has, for a generic path, a copy of its hat complex
which is filtered chain homotopy equivalent to the hat complex of the grid diagrams of the knot.

## Main results

* `FloerAnalysis.Grid.holdsForGenericPath_exists_isHatKnotComplex`.
-/

open Set HeegaardFloer GridConcordance
open Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid

/-- A copy shifted in both gradings is a copy. -/
theorem isHatComplex_shiftComplex {D : PointedDiagram}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {z : Finset D.Surface} {C : GridConcordance.FilteredComplex} (h : IsHatComplex D J z C)
    (m a : ℤ) : IsHatComplex D J z (shiftComplex C m a) := by
  obtain ⟨e, hM, hA, hd⟩ := h
  refine ⟨e, fun x y k hk => ?_, fun x y φ c f hw hz => ?_, hd⟩
  · change C.maslov x + m - (C.maslov y + m) = k
    rw [add_sub_add_right_eq_sub]
    exact hM x y k hk
  · change C.level (e.symm x) + a - (C.level (e.symm y) + a) = _
    rw [add_sub_add_right_eq_sub]
    exact hA x y φ c f hw hz

/-- A hat complex of a knot has homology in degree zero. -/
theorem not_subsingleton_degreeHomology_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : GridConcordance.FilteredComplex} (h : IsHatKnotComplex K C) :
    ¬ Subsingleton (degreeHomology C 0) := by
  intro hs
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h
  exact hnc (mem_range_of_subsingleton_degreeHomology hs hc hdc)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}
  (hG : G.Presents K.reverse)
  (hcmp : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
    ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
        IsHatComplex D J (Set.finite_range z).toFinset C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
  (hindep : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), D.IsPointedDiffeomorphism D' e →
    D.IsAdmissible → ∀ (A : AnalyticData D) (A' : AnalyticData D') (z : Finset D.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∧ p ∉ range (D.upper i)) →
      AreHatEquivalentForGenericPaths A z A' (z.map e.toEquiv.toEmbedding))

include hG hcmp hindep in
/-- **The hat complex at generic paths is the hat complex of the knot.**  The diagram has one
pair of basepoints and the marked points of the data need not contain the basepoints. -/
theorem holdsForGenericPath_exists_isHatKnotComplex {C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface) (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : NearlySymmetricData D) (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J => ∃ C : GridConcordance.FilteredComplex,
      IsHatComplex D J (Set.finite_range z).toFinset C ∧ IsHatKnotComplex K C := by
  have hadm : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
      D.IsAdmissible ∧ D.VanishesOnPeriodic (Set.finite_range z).toFinset := fun D z hk hK =>
    ⟨isAdmissible_of_isKnotDiagramOf_sphere hk hK,
      vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK⟩
  have hz := (hadm D z hk hK).2
  have hj := BP.classesJoin_of_isKnotDiagramOf K hK
  obtain ⟨U, hU, hUd, hUP⟩ := exists_areEquivalent_grid hcmp hindep hadm D hk z hK A hA
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨J', C', μ, κ, hC', e, heq⟩ := hUP J hJ
  -- the shifted copy at the auxiliary path is a hat complex of the knot
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀.reverse e
  have hs : IsHatKnotComplex K (shiftComplex C' μ κ) := isHatKnotComplex_of_equivalent h₀ e₀
  have hsC := isHatComplex_shiftComplex hC' μ κ
  obtain ⟨C, hC⟩ := BP.exists_isHatComplex_of_areEquivalent heq hz hj hj hsC
    ⟨0, not_subsingleton_degreeHomology_zero hs⟩
  obtain ⟨c, a, hca⟩ := BP.exists_equivalent_shift_of_areEquivalent heq hz hj hj hC hsC
  exact ⟨shiftComplex C (-c) (-a), isHatComplex_shiftComplex hC _ _,
    isHatKnotComplex_of_equivalent hs (equivalent_shiftComplex_neg hca)⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
