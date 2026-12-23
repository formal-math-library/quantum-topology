/-
A value of the τ-invariant is the grid τ-invariant.
-/
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered

/-!
# A value of τ is the grid τ-invariant

A value of `τ(K)` is read on some doubly pointed diagram with data whose marked points need not
contain the basepoints.  After the basepoint is moved to the marked point of its region the data
are analytic data, so independence of the data compares the diagram with data containing both
points, for which the comparison with a grid diagram applies.

The theorems that this rests on are hypotheses: the comparison with the grid diagram, the classes
joining the generators, admissibility, and independence of the data.

## Main results

* `FloerAnalysis.Grid.exists_areEquivalent_grid`: generic paths of data whose points meet the
  region of the basepoint give a hat complex equivalent to that of the grid diagram.
-/

open Set HeegaardFloer
open GridConcordance (tildeComplex wPower shiftComplex)
open Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis _root_.FloerAnalysis.Grid

/-- Moving the basepoints inside their regions keeps equivalences of hat complexes. -/
theorem areEquivalent_of_moveBasepoints (D : PointedDiagram) (w' : Fin D.k → D.Surface)
    (hw' : ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
    {J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {z z' : Finset D.Surface}
    (h : AreHatEquivalent (moveBasepoints D w' hw') J z (moveBasepoints D w' hw') J' z') :
    AreHatEquivalent D J z D J' z' := by
  have hp : ∀ {I I' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
      {u u' : Finset D.Surface},
      HasFilteredPartners (moveBasepoints D w' hw') I u (moveBasepoints D w' hw') I' u' →
        HasFilteredPartners D I u D I' u' := by
    intro I I' u u' hu hv
    obtain ⟨hv', ⟨B, hB⟩, hall⟩ := hu ((vanishesOnPeriodic_moveBasepoints D w' hw' u).2 hv)
    refine ⟨(vanishesOnPeriodic_moveBasepoints D w' hw' u').1 hv',
      ⟨B, (isLevel_moveBasepoints D w' hw' u B).1 hB⟩, fun B hB => ?_⟩
    obtain ⟨B', hB', e⟩ := hall B ((isLevel_moveBasepoints D w' hw' u B).2 hB)
    rw [hatDifferential_moveBasepoints D w' hw' I, hatDifferential_moveBasepoints D w' hw' I',
      hasDegreeDifference_moveBasepoints D w' hw'] at e
    exact ⟨B', (isLevel_moveBasepoints D w' hw' u' B').1 hB', e⟩
  refine ⟨?_, hp h.2.1, hp h.2.2⟩
  have e := h.1
  rw [hatDifferential_moveBasepoints D w' hw' J, hatDifferential_moveBasepoints D w' hw' J',
    hasDegreeDifference_moveBasepoints D w' hw'] at e
  exact e

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)}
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
  (hadm : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
    D.IsAdmissible ∧ D.VanishesOnPeriodic (Set.finite_range z).toFinset)

include hcmp hindep hadm in
/-- **The comparison at generic paths of given data.** -/
theorem exists_areEquivalent_grid (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface) (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : NearlySymmetricData D) (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J => ∃ (J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
        (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
      IsHatComplex D J' (Set.finite_range z).toFinset C ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) ∧
        AreHatEquivalent D J (Set.finite_range z).toFinset D J' (Set.finite_range z).toFinset := by
  obtain ⟨hD, hz⟩ := hadm D z hk hK
  set Z := (Set.finite_range z).toFinset
  obtain ⟨w', hw'A, hw'⟩ := exists_marked_mem_region D A
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨A₃, hA₃, hV₃, -, -⟩ := A.exists_refinement A₀.toNearlySymmetricData
  have hcl₃ : Disjoint (closure A₃.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [hV₃, closure_union]
    exact disjoint_union_left.2 ⟨hA, A₀.disjoint_closure⟩
  let D' := moveBasepoints D w' hw'
  let a : AnalyticData D' :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'A }
  let a₃ : AnalyticData D' :=
    { marked := A₃.marked
      nearDiagonal := A₃.nearDiagonal
      metric := A₃.metric
      isData := A₃.isData
      meetsEveryRegion := A₃.meetsEveryRegion
      disjoint_closure := hcl₃
      w_mem := fun i => hA₃.symm ▸ Or.inl (hw'A i) }
  let d₃ : AnalyticData D :=
    { A₃ with disjoint_closure := hcl₃, w_mem := fun i => hA₃.symm ▸ Or.inr (A₀.w_mem i) }
  have hid : Z.map (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞).toEquiv.toEmbedding = Z := by
    ext
    simp
  obtain ⟨P, P₃, hP, hP₃, he⟩ := hindep D' D' (Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞)
    (BP.isPointedDiffeomorphism_refl D') ((isAdmissible_moveBasepoints D w' hw').2 hD) a a₃ Z
    fun p hp i => ⟨fun h => hz.mem_offCurves hp (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
      fun h => hz.mem_offCurves hp (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
  -- one path of the refined data serves both properties
  have hboth : A₃.HoldsForGenericPath fun J => ∀ b : Bool, bif b then P₃ J else
      ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ), IsHatComplex D J Z C ∧
        (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
        (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ) :=
    A₃.holdsForGenericPath_forall fun b => by
      cases b
      · exact hcmp D z hk hK hD d₃
      · exact hP₃
  obtain ⟨J', -, -, hJ'⟩ := A₃.exists_generic_near_complexStructure hboth Filter.univ_mem
  obtain ⟨C, μ, κ, hC, -, e⟩ := hJ' false
  obtain ⟨U, hU, hUd, hUP⟩ := hP
  refine ⟨U, hU, hUd, fun J hJ => ⟨J', C, μ, κ, hC, e, areEquivalent_of_moveBasepoints D w' hw' ?_⟩⟩
  have h := he _ J' (hUP J hJ) (hJ' true)
  rw [hid] at h
  exact h

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
