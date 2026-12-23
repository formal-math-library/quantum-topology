/-
Lemmas only: equivalent hat complexes for data that do not mark the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.Grid.TauToGrid

/-!
# Data that do not mark the basepoints

Two filtered diagrams have equivalent hat complexes for all data that mark the basepoints.  Data of
the second that have a marked point in every region will do, even if they do not mark its
basepoints: these can be moved to marked points of their regions, and finer data mark both.

## Main results

* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_exists_areHatEquivalent`.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- **Data that do not mark the basepoints.**  Let two diagrams have equivalent hat complexes for
all analytic data, and let some property hold for a generic path on the first.  For a generic path
of any data with a marked point in every region of the second, the hat complex is equivalent to that
of some path of the first with the property. -/
theorem holdsForGenericPath_exists_areHatEquivalent (I : MoveInputs) {P Q : MarkedDiagram}
    (h : AreEquivalentForAllData P Q) (hQ : IsFiltered Q) (A₀ : AnalyticData P.1)
    {Good : (ℝ → ∀ x : SymmetricProductSpace P.1.Surface P.1.d,
      TangentSpace 𝓘(ℝ, Fin P.1.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.1.d → ℂ) x) → Prop}
    (hGood : A₀.HoldsForGenericPath Good) (A : NearlySymmetricData Q.1)
    (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ Q.1.lower) ∪ torus (range ∘ Q.1.upper))) :
    A.HoldsForGenericPath fun J => ∃ J₀, Good J₀ ∧ AreHatEquivalent P.1 J₀ P.2 Q.1 J Q.2 := by
  obtain ⟨D, z⟩ := Q
  obtain ⟨w', hw'A, hw'⟩ := Grid.exists_marked_mem_region D A
  obtain ⟨A₁⟩ := I.nonempty_data D
  obtain ⟨A₃, hA₃, hV₃, -, -⟩ := A.exists_refinement A₁.toNearlySymmetricData
  have hcl₃ : Disjoint (closure A₃.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [hV₃, closure_union]
    exact disjoint_union_left.2 ⟨hA, A₁.disjoint_closure⟩
  let D' := Grid.moveBasepoints D w' hw'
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
    { A₃ with disjoint_closure := hcl₃, w_mem := fun i => hA₃.symm ▸ Or.inr (A₁.w_mem i) }
  have hF' : IsFiltered ⟨D', z⟩ :=
    ⟨(Grid.isAdmissible_moveBasepoints D w' hw').2 hQ.1,
      (Grid.vanishesOnPeriodic_moveBasepoints D w' hw' z).2 hQ.2⟩
  -- one path of the refined data serves both comparisons
  obtain ⟨G₃, G, hG₃, hG, he⟩ := areEquivalentForAllData_refl I hF' a₃ a
  obtain ⟨H₀, H₃, hH₀, hH₃, he'⟩ := h A₀ d₃
  obtain ⟨J₀, hJ₀, hJ₀'⟩ := I.meet P.1 A₀ Good H₀ hGood hH₀
  obtain ⟨J₃, hJ₃, hJ₃'⟩ := I.meet D d₃ G₃ H₃ hG₃ hH₃
  obtain ⟨U, hU, hUd, hUG⟩ := hG
  exact ⟨U, hU, hUd, fun J hJ => ⟨J₀, hJ₀, (he' J₀ J₃ hJ₀' hJ₃').trans
    (Grid.areEquivalent_of_moveBasepoints D w' hw' (he J₃ J.1 hJ₃ (hUG J hJ)))⟩⟩

end FurtherNotions.LinkKnotFloer

end
