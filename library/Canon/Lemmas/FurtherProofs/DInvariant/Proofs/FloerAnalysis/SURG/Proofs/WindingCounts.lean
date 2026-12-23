import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.SURG.WindingRelation
import Canon.Lemmas.FloerAnalysis.TRI.Assembly

/-!
# The selected counts of a winding triple

At paths with finitely many counted discs and a family over the triangle whose classes of index
zero are finite and whose broken configurations of index one are evenly many, for either
basepoint, the counts of the two winding triples have all properties that the hook of a middle
class needs.  Every holomorphic triangle of the triple has a non-negative domain.

## Main results

*
  `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.hasPositiveDomain_of_mem_triangleModuli`:
  the domain. -/

noncomputable section

open scoped Manifold ContDiff Real

open HeegaardFloer Set Function

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))
  {J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn} {T : ℝ} {K : (F.tripleW a b).FamilyOn}
  (hfam : IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
    (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T K)

include hfam in
/-- A holomorphic triangle of the winding triple has a non-negative domain. -/
theorem hasPositiveDomain_of_mem_triangleModuli (x : (F.tripleW a b).Generator 0 1)
    (y : (F.tripleW a b).Generator 1 2) (v : (F.tripleW a b).Generator 0 2)
    (ψ : (F.tripleW a b).TriClass x y v)
    (h : Nonempty ((F.tripleW a b).ModuliPoints K x y v ψ)) : F.HasPositiveDomain a b ψ := by
  obtain ⟨⟨u, hu⟩⟩ := h
  obtain ⟨f, hf, hnn, hm⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam hu
  refine ⟨f, hf, hnn, fun p h₁ h₂ h₃ => (hm p ?_ ?_ ?_ _).2 rfl⟩
  · exact fun h => (mem_iUnion.1 h).elim h₁
  · exact fun h => (mem_iUnion.1 h).elim h₂
  · exact fun h => (mem_iUnion.1 h).elim h₃

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame
