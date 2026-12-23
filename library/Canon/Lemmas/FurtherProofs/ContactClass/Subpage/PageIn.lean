/-
Pages of an embedded diagram, seen in the manifold.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Page

/-!
# Pages of an embedded diagram

The surfaces of two diagrams of one manifold may have a piece in common on which both diagrams
consist of the arcs of a basis and their pushes.  Such a piece is described here by its points and
strips in the manifold, without the numbers of the circles, so that it can be kept while the rest
of the surface and of the diagram changes.

The generators through the middles of all strips are closed under holomorphic curves that avoid
the basepoint.

## Main definitions

* `FurtherProofs.ContactClass.HasPage D Q G`: the piece `Q` with the strips `G` is a page of `D`.
* `FurtherProofs.ContactClass.middles D G`: the generators through the middles of the strips.

## Main results

* `FurtherProofs.ContactClass.HasPage.mem_middles`: domains do not leave the middles.
-/

open Set Function FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*}

/-- The piece `Q` of a surface in the manifold, with the strips `G k` in it, is a *page* of the
diagram `D`: it lies on the surface of `D`, and there the circles of `D`, in some numbering, have it
as a page with these strips; they come to its edge from inside only. -/
structure HasPage (D : AnalyticDiagram o) (Q : Set M) (G : κ → ℂ → M) : Prop where
  subset_range : Q ⊆ range D.inclusion
  exists_isPage : ∃ (a b : Fin (D.genus + 1 - 1) → Set D.Surface)
    (j : κ → Fin (D.genus + 1 - 1)) (F : Fin (D.genus + 1 - 1) → ℂ → D.Surface),
    range a = range (range ∘ D.lower) ∧ range b = range (range ∘ D.upper) ∧ Injective j ∧
      (∀ k, ∀ w ∈ closedStrip, D.inclusion (F (j k) w) = G k w) ∧
      IsPage a b D.basepoint (range j) (D.inclusion ⁻¹' Q) F
  lower_inter : ∀ i, range (D.lower i) ∩ closure (D.inclusion ⁻¹' Q) ⊆
    closure (range (D.lower i) ∩ D.inclusion ⁻¹' Q)
  upper_inter : ∀ i, range (D.upper i) ∩ closure (D.inclusion ⁻¹' Q) ⊆
    closure (range (D.upper i) ∩ D.inclusion ⁻¹' Q)

/-- The generators of the diagram `D` that have a point at the middle of each of the strips. -/
def middles (D : AnalyticDiagram o) (G : κ → ℂ → M) : Set D.Generator :=
  {x | ∀ k, ∃ p ∈ SymmetricProductSpace.points x.1, D.inclusion p = G k (1 / 2)}

variable {D : AnalyticDiagram o} {Q : Set M} {G : κ → ℂ → M}

/-- **Domains do not leave the middles.**  A function on the regions without negative values, with
value zero at the basepoint and with corners from `x` to `y` leads from a generator through the
middles of the strips of a page to another one. -/
theorem HasPage.mem_middles (h : HasPage D Q G) {x y : D.Generator} {f : D.Surface → ℤ}
    (hf : ∀ p ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ q ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ p, f q = f p)
    (hcor : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f x.1 y.1)
    (h0 : ∀ p ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k), 0 ≤ f p)
    (hz : f D.basepoint = 0) (hx : x ∈ middles D G) : y ∈ middles D G := by
  classical
  obtain ⟨a, b, j, F, ha, hb, -, hF, hP⟩ := h.exists_isPage
  have hA : ⋃ k, a k = ⋃ k, range (D.lower k) := by
    rw [← sUnion_range, ha, sUnion_range]
    rfl
  have hB : ⋃ k, b k = ⋃ k, range (D.upper k) := by
    rw [← sUnion_range, hb, sUnion_range]
    rfl
  rw [← hA, ← hB] at hf hcor h0
  intro k
  obtain ⟨p, hp, hpk⟩ := hx k
  have hhalf : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  obtain rfl : p = F (j k) (1 / 2) :=
    D.isDiagram.complexStructure.isEmbedding.injective (hpk.trans (hF k _ hhalf).symm)
  exact ⟨_, Multiset.count_pos.1 ((Multiset.count_pos.2 hp).trans_le
    (hP.count_le hf hcor h0 hz (mem_range_self k))), hF k _ hhalf⟩

end FurtherProofs.ContactClass
