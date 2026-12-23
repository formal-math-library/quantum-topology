/-
Open books with strips that cut a page into a disc, and the classes of their generators.
-/
import Canon.HeegaardFloer.ContactClass.Reversed
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex

/-!
# Open books with strips

An open book with strips about arcs that cut a page into a disc has diagrams at almost all heights.
The classes of their distinguished generators are compared when the book changes.

## Main definitions

* `FurtherProofs.ContactClass.IsStripBook o T ρ δ F`: an open book with tubes and strips.
* `FurtherProofs.ContactClass.IsBookGenerator T ρ δ F H c D x`: a diagram of the open book with
  its distinguished generator.
* `FurtherProofs.ContactClass.HasNullClass o T ρ δ F w`: the classes of the generators vanish.
-/

open Set FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The link `L` and the angle `ρ` form an open book of `(M, o)` with the angle of the disc
coordinate in the positive tubes `T`, and the strips `F` lie about arcs that cut the page of angle
`π` into a disc. -/
structure IsStripBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) : Prop where
  pos : 0 < n
  isOpenBook : Manifold3.IsSupportingOpenBook.IsOpenBook o L ρ
  preservesOrientation : T.PreservesOrientation o
  apply_tube : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)
  isStripSystem : IsStripSystem ρ T δ F
  exists_isPageCut : ∃ Q a, IsPageCut (⋃ i, range (L i)) ρ Q a fun i σ => F i ((σ + 1) / 2, 0)
  exists_isOfType : ∃ g, d + 1 = 2 * g + n ∧
    Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | ρ q = -1}) g n 0

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- The diagram `D` is one of the open book with the strips `F`, for the page turn `H` and at the
height `c`, and `x` is its distinguished generator. -/
def IsBookGenerator (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ) (F : Fin d → ℝ × ℝ → M)
    (H : ℝ → M ≃ₜ M) (c : ℝ) (D : AnalyticDiagram (-o)) (x : D.Generator) : Prop :=
  ∃ (e : Fin (D.genus + 1 - 1) ≃ Fin d) (p : Fin (D.genus + 1 - 1) → D.Surface),
    IsBookDiagram ρ T δ (H π) c (F ∘ e) D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) ∧
    SymmetricProductSpace.mk p = x.1 ∧
    ∀ i, D.inclusion (p i) = F (e i) (crossTime c, stripHeight c)

variable [CompactSpace M] [ConnectedSpace M]

/-- At almost every height, in every diagram of the open book at this height with basepoint `w`
every class on the distinguished generator is zero. -/
def HasNullClass (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) : Prop :=
  ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ (s : Manifold.VectorFieldClass (𝓡 3) M)
    (v : FloerVertex (reversedBased o w) Flavour.hat s) (H : ℝ → M ≃ₜ M) (x : v.diagram.Generator),
      IsPageTurn L ρ H → IsBookGenerator T ρ δ F H c v.diagram x →
        ∀ h, IsVertexClassOn v {x} h → h = 0

end FurtherProofs.ContactClass
