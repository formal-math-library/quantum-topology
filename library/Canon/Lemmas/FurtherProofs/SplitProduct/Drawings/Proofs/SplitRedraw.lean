/-
Movie maps of redrawings respect the split product.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.CylinderProduct
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.Redraw

/-!
# Redrawings and the split product

When two links and a link drawn as their union side by side are drawn again so, the one movie map
of the product cobordism of the union is the split product of those of the two links; if the two
change sides it exchanges the factors with the sign of their homological degrees.

* `FurtherProofs.SplitProduct.movieMap_splitMul_redraw`: **redrawing both.**
* `FurtherProofs.SplitProduct.movieMap_splitMul_redraw_swap`: **redrawing with sides exchanged.**
-/

open Set GlFoam FoamCat Knot
open FloerLinks FloerLinks.TraceMatching
open scoped Manifold

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- A drawn link and one with it as a factor, drawn twice, give redrawn factors. -/
theorem isRedrawn_of_follows {X X' Z Z' : DrawnLink} {S : LinkCobordism X.link X'.link}
    (hS : (LinkCobordism.cylinder X.link).SameFrames S) {P : Factor X.diagram Z.diagram}
    {P' : Factor X'.diagram Z'.diagram} (hl : EqOn Z.chart X.chart (diagramSupport X.diagram))
    (hl' : EqOn Z'.chart X'.chart (diagramSupport X'.diagram)) {ρ Ω : PlaneIsotopy}
    {σ : Fin X.diagram.numCrossings ≃ Fin X'.diagram.numCrossings}
    {F : GradedChainMap N X.diagram X'.diagram 0}
    {τ : Fin Z.diagram.numCrossings ≃ Fin Z'.diagram.numCrossings}
    {G : GradedChainMap N Z.diagram Z'.diagram 0} (hF : IsTraceMap ρ σ F)
    (hG : IsTraceMap Ω τ G) (hρ : Follows X.diagram X.chart X'.chart ρ)
    (hΩ : Follows Z.diagram Z.chart Z'.chart Ω) : IsRedrawn P P' ρ Ω σ F τ G :=
  ⟨hF, hG, X.apart, X'.apart, X.chart, Z.chart, X'.chart, Z'.chart, X.numComponents, X.link,
    X.draws, SameLink.draws_of_sameFrames hS, hl, hl', hρ, hΩ⟩

variable {k : Type} [CommRing k] {X X' Y Y' Z Z' : DrawnLink} {S : LinkCobordism X.link X'.link}
  {S' : LinkCobordism Y.link Y'.link} {T : LinkCobordism Z.link Z'.link}
  {f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram}
  {g : KhR N k Y.diagram →ₗ[k] KhR N k Y'.diagram}
  {h : KhR N k Z.diagram →ₗ[k] KhR N k Z'.diagram}

/-- **Two pairs of drawings of the same two links.** -/
theorem movieMap_splitMul_redraw (hone : Ball.HasOneMovieMap N k)
    (hZ : IsBeside X Y Z) (hZ' : IsBeside X' Y' Z')
    (hS : (LinkCobordism.cylinder X.link).SameFrames S)
    (hS' : (LinkCobordism.cylinder Y.link).SameFrames S')
    (hT : (LinkCobordism.cylinder Z.link).SameFrames T)
    (hf : IsMovieMap N k X X' S f) (hg : IsMovieMap N k Y Y' S' g) (hh : IsMovieMap N k Z Z' T h)
    (x : KhR N k X.diagram) (y : KhR N k Y.diagram) :
    h (splitMul N k hZ.sideBySide x y) = splitMul N k hZ'.sideBySide (f x) (g y) := by
  obtain ⟨ρ, σ, F, hF, hρ, rfl⟩ := exists_redraw hone hS hf
  obtain ⟨ρ', σ', F', hF', hρ', rfl⟩ := exists_redraw hone hS' hg
  obtain ⟨Ω, τ, G, hG, hΩ, rfl⟩ := exists_redraw hone hT hh
  obtain ⟨B⟩ := exists_beside hZ.sideBySide X.uncoloured Y.uncoloured Z.uncoloured
  obtain ⟨B'⟩ := exists_beside hZ'.sideBySide X'.uncoloured Y'.uncoloured Z'.uncoloured
  exact homologyMap_splitMul_redrawn k _ _ B B'
    (isRedrawn_of_follows hS hZ.chart_left hZ'.chart_left hF hG hρ hΩ)
    (isRedrawn_of_follows hS' hZ.chart_right hZ'.chart_right hF' hG hρ' hΩ) x y

/-- **The same, the factors exchanged.** -/
theorem movieMap_splitMul_redraw_swap (hone : Ball.HasOneMovieMap N k)
    (hZ : IsBeside X Y Z) (hZ' : IsBeside Y' X' Z')
    (hS : (LinkCobordism.cylinder X.link).SameFrames S)
    (hS' : (LinkCobordism.cylinder Y.link).SameFrames S')
    (hT : (LinkCobordism.cylinder Z.link).SameFrames T)
    (hf : IsMovieMap N k X X' S f) (hg : IsMovieMap N k Y Y' S' g) (hh : IsMovieMap N k Z Z' T h)
    {p q : ℤ × ℤ} {x : KhR N k X.diagram} {y : KhR N k Y.diagram}
    (hx : x ∈ KhR.part N k X.diagram p) (hy : y ∈ KhR.part N k Y.diagram q) :
    h (splitMul N k hZ.sideBySide x y) =
      (((p.1 * q.1).negOnePow : ℤˣ) : ℤ) • splitMul N k hZ'.sideBySide (g y) (f x) := by
  obtain ⟨ρ, σ, F, hF, hρ, rfl⟩ := exists_redraw hone hS hf
  obtain ⟨ρ', σ', F', hF', hρ', rfl⟩ := exists_redraw hone hS' hg
  obtain ⟨Ω, τ, G, hG, hΩ, rfl⟩ := exists_redraw hone hT hh
  obtain ⟨B⟩ := exists_beside hZ.sideBySide X.uncoloured Y.uncoloured Z.uncoloured
  obtain ⟨B'⟩ := exists_beside hZ'.sideBySide Y'.uncoloured X'.uncoloured Z'.uncoloured
  exact homologyMap_splitMul_redrawn_swap k _ _ B B'
    (isRedrawn_of_follows hS hZ.chart_left hZ'.chart_right hF hG hρ hΩ)
    (isRedrawn_of_follows hS' hZ.chart_right hZ'.chart_left hF' hG hρ' hΩ) hx hy

end FurtherProofs.SplitProduct
