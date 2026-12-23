import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism
import Canon.Published2.GraphEnds.MarkedEnd

/-!
# Ends of ribbon graphs at marked points

A marked point of a surface is a point with a tangent vector, a sign and a colour.  In the proofs
the framing of an edge that ends there is a positive multiple of the tangent vector times the sign,
and the direction of the edge is a separate condition; officially the framing is a positive multiple
of the vector itself, and the sign tells whether the edge leaves or arrives.

## Main result

* `Published2.Links.RibbonGraph.isMarkedEnd_iff`
-/

open Canon
open scoped Manifold ContDiff

namespace Published2.Links.RibbonGraph

/-- **Ends at marked points.**  An arc of a ribbon graph in the proofs, directed from `0` to `1`,
ends officially at the marked point with the tangent vector `±ξ`, the colour `c` and the sign `ε`
exactly when it ends in the sense of the proofs at the one with the tangent vector `ξ`, the sign `±`
and the colour `c`, and leaves the point if `ε` is `+` and arrives there otherwise. -/
theorem isMarkedEnd_iff {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W] {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) W) (face : X → W)
    (p : TangentBundle (𝓡 2) X) (s ε : Bool) (c : κ) (i : Fin G.numEdges) (b : Fin 2) :
    GraphEnds.IsMarkedEnd (J := 𝓡 2) (I := collarModel 2) face
        (⟨p.proj, (if s then (1 : ℝ) else -1) • p.2⟩, c, ε) (G.edge i, G.edgeColour i, true)
        (decide (b = 1)) ↔
      Canon.IsMarkedEnd G face p s c i b ∧ ε = decide (b = 0) := by
  have hb : RibbonGraphB.level (decide (b = 1)) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [RibbonGraphB.level]
  have hs : (ε = true ↔ decide (b = 1) ≠ true) ↔ ε = decide (b = 0) := by
    fin_cases b <;> cases ε <;> simp
  have ht (z : TangentBundle (collarModel 2) W) (x : W) (v : EuclideanSpace ℝ (Fin 2) × _) :
      z = ⟨x, v⟩ ↔ z.proj = x ∧ z.2 = v := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · obtain ⟨y, u⟩ := z
      rintro ⟨h1, h2⟩
      obtain rfl : y = x := h1
      exact congrArg _ h2
  unfold GraphEnds.IsMarkedEnd Canon.IsMarkedEnd
  rw [hb, hs]
  constructor
  · rintro ⟨h1, h2, ⟨a, ha, h3⟩, h4⟩
    obtain ⟨h5, h6⟩ := (ht _ _ _).1 h3
    exact ⟨⟨h1, h5, fun ⟨w, hw⟩ ↦ h4 w hw, a, ha, h6⟩, h2⟩
  · rintro ⟨⟨h1, h5, h4, a, ha, h6⟩, h2⟩
    exact ⟨h1, h2, ⟨a, ha, (ht _ _ _).2 ⟨h5, h6⟩⟩, fun w hw ↦ h4 ⟨w, hw⟩⟩

end Published2.Links.RibbonGraph
