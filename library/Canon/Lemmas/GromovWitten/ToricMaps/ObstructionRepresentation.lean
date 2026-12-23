/-
The first cohomology of the tangent bundle along the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FormParts
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedField

/-!
# The obstructions of the fixed maps with one graph

The graph of a fixed map to a toric threefold `X` gives a map `f` on every curve `C` that is put
together along the graph.  Here the spaces `H¹(C, f^*TX)` are made a natural representation of the
torus.  They are the dual spaces of the regular differentials with values in `f^*T^*X`.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.pullForms`: the pull-back of the differentials.
* `GromovWitten.ToricTriangulation.MapGraph.TendsToForm`: converging differentials.
* `GromovWitten.ToricTriangulation.MapGraph.obstructions`: the representation.
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph (JoinedCurve)

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} (L : X.MapGraph V E n)

/-- The **pull-back of differentials** by an isomorphism of joined curves. -/
def pullForms {A A' : JoinedCurve L.toCurveGraph} (I : A.Iso A') :
    tangentForms A'.domain.node (L.toMap A') →ₗ[ℂ] tangentForms A.domain.node (L.toMap A) :=
  pullTangentForms I.image_nodePairs (L.mdifferentiable_toMap A').continuous (toMap_domain I)
    (L.toMap_node A')

variable [Finite E]

/-- Differentials on joined curves `D k`, whose parts tend to those of a joined curve `A` by maps
`h v k`, **tend to** a differential on `A`: they do so on the curves at the vertices, and at every
point of the spheres. -/
structure TendsToForm {A : JoinedCurve L.toCurveGraph} {D : ℕ → JoinedCurve L.toCurveGraph}
    (h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (θ : ∀ k, tangentForms (D k).domain.node (L.toMap (D k)))
    (θ₀ : tangentForms A.domain.node (L.toMap A)) : Prop where
  vertexForm : ∀ v (hv : ¬ L.IsPoint v) l,
    RiemannSurface.TendsToForm atTop (h v) (range (specialPoint (A.part v)))
      (fun k => (L.vertexForm (D k) hv l (θ k) : atlas ℂ _ → ℂ → ℂ)) (L.vertexForm A hv l θ₀)
  coverForm : ∀ i, Tendsto (fun k => L.coverForm (D k) i (θ k)) atTop (𝓝 (L.coverForm A i θ₀))

variable (hL : L.IsConnected) (u : Fin 3 → ℂ)

/-- The spaces **`H¹(C, f^*TX)`** of the joined curves `C` with their maps `f` to `X`.  Elements
converge when their values at converging differentials do so. -/
def obstructions : L.joinedCurves.Representation where
  space A := Module.Dual ℂ (tangentForms A.domain.node (L.toMap A))
  action A := tangentObstructionAction (L.mdifferentiable_toMap A) (L.toMap_node A)
    (isTorusField_toMap A hL u)
  map I := (L.pullForms I).dualMap
  map_action I x := LinearMap.ext fun θ => congrArg (-x ·)
    (tangentFormAction_pullTangentForms I.image_nodePairs _ _ _ _ _ _ _ _
      (I.tensorMap_torusField hL _) θ)
  TendsTo {A D} h x x₀ := ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ θ θ₀,
    L.TendsToForm (A := A) (D := D ∘ ψ) (fun v k => h v (ψ k)) θ θ₀ →
      Tendsto (fun k => x (ψ k) (θ k)) atTop (𝓝 (x₀ θ₀))

end GromovWitten.ToricTriangulation.MapGraph
