/-
The bundles of the normalisation sequence of a pulled back tangent bundle.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DomainBundles
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# The bundles of the normalisation sequence

Let a torus act on a smooth variety `X` with isolated fixed points, and let `f : C → X` be a fixed
stable map.  Then `C` is joined along a graph.  At the vertices there are stable curves or points,
which `f` maps to fixed points, and the edges are spheres, which cover invariant lines.  Write `T`
for the tangent bundle of `X`.  The normalisation of the nodes gives an exact sequence
`0 → H⁰(C, f^*T) → A ⊕ A' → B → H¹(C, f^*T) → D ⊕ D' → 0`
in which `A`, `A'` are the sections of `f^*T` on the vertices and the edges, `B` is the sum of the
fibres at the ends of the edges, and `D`, `D'` are the first cohomology groups of `f^*T` on the
vertices and the edges.  The maps with one graph are given by the curves at the vertices, and these
spaces are the fibres of torus bundles over the product of the moduli spaces of these curves.

## Main definitions

* `GromovWitten.CurveGraph.vertexSections`, `GromovWitten.CurveGraph.edgeSections`: `A` and `A'`.
* `GromovWitten.CurveGraph.endValues`: the bundle `B`.
* `GromovWitten.CurveGraph.vertexObstructions`, `GromovWitten.CurveGraph.edgeObstructions`: `D` and
  `D'`.
-/

open Finset

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps

variable {V E : Type} {n r : ℕ} [DecidableEq V] (Γ : CurveGraph V E n)

section vertices

variable (W : V → Fin r → ℂ)

/-- The **sections on the vertices**: the tangent spaces of the target at their images, on which the
torus has the weights `W`. -/
def vertexSections [Fintype V] : TorusBundle Γ.genus Γ.numPoints :=
  .pi fun v => .pi fun i => .line v (W v i)

/-- The **values at the ends of the edges**, in the tangent spaces of the target. -/
def endValues [Fintype E] : TorusBundle Γ.genus Γ.numPoints :=
  .pi fun s : E × Bool => .pi fun i => .line (Γ.ends s.1 s.2) (W (Γ.ends s.1 s.2) i)

/-- The **obstructions on the vertices**: the spaces `H¹(C_v, 𝒪) ⊗ T` for the curves `C_v` there. -/
def vertexObstructions [Fintype V] : TorusBundle Γ.genus Γ.numPoints :=
  .pi fun v : {v // ¬ Γ.IsPoint v} => .pi fun i => .single v.1 (hodgeBundle _ _).dual (W v.1 i)

end vertices

section edges

variable [Fintype E] (W : V → Fin r → ℂ) (c : E → ℂ) (l : E → Fin r → ℤ)

/-- The **sections on the edges**.  The pulled back tangent bundle is a sum of line bundles of the
degrees `l k` on the sphere `k`, and the torus has the weight `c k` on the tangent line of this
sphere at the end `false`. -/
def edgeSections : TorusBundle Γ.genus Γ.numPoints :=
  .pi fun k => .pi fun i => .pi fun j : Icc 0 (l k i) =>
    .line (Γ.ends k false) (W (Γ.ends k false) i - (j : ℤ) * c k)

/-- The **obstructions on the edges**: the first cohomology groups of the line bundles. -/
def edgeObstructions : TorusBundle Γ.genus Γ.numPoints :=
  .pi fun k => .pi fun i => .pi fun j : Ioo (l k i) 0 =>
    .line (Γ.ends k false) (W (Γ.ends k false) i - (j : ℤ) * c k)

end edges

end GromovWitten.CurveGraph
