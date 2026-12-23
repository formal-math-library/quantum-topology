/-
Covers of the plane with given simple critical values.
-/
import Canon.Lemmas.GromovWitten.LocalDegree.SimpleCover

/-!
# Covers with simple critical values

A compact connected Riemann surface with a function that has poles of the orders `w i` at given
points and one simple critical point over each of the values `b j` is a branched cover of the
sphere.  With a coordinate to the first order at each pole, in which the function begins with
`z ^ (-w)`, such covers correspond to the factorisations of a permutation with cycles of the
lengths `w i` into transpositions.

## Main definitions

* `GromovWitten.FramedCover`, `GromovWitten.FramedCover.IsIso`: the covers with coordinates and
  their isomorphisms.
* `GromovWitten.factorisations`: the factorisations.
-/

open Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {r n : ℕ}

/-- A compact connected Riemann surface with a simple cover of the plane and, at each pole, a
coordinate to the first order in which the function begins with `z ^ (-w)`. -/
structure FramedCover (b : Fin r → ℂ) (w : Fin n → ℕ) where
  /-- The surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [riemannSurface : RiemannSurface carrier]
  [compactSpace : CompactSpace carrier]
  [connectedSpace : ConnectedSpace carrier]
  /-- The poles. -/
  pole : Fin n → carrier
  injective_pole : Injective pole
  /-- The function. -/
  toFun : carrier → ℂ
  /-- The critical points. -/
  crit : Fin r → carrier
  isSimpleCover : IsSimpleCover pole w toFun crit
  apply_crit : ∀ j, toFun (crit j) = b j
  /-- The coordinate at each pole. -/
  coord : Fin n → carrier → ℂ
  order_coord : ∀ i, RiemannSurface.order (coord i) (pole i) = 1
  tendsto_coord : ∀ i, Tendsto (fun y => toFun y * coord i y ^ w i) (𝓝[≠] pole i) (𝓝 1)

namespace FramedCover

variable {b : Fin r → ℂ} {w : Fin n → ℕ}

instance (C : FramedCover b w) : TopologicalSpace C.carrier := C.topologicalSpace

instance (C : FramedCover b w) : ChartedSpace ℂ C.carrier := C.chartedSpace

instance (C : FramedCover b w) : RiemannSurface C.carrier := C.riemannSurface

instance (C : FramedCover b w) : CompactSpace C.carrier := C.compactSpace

instance (C : FramedCover b w) : ConnectedSpace C.carrier := C.connectedSpace

/-- A biholomorphism that respects the poles, the functions and the coordinates to the first
order. -/
structure IsIso (C D : FramedCover b w) (e : RiemannSurface.Biholomorph C.carrier D.carrier) :
    Prop where
  pole : ∀ i, e.toEquiv (C.pole i) = D.pole i
  apply : ∀ x ∉ range C.pole, D.toFun (e.toEquiv x) = C.toFun x
  coord : ∀ i, Tendsto (fun x => D.coord i (e.toEquiv x) / C.coord i x) (𝓝[≠] C.pole i) (𝓝 1)

end FramedCover

/-- The permutation that rotates each of the cycles of the lengths `w i`. -/
def rotation (w : Fin n → ℕ) : Equiv.Perm (Σ i, Fin (w i)) :=
  Equiv.sigmaCongrRight fun i => finRotate (w i)

/-- The factorisations of the rotation into `r` transpositions that generate a transitive group. -/
def factorisations (w : Fin n → ℕ) (r : ℕ) : Set (Fin r → Equiv.Perm (Σ i, Fin (w i))) :=
  {τ | (∀ j, (τ j).IsSwap) ∧ (List.ofFn τ).prod = rotation w ∧
    MulAction.IsPretransitive (Subgroup.closure (range τ)) (Σ i, Fin (w i))}

end GromovWitten
