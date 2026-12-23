/-
Polar maps made of a function on a stable curve and polynomials on spheres.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarVector
import Canon.Lemmas.GromovWitten.VirtualClass.PolarMap

/-!
# Polar maps and polar parts

A function on a stable curve with given polar parts at the marks is a map to the sphere.  At the
marks where the number of the polar part is zero it has no pole.  There a sphere is joined to the
curve, with the polynomial of the polar part as map, and its pole takes the place of the mark.

## Main definitions

* `GromovWitten.PolarMap.IsRootVector`: a tangent vector at a pole that fixes a root of the map.
* `GromovWitten.IsPolarJoin`: a polar map is a function joined with spheres.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- The tangent vector `t` at the pole `i` of the polar map `P` **fixes a root**: in a coordinate
`z` that is zero at the pole, `P` is near it `(t / z) ^ μ i` up to a factor that tends to `1`. -/
def PolarMap.IsRootVector (P : PolarMap μ) (i : Fin n) (t : ℂ) : Prop :=
  Tendsto (fun y => (chartAt ℂ (P.curve.mark i) y - chartAt ℂ (P.curve.mark i) (P.curve.mark i)) ^
    μ i / chartInfty (P.toFun y)) (𝓝[≠] P.curve.mark i) (𝓝 (t ^ μ i))

/-- The polar map `P` with the root vectors `t` is the function `f` on the stable curve `C`,
**joined** with a sphere at every mark `k` for which `(x k).1` is zero.  The maps `i` and `j k` are
holomorphic and open, and their images are disjoint and cover the domain of `P`, which is `f` on the
curve.  On the sphere at `k` it is the polynomial of the polar part plus the value of `f` at the
mark `k`.  That mark and the point `0` of the sphere are the branches of a node, and the point `∞`
is the pole of `P`. -/
structure IsPolarJoin (C : StableNodalCurve g n) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ))
    (f : C.carrier → ℂ) (P : PolarMap μ) (t : Fin n → ℂ) (i : C.carrier → P.curve.carrier)
    (j : Fin n → OnePoint ℂ → P.curve.carrier) : Prop where
  curve : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i
  sphere : ∀ k, (x k).1 = 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k) ∧ IsOpenEmbedding (j k)
  bijective : Bijective (Sum.elim i fun p : {k // (x k).1 = 0} × OnePoint ℂ => j p.1 p.2)
  apply_curve : ∀ y, (∀ k, (x k).1 ≠ 0 → C.mark k ≠ y) → P.toFun (i y) = f y
  apply_sphere : ∀ k, (x k).1 = 0 → ∀ w : ℂ,
    P.toFun (j k w) = ((polarPolynomial (μ k) (x k).2).eval w + f (C.mark k) : ℂ)
  mem_nodePairs : ∀ z, z ∈ P.curve.nodePairs ↔ z ∈ Sym2.map i '' C.nodePairs ∨
    ∃ k, (x k).1 = 0 ∧ z = s(i (C.mark k), j k ((0 : ℂ) : OnePoint ℂ))
  mark_curve : ∀ k, (x k).1 ≠ 0 → P.curve.mark k = i (C.mark k)
  mark_sphere : ∀ k, (x k).1 = 0 → P.curve.mark k = j k ∞
  vector_curve : ∀ k, (x k).1 ≠ 0 → t k = curveDeriv i (C.mark k) (x k).1
  vector_sphere : ∀ k, (x k).1 = 0 →
    t k = curveDeriv (fun w : ℂ => j k (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1

end GromovWitten
