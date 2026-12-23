/-
Maps of nodal curves to the sphere with given poles, and curves glued from two of them.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap

/-!
# Polar maps

A map of a nodal curve to the sphere that is unramified over the circle `|z| = 1` is cut along the
circles over it.  The part over `|z| ≤ 1` is completed by discs on which the map is `u ↦ u ^ (-m)`,
so that its poles are the centres of the discs.  So is the part over `1 ≤ |z|`, with `1 / z` for
`z`.  Conversely two maps with poles are glued along the circles over `|z| = 1`.

## Main definitions

* `GromovWitten.sphereDisc`: the points `z` of the sphere with `|z| < R`.
* `GromovWitten.PolarMap`: maps of nodal curves to the sphere with poles of the orders `μ i`.
* `GromovWitten.PolarMap.IsRoots`: discs `D i` round the poles on which the map is `u ^ (-μ i)`, and
  which are all of the curve that lies over `R⁻¹ < |z|`.
* `GromovWitten.PolarMap.IsIso`: isomorphisms of polar maps.
* `GromovWitten.PolarMap.IsStable`: the connected stable polar maps.
* `GromovWitten.IsGlued`: a nodal curve with a map is glued from two polar maps.
-/

open Function Set OnePoint Metric Manifold StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The points `z` of the sphere with `|z| < R`. -/
def sphereDisc (R : ℝ) : Set (OnePoint ℂ) :=
  (↑) '' ball (0 : ℂ) R

/-- The numbers whose `m`-th power has an absolute value less than `R`. -/
def rootDisc (m : ℕ) (R : ℝ) : Set ℂ :=
  {u | ‖u‖ ^ m < R}

variable {n : ℕ}

/-- A **polar map** with poles of the orders `μ i`: a compact Riemann surface with nodes, given by
its normalisation, and a holomorphic map to the sphere which has the same value on the two branches
of a node, and whose poles are the marked points.  The curve need not be connected or stable. -/
structure PolarMap (μ : Fin n → ℕ) where
  /-- The domain. -/
  curve : NodalCurve n
  /-- The map on the normalisation. -/
  toFun : curve.carrier → OnePoint ℂ
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  toFun_node : ∀ k, toFun (curve.node k).1 = toFun (curve.node k).2
  toFun_eq_infty_iff : ∀ x, toFun x = (∞ : OnePoint ℂ) ↔ x ∈ range curve.mark
  order_mark : ∀ i, RiemannSurface.order (fun x => chartInfty (toFun x)) (curve.mark i) = μ i

variable {μ : Fin n → ℕ}

/-- The maps `D i` are **roots** of the polar map `P` over `R⁻¹ < |z|`: what lies over this region
is the union of disjoint discs round the poles, without branches of nodes, and `D i` is a
holomorphic parameter `u` of one of them in which `P` is `u ^ (-μ i)`. -/
structure PolarMap.IsRoots (P : PolarMap μ) (R : ℝ) (D : Fin n → ℂ → P.curve.carrier) : Prop where
  isLocalDiffeomorphAt : ∀ i, ∀ u ∈ rootDisc (μ i) R, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (D i) u
  injOn : ∀ i, InjOn (D i) (rootDisc (μ i) R)
  disjoint : Pairwise (Disjoint on fun i => D i '' rootDisc (μ i) R)
  apply_zero : ∀ i, D i 0 = P.curve.mark i
  toFun_apply : ∀ i, ∀ u ∈ rootDisc (μ i) R,
    P.toFun (D i u) = sphereInv ((u ^ μ i : ℂ) : OnePoint ℂ)
  exists_apply_eq : ∀ x, sphereInv (P.toFun x) ∈ sphereDisc R → ∃ i, x ∈ D i '' rootDisc (μ i) R
  toFun_branch : ∀ p, sphereInv (P.toFun (P.curve.branch p)) ∉ sphereDisc R

/-- A biholomorphism of the normalisations is an **isomorphism of polar maps**: it respects the
nodes, the poles and the maps. -/
def PolarMap.IsIso (P Q : PolarMap μ)
    (e : RiemannSurface.Biholomorph P.curve.carrier Q.curve.carrier) : Prop :=
  Sym2.map e.toEquiv '' P.curve.nodePairs = Q.curve.nodePairs ∧
    (∀ i, e.toEquiv (P.curve.mark i) = Q.curve.mark i) ∧ ∀ x, Q.toFun (e.toEquiv x) = P.toFun x

/-- The polar map `P` is **stable of genus `g`**: its curve is connected and of genus `g`, and a
component on which it is constant has, with its genus `g'` and the number `n'` of its branches of
nodes, a positive number `2 g' - 2 + n'`. -/
structure PolarMap.IsStable (P : PolarMap μ) (g : ℕ) : Prop where
  connected : ConnectedSpace P.curve.Glued
  genus_eq : (∑ᶠ K : ConnectedComponents P.curve.carrier,
    Surface.genus {x // ConnectedComponents.mk x = K}) + P.curve.nodes + 1 =
      g + Nat.card (ConnectedComponents P.curve.carrier)
  stable : ∀ x, (∀ y ∈ connectedComponent x, P.toFun y = P.toFun x) → 2 <
    2 * Surface.genus (connectedComponent x) + (P.curve.specialSet ∩ connectedComponent x).ncard

/-- The nodal curve `C` with the map `f` to the sphere is **glued** from the polar maps `P` and `Q`
by the maps `j` and `k`.  They embed the parts of the two curves over `|z| < R` onto the parts of
`C` with `|f| < R` and `|1 / f| < R`, and there `f` is `P` and `1 / Q`.  So the two curves are
identified over `R⁻¹ < |f| < R`, and this is done by the roots `D` and `E`: the point with the
parameter `u` is the one with the parameter `u⁻¹`. -/
structure IsGlued {C : NodalCurve 0} (f : C.carrier → OnePoint ℂ) (P Q : PolarMap μ) (R : ℝ)
    (D : Fin n → ℂ → P.curve.carrier) (E : Fin n → ℂ → Q.curve.carrier)
    (j : P.curve.carrier → C.carrier) (k : Q.curve.carrier → C.carrier) : Prop where
  isLocalDiffeomorphAt_left : ∀ x, P.toFun x ∈ sphereDisc R → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j x
  isLocalDiffeomorphAt_right : ∀ x, Q.toFun x ∈ sphereDisc R → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω k x
  bijOn_left : BijOn j {x | P.toFun x ∈ sphereDisc R} {y | f y ∈ sphereDisc R}
  bijOn_right : BijOn k {x | Q.toFun x ∈ sphereDisc R} {y | sphereInv (f y) ∈ sphereDisc R}
  apply_left : ∀ x, P.toFun x ∈ sphereDisc R → f (j x) = P.toFun x
  apply_right : ∀ x, Q.toFun x ∈ sphereDisc R → f (k x) = sphereInv (Q.toFun x)
  apply_root : ∀ i, ∀ u ∈ rootDisc (μ i) R, u⁻¹ ∈ rootDisc (μ i) R → u ≠ 0 → j (D i u) = k (E i u⁻¹)
  nodePairs_eq : C.nodePairs = Sym2.map j '' P.curve.nodePairs ∪ Sym2.map k '' Q.curve.nodePairs

/-- The roots over a region are roots over every smaller one. -/
theorem PolarMap.IsRoots.mono {P : PolarMap μ} {R R' : ℝ} (h : R' ≤ R)
    {D : Fin n → ℂ → P.curve.carrier} (hD : P.IsRoots R D) : P.IsRoots R' D := by
  have h1 : ∀ m, rootDisc m R' ⊆ rootDisc m R := fun m u hu => lt_of_lt_of_le hu h
  have h2 : sphereDisc R' ⊆ sphereDisc R := image_mono (ball_subset_ball h)
  refine ⟨fun i u hu => hD.isLocalDiffeomorphAt i u (h1 _ hu), fun i => (hD.injOn i).mono (h1 _),
    fun i k hik => (hD.disjoint hik).mono (image_mono (h1 _)) (image_mono (h1 _)), hD.apply_zero,
    fun i u hu => hD.toFun_apply i u (h1 _ hu), fun x hx => ?_,
    fun p hp => hD.toFun_branch p (h2 hp)⟩
  obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x (h2 hx)
  refine ⟨i, u, ?_, rfl⟩
  rw [hD.toFun_apply i u hu, sphereInv_sphereInv] at hx
  obtain ⟨z, hz, hzu⟩ := hx
  rw [OnePoint.coe_eq_coe] at hzu
  rw [rootDisc, mem_ofPred, ← norm_pow, ← hzu]
  exact mem_ball_zero_iff.1 hz

end GromovWitten

end
