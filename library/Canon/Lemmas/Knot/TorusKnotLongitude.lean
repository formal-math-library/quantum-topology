/-
The solid tori around the torus knots: the meridian and the parallel in the knot group.
-/
import Canon.Lemmas.Knot.TrefoilLongitude
import Canon.Lemmas.Knot.TubeTopology

/-!
# The meridian and the parallel of a torus knot in the knot group

The tube `Knot.TorusKnotTube.tube p q h k` of the torus knot `T(p, q)` in the 3-sphere, twisted
`k` times with respect to the Clifford torus, gives an embedding
`Knot.TorusKnotTube.solidTorus p q h k` of the solid torus `S¹ × D²` whose core circle is mapped
onto the knot.  On its boundary torus lie the meridian loop `s ↦ (1, e^{2πis})` and the parallel
loop `s ↦ (e^{2πis}, 1)`.  This file states, for arbitrary loops of the knot complement with
these values, how their classes behave in the knot group and in its abelianisation: the winding
homomorphism of `Canon.Lemmas.Knot.TorusKnotWinding` takes the values `1` and `p q + k` on
them, and the class of the meridian generates the abelianised group, so that
`parallel * meridian ^ n` is homologically trivial exactly for `n = -(p q + k)`.

The knot is given as a subset `K` with a proof that it is the image of `Knot.torusKnot p q h`,
so that the results apply to every description of that subset.

## Main definitions

* `Knot.TorusKnotTube.solidTorus p q h k`: the solid torus around the torus knot.

## Main results

* `Knot.TorusKnotTube.isEmbedding_solidTorus`, `Knot.TorusKnotTube.image_solidTorus_core`: it
  is an embedding, and the image of the core circle is the knot.
* `Knot.TorusKnotTube.coe_tube_two_three`, `Knot.TorusKnotTube.coe_solidTorus_two_three_exp`:
  the formulas for the trefoil `T(2, 3)`.
* `Knot.TorusKnotTube.exists_monoidHom_meridian_parallel`: the linking homomorphism.
* `Knot.TorusKnotTube.abelianization_parallel_mul_meridian_zpow_eq_one_iff`: the power of the
  meridian that makes the parallel homologically trivial.
* `Knot.TorusKnotTube.map_parallel_eq_map_meridian_zpow`: in every commutative quotient of the
  knot group the parallel is the power `p q + k` of the meridian.
* `Knot.TorusKnotTube.meridian_zpow_eq_one_iff`: the meridian has infinite order.
* `Knot.TorusKnotTube.parallel_two_three_ne_one`: the parallels of the trefoil are not
  null-homotopic in the complement.
-/

open scoped Manifold unitInterval
open Metric Real

noncomputable section

namespace Knot

/-- The image of a knot is the image of its parametrization. -/
theorem Link.carrier_eq_range_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (L : Link (𝓡 3) M 1) :
    L.carrier = Set.range (L 0) := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩

namespace TorusKnotTube

/-- The inclusion of the unit circle into the closed unit disc of the complex plane. -/
def discInclusion (z : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩

/-- The solid torus around the torus knot `T(p, q)`, twisted `k` times with respect to the
Clifford torus, as a map of `S¹ × D²` into the 3-sphere: the point `(e^{it}, w)` goes to
`Knot.TorusKnotTube.tube p q h k 0 (t, w)`. -/
def solidTorus (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) (x : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (tube p q h k).solidTorusMap 0 (x.2, x.1)

variable (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ)

/-- The solid torus at `(e^{it}, w)` is the point `tubeFun p q k (t, w)` of `ℝ⁴`. -/
theorem coe_solidTorus_exp (t : ℝ) (w : closedBall (0 : ℂ) 1) :
    ((solidTorus p q h k (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = tubeFun p q k (t, (w : ℂ)) := by
  unfold solidTorus
  rw [Tube.solidTorusMap_exp, coe_tube]

/-- A map of the solid torus with the values of the solid torus around a torus knot at the
points `(e^{it}, w)` is that solid torus. -/
theorem eq_solidTorus_of_forall_exp
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1),
      ((ν (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = solidTorus p q h k (Circle.exp t, w)) :
    ν = solidTorus p q h k := by
  funext x
  obtain ⟨z, w⟩ := x
  rw [← Circle.exp_arg z]
  exact Subtype.ext (hν _ w)

/-- The solid torus around a torus knot is an embedding. -/
theorem isEmbedding_solidTorus : Topology.IsEmbedding (solidTorus p q h k) :=
  ((tube p q h k).isClosedEmbedding_solidTorusMap 0).isEmbedding.comp
    (Homeomorph.prodComm Circle (closedBall (0 : ℂ) 1)).isEmbedding

/-- The core circle of the solid torus around a torus knot is mapped onto the knot. -/
theorem image_solidTorus_core :
    solidTorus p q h k '' {x | (x.2 : ℂ) = 0} = (torusKnot p q h).carrier := by
  rw [Link.carrier_eq_range_zero]
  ext y
  constructor
  · rintro ⟨⟨v, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    refine ⟨Complex.arg (v : ℂ), ?_⟩
    rw [← (tube p q h k).core]
    simp [solidTorus, Tube.solidTorusMap, hw']
  · rintro ⟨t, rfl⟩
    refine ⟨(Circle.exp t, ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩), rfl, ?_⟩
    rw [← (tube p q h k).core]
    exact (tube p q h k).solidTorusMap_exp 0 _ t

/-- The tube of the trefoil `T(2, 3)` in coordinates: with `ζ = e^{ikt} w / (28 √(1 + |w|²))`,
the point `(t, w)` goes to
`(cos (π/4 - Im ζ) e^{i(3t - 2 Re ζ)}, sin (π/4 - Im ζ) e^{i(2t + 3 Re ζ)})`. -/
theorem coe_tube_two_three (h : Int.gcd 2 3 = 1) (k : ℤ) (t : ℝ) (w ζ : ℂ)
    (hζ : ζ = Complex.exp ((k : ℂ) * t * Complex.I) * w / ((28 * √(1 + ‖w‖ ^ 2) : ℝ) : ℂ)) :
    ((tube 2 3 h k 0 (t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (π / 4 - ζ.im) * cos (3 * t - 2 * ζ.re), cos (π / 4 - ζ.im) * sin (3 * t - 2 * ζ.re),
        sin (π / 4 - ζ.im) * cos (2 * t + 3 * ζ.re),
        sin (π / 4 - ζ.im) * sin (2 * t + 3 * ζ.re)] := by
  have hb : bend 2 3 k (t, w) = ζ := by
    have hρ : (0 : ℝ) < √(1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [hζ]
    unfold bend eps SphereTube.rho SphereTube.twist
    push_cast
    field_simp
    ring
  rw [coe_tube]
  unfold tubeFun torusPoint
  rw [hb]
  push_cast
  rfl

/-- The solid torus around the trefoil `T(2, 3)` in coordinates: with
`ζ = e^{ikt} w / (28 √(1 + |w|²))`, the point `(e^{it}, w)` goes to
`(cos (π/4 - Im ζ) e^{i(3t - 2 Re ζ)}, sin (π/4 - Im ζ) e^{i(2t + 3 Re ζ)})`. -/
theorem coe_solidTorus_two_three_exp (h : Int.gcd 2 3 = 1) (k : ℤ) (t : ℝ)
    (w : closedBall (0 : ℂ) 1) (ζ : ℂ)
    (hζ : ζ = Complex.exp ((k : ℂ) * t * Complex.I) * (w : ℂ) /
      ((28 * √(1 + ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ)) :
    ((solidTorus 2 3 h k (Circle.exp t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
      !₂[cos (π / 4 - ζ.im) * cos (3 * t - 2 * ζ.re), cos (π / 4 - ζ.im) * sin (3 * t - 2 * ζ.re),
        sin (π / 4 - ζ.im) * cos (2 * t + 3 * ζ.re),
        sin (π / 4 - ζ.im) * sin (2 * t + 3 * ζ.re)] := by
  rw [coe_solidTorus_exp, ← coe_tube 2 3 h k 0]
  exact coe_tube_two_three h k t w ζ hζ

variable {p q h k}
variable {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {x : ↥Kᶜ}

/-- A loop along the meridian circle `s ↦ (1, e^{2πis})` of the solid torus has the values
`tube p q h k 0 (0, e^{2πis})`. -/
theorem coe_meridian_of_solidTorus (μ : Path x x)
    (hμ : ∀ s : I, ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1, discInclusion (1 * Circle.exp (2 * π * s)))) (s : I) :
    ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tube p q h k 0 (0, Complex.exp (2 * π * s * Complex.I)) := by
  rw [hμ s]
  simp [solidTorus, Tube.solidTorusMap, discInclusion]

/-- A loop along the parallel circle `s ↦ (e^{2πis}, 1)` of the solid torus has the values
`tube p q h k 0 (2πs, 1)`. -/
theorem coe_parallel_of_solidTorus (l : Path x x)
    (hl : ∀ s : I, ((l s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1 * Circle.exp (2 * π * s), discInclusion 1)) (s : I) :
    ((l s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = tube p q h k 0 (2 * π * s, 1) := by
  rw [hl s, one_mul]
  unfold solidTorus
  rw [Tube.solidTorusMap_exp]
  simp [discInclusion]

/-- **The linking homomorphism of a torus knot.**  There is a homomorphism from the group of the
torus knot `T(p, q)` to the integers that takes the value `1` on a loop along the meridian
circle and `p q + k` on a loop along the parallel circle of the solid torus twisted `k` times
with respect to the Clifford torus: the winding number of `(√2 z₁)^p - (√2 z₂)^q` around the
origin. -/
theorem exists_monoidHom_meridian_parallel (hK : K = (torusKnot p q h).carrier) (μ l : Path x x)
    (hμ : ∀ s : I, ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1, discInclusion (1 * Circle.exp (2 * π * s))))
    (hl : ∀ s : I, ((l s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1 * Circle.exp (2 * π * s), discInclusion 1)) :
    ∃ Φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ,
      Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = Multiplicative.ofAdd 1 ∧
        Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
          Multiplicative.ofAdd (p * q + k) := by
  obtain rfl : K = Set.range (torusKnot p q h 0) := hK.trans (Link.carrier_eq_range_zero _)
  refine ⟨windingHom p q h x, windingHom_meridian p q h k μ fun s => ?_,
    windingHom_parallel p q h k l fun s => ?_⟩
  · rw [coe_meridian_of_solidTorus μ hμ s, coe_tube]
  · rw [coe_parallel_of_solidTorus l hl s, coe_tube]

/-- The class of a loop along the meridian circle of the solid torus around a torus knot
generates the abelianised knot group. -/
theorem zpowers_abelianization_meridian (hK : K = (torusKnot p q h).carrier) (μ : Path x x)
    (hμ : ∀ s : I, ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1, discInclusion (1 * Circle.exp (2 * π * s)))) :
    Subgroup.zpowers
      (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) = ⊤ := by
  obtain rfl : K = Set.range (torusKnot p q h 0) := hK.trans (Link.carrier_eq_range_zero _)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact (tube p q h k).zpowers_abelianization_meridian 0 μ (coe_meridian_of_solidTorus μ hμ)

/-- **The framing of the solid torus around a torus knot.**  For loops `μ` and `l` of the
complement of the torus knot `T(p, q)` along the meridian circle and the parallel circle of the
solid torus twisted `k` times with respect to the Clifford torus, the class of `l * μ ^ n` in the
abelianised knot group is trivial exactly for `n = -(p q + k)`. -/
theorem abelianization_parallel_mul_meridian_zpow_eq_one_iff (hK : K = (torusKnot p q h).carrier)
    (μ l : Path x x)
    (hμ : ∀ s : I, ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1, discInclusion (1 * Circle.exp (2 * π * s))))
    (hl : ∀ s : I, ((l s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1 * Circle.exp (2 * π * s), discInclusion 1)) (n : ℤ) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) ^ n) = 1 ↔ n = -(p * q + k) := by
  obtain ⟨Φ, hm, hp⟩ := exists_monoidHom_meridian_parallel hK μ l hμ hl
  have hgen := zpowers_abelianization_meridian hK μ hμ
  have hpar : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
      Subgroup.zpowers
        (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) := by
    rw [hgen]
    exact Subgroup.mem_top _
  obtain ⟨m, hm'⟩ := Subgroup.mem_zpowers_iff.1 hpar
  have hmc : m = p * q + k := by
    have h1 := congrArg (Abelianization.lift Φ) hm'
    rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hm, hp,
      ← ofAdd_zsmul, smul_eq_mul, mul_one] at h1
    exact Multiplicative.ofAdd.injective h1
  constructor
  · intro hn
    have h1 := congrArg (Abelianization.lift Φ) hn
    rw [Abelianization.lift_apply_of, map_mul, map_zpow, hp, hm, ← ofAdd_zsmul, ← ofAdd_add,
      smul_eq_mul, mul_one, map_one] at h1
    have h2 : p * q + k + n = 0 := ofAdd_eq_one.1 h1
    omega
  · rintro rfl
    rw [map_mul, map_zpow, ← hm', hmc, ← zpow_add, add_neg_cancel, zpow_zero]

/-- **The linking number of the parallel of a torus knot.**  Every homomorphism from the group of
the torus knot `T(p, q)` to a commutative group sends a loop along the parallel circle of the
solid torus twisted `k` times with respect to the Clifford torus to the power `p q + k` of the
image of a loop along the meridian circle. -/
theorem map_parallel_eq_map_meridian_zpow (hK : K = (torusKnot p q h).carrier) (μ l : Path x x)
    (hμ : ∀ s : I, ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1, discInclusion (1 * Circle.exp (2 * π * s))))
    (hl : ∀ s : I, ((l s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1 * Circle.exp (2 * π * s), discInclusion 1))
    {G : Type*} [CommGroup G] (Φ : FundamentalGroup ↥Kᶜ x →* G) :
    Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      Φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) ^ (p * q + k) := by
  have h1 := congrArg (Abelianization.lift Φ)
    ((abelianization_parallel_mul_meridian_zpow_eq_one_iff hK μ l hμ hl (-(p * q + k))).2 rfl)
  rw [Abelianization.lift_apply_of, map_mul, map_zpow, map_one, zpow_neg, mul_inv_eq_one] at h1
  exact h1

/-- The class of a loop along the meridian circle of the solid torus around a torus knot has
infinite order in the knot group. -/
theorem meridian_zpow_eq_one_iff (hK : K = (torusKnot p q h).carrier) (μ : Path x x)
    (hμ : ∀ s : I, ((μ s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus p q h k (1, discInclusion (1 * Circle.exp (2 * π * s)))) (n : ℤ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) ^ n = 1 ↔ n = 0 := by
  obtain rfl : K = Set.range (torusKnot p q h 0) := hK.trans (Link.carrier_eq_range_zero _)
  refine ⟨fun hn => ?_, fun hn => by rw [hn, zpow_zero]⟩
  have hm : windingHom p q h x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
      Multiplicative.ofAdd 1 :=
    windingHom_meridian p q h k μ fun s => by rw [coe_meridian_of_solidTorus μ hμ s, coe_tube]
  have h1 := congrArg (windingHom p q h x) hn
  rw [map_zpow, hm, ← ofAdd_zsmul, smul_eq_mul, mul_one, map_one] at h1
  exact ofAdd_eq_one.1 h1

/-- **The parallels of the trefoil are knotted.**  A loop of the complement of the trefoil
`T(2, 3)` along the parallel circle of any of the solid tori around it is not null-homotopic:
its class in the knot group is not trivial. -/
theorem parallel_two_three_ne_one {h : Int.gcd 2 3 = 1} {k : ℤ}
    (hK : K = (torusKnot 2 3 h).carrier) (l : Path x x)
    (hl : ∀ s : I, ((l s : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      solidTorus 2 3 h k (1 * Circle.exp (2 * π * s), discInclusion 1)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) ≠ 1 := by
  obtain rfl : K = Set.range (torusKnot 2 3 h 0) := hK.trans (Link.carrier_eq_range_zero _)
  exact fromPath_parallel_two_three_ne_one h k l fun s => by
    rw [coe_parallel_of_solidTorus l hl s, coe_tube]

end TorusKnotTube

end Knot
