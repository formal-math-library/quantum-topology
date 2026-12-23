/-
The framing of the tubes of the torus knots in the 3-sphere.
-/
import Canon.Lemmas.Knot.TorusKnotWinding
import Canon.Lemmas.Knot.Longitude

/-!
# The framing of the tubes of the torus knots

For the tube `Knot.TorusKnotTube.tube p q h k` of the torus knot `T(p, q)`, twisted `k` times
with respect to the Clifford torus, the winding homomorphism of the knot complement takes the
value `p q + k` on the parallel and `1` on the meridian.  Since the meridian generates the first
homology of the knot complement, the tube has framing `p q + k` and no other, and it is
zero-framed exactly for `k = -(p q)`: the Clifford torus induces the framing `p q` of the torus
knot.

## Main results

* `Knot.TorusKnotTube.hasFraming_tube_iff`: the framing is `p q + k`.
* `Knot.TorusKnotTube.isZeroFramed_tube_iff`: the tube is zero-framed exactly for `k = -(p q)`.
* `Knot.TorusKnotTube.meridianHomology_zpow_injective`: the class of the meridian has infinite
  order.
-/

open scoped Manifold ContDiff
open Metric Real unitInterval

noncomputable section

namespace Knot.TorusKnotTube

/-- The parallel of the `k` times twisted tube of the torus knot `T(p, q)` winds `p q + k`
times. -/
theorem windingHom_parallelLoop (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    windingHom p q h ((tube p q h k).framingBase 0)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((tube p q h k).parallelLoop 0))) =
      Multiplicative.ofAdd (p * q + k) :=
  windingHom_parallel p q h k _ fun _ => rfl

/-- The meridian of each tube of the torus knot `T(p, q)` winds once. -/
theorem windingHom_meridianLoop (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    windingHom p q h ((tube p q h k).framingBase 0)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((tube p q h k).meridianLoop 0))) =
      Multiplicative.ofAdd 1 :=
  windingHom_meridian p q h k _ fun _ => rfl

/-- The winding homomorphism on the homology class of the parallel. -/
theorem lift_windingHom_parallelHomology (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    Abelianization.lift (windingHom p q h ((tube p q h k).framingBase 0))
        ((tube p q h k).parallelHomology 0) = Multiplicative.ofAdd (p * q + k) := by
  unfold Tube.parallelHomology
  rw [Abelianization.lift_apply_of, windingHom_parallelLoop]

/-- The winding homomorphism on the homology class of the meridian. -/
theorem lift_windingHom_meridianHomology (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    Abelianization.lift (windingHom p q h ((tube p q h k).framingBase 0))
        ((tube p q h k).meridianHomology 0) = Multiplicative.ofAdd 1 := by
  unfold Tube.meridianHomology
  rw [Abelianization.lift_apply_of, windingHom_meridianLoop]

/-- The only possible framing of the `k` times twisted tube of the torus knot `T(p, q)` is
`p q + k`. -/
theorem eq_of_hasFraming {p q : ℤ} {h : Int.gcd p q = 1} {k m : ℤ}
    (hm : (tube p q h k).HasFraming 0 m) : m = p * q + k := by
  have h1 := congrArg (Abelianization.lift (windingHom p q h ((tube p q h k).framingBase 0))) hm
  rw [map_zpow, lift_windingHom_parallelHomology, lift_windingHom_meridianHomology,
    ← ofAdd_zsmul] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp only [toAdd_ofAdd, smul_eq_mul, mul_one] at h2
  exact h2.symm

/-- The homology class of the meridian of a tube of a torus knot has infinite order. -/
theorem meridianHomology_zpow_injective (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    Function.Injective fun m : ℤ => (tube p q h k).meridianHomology 0 ^ m := by
  intro m m' hmm
  have h1 := congrArg (Abelianization.lift (windingHom p q h ((tube p q h k).framingBase 0))) hmm
  simp only [map_zpow, lift_windingHom_meridianHomology, ← ofAdd_zsmul] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simpa using h2

/-- A tube of the torus knot `T(p, q)` is zero-framed only if it is twisted `-(p q)` times with
respect to the Clifford torus. -/
theorem eq_neg_of_isZeroFramed {p q : ℤ} {h : Int.gcd p q = 1} {k : ℤ}
    (hT : (tube p q h k).IsZeroFramed) : k = -(p * q) := by
  have h1 : (tube p q h k).HasFraming 0 0 := by
    unfold Tube.HasFraming
    rw [hT 0, zpow_zero]
  have h2 := eq_of_hasFraming h1
  linarith

/-- The `k` times twisted tube of the torus knot `T(p, q)` has framing `p q + k`: the Clifford
torus induces the framing `p q`. -/
theorem hasFraming_tube (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    (tube p q h k).HasFraming 0 (p * q + k) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨m, hm⟩ := (tube p q h k).exists_hasFraming 0
  rw [← eq_of_hasFraming hm]
  exact hm

/-- The framings of the `k` times twisted tube of the torus knot `T(p, q)`: only `p q + k`. -/
theorem hasFraming_tube_iff (p q : ℤ) (h : Int.gcd p q = 1) (k m : ℤ) :
    (tube p q h k).HasFraming 0 m ↔ m = p * q + k :=
  ⟨eq_of_hasFraming, fun hm => hm ▸ hasFraming_tube p q h k⟩

/-- The tube of the torus knot `T(p, q)` twisted `-(p q)` times with respect to the Clifford
torus is zero-framed: its parallel is the preferred longitude of the knot. -/
theorem isZeroFramed_tube (p q : ℤ) (h : Int.gcd p q = 1) :
    (tube p q h (-(p * q))).IsZeroFramed := by
  intro i
  have h0 : i = 0 := Subsingleton.elim _ _
  subst h0
  have h1 := hasFraming_tube p q h (-(p * q))
  rw [add_neg_cancel] at h1
  exact h1.trans (zpow_zero _)

/-- The `k` times twisted tube of the torus knot `T(p, q)` is zero-framed exactly for
`k = -(p q)`. -/
theorem isZeroFramed_tube_iff (p q : ℤ) (h : Int.gcd p q = 1) (k : ℤ) :
    (tube p q h k).IsZeroFramed ↔ k = -(p * q) :=
  ⟨eq_neg_of_isZeroFramed, fun hk => hk ▸ isZeroFramed_tube p q h⟩

end Knot.TorusKnotTube
