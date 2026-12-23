/-
The Crane–Yetter state sum of the three anyons of the cyclic group of order three.
-/
import Canon.Lemmas.FurtherTheory.CraneYetter.ClosedManifolds
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# The state sum of the three anyons

For the graded vector spaces of `ℤ/3` with braiding `ω ^ (x y)`, `ω = exp (2 π i / 3)`, the state
sum of a closed oriented 4-manifold is `|H⁰| / |H¹|` times the sum of the powers `ω ^ (x ∪ x)` over
the classes `x` of its second cohomology modulo three.  The Gauss sums of the twist and of its
inverse differ.

## Main results

* `FurtherTheory.LineStateSum.eq_finsum_cubeRootUnit`
* `FurtherTheory.LineStateSum.gaussSum_cyclicThree`
-/

open CategoryTheory groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG AlgebraicTopology CraneYetter
open scoped Manifold

namespace FurtherTheory.LineStateSum

/-- The associator of the three anyons is trivial. -/
theorem cyclicThreeComplex_fst (a b c : Multiplicative (ZMod 3)) :
    cyclicThreeComplex.1.1 a b c = 1 :=
  cyclicAssoc_eq_one _ cubeRootUnit_pow_three a b c

/-- The two Gauss sums of the three anyons of twists `1`, `ω`, `ω`. -/
theorem gaussSum_cyclicThree :
    gaussSum ℂ (twist cyclicThreeComplex) 1 = 1 + 2 * cubeRootUnit ∧
      gaussSum ℂ (twist cyclicThreeComplex) (-1) = 1 + 2 * cubeRootUnit ^ 2 := by
  have h3 : (cubeRootUnit : ℂ) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, cubeRootUnit_pow_three, Units.val_one]
  have hinv : (cubeRootUnit : ℂ)⁻¹ = cubeRootUnit ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h3])
  have h4 : (cubeRootUnit : ℂ) ^ 4 = cubeRootUnit := by rw [pow_succ, h3, one_mul]
  have hsum : ∀ ε : ℤˣ, gaussSum ℂ (twist cyclicThreeComplex) ε =
      1 + (cubeRootUnit : ℂ) ^ (ε : ℤ) + (cubeRootUnit : ℂ) ^ (ε : ℤ) := fun ε => by
    rw [gaussSum_twist, show (Finset.univ : Finset (Multiplicative (ZMod 3))) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [cyclicThreeComplex_braid, toAdd_ofAdd, show (0 : ZMod 3).val = 0 from rfl,
      show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl, mul_zero, pow_zero,
      Units.val_one, one_zpow, mul_one, pow_one, Units.val_pow_eq_pow_val, h4, add_assoc,
      show 2 * 2 = 4 from rfl]
  constructor
  · rw [hsum, Units.val_one, zpow_one]
    ring
  · rw [hsum, Units.val_neg, Units.val_one, zpow_neg, zpow_one, hinv]
    ring

/-- The Gauss sum of the three anyons is not that of the inverse twist. -/
theorem gaussSum_cyclicThree_ne :
    gaussSum ℂ (twist cyclicThreeComplex) 1 ≠ gaussSum ℂ (twist cyclicThreeComplex) (-1) := by
  rw [gaussSum_cyclicThree.1, gaussSum_cyclicThree.2]
  intro e
  have h2 : cubeRootUnit ^ 1 = cubeRootUnit ^ 2 := Units.ext (by
    rw [pow_one, Units.val_pow_eq_pow_val]
    linear_combination (1 / 2 : ℂ) * e)
  exact absurd (cubeRootUnit_pow_eq_pow_iff.1 h2) (by decide)

/-- The powers of the cube root of unity as a homomorphism from `ℤ/3`. -/
noncomputable def cubePower : ZMod 3 →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (cubeRootUnit ^ a.val)) fun a b => by
    rw [← ofMul_mul, ← pow_add, cubeRootUnit_pow_eq_pow_iff.2]
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _

/-- The braiding of the three anyons on a product in the ring `ℤ/3`. -/
theorem cubePower_mul (a b : ZMod 3) :
    cubePower (a * b) = braidPairing cyclicThreeComplex_fst a b := by
  refine congrArg Additive.ofMul (cubeRootUnit_pow_eq_pow_iff.2 ?_)
  rw [ZMod.val_mul]
  exact Nat.mod_modEq _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] [BoundarylessManifold I W] {o : Manifold.Orientation I W}
  {T : TriangulationB W} {s : ℂ}

/-- **The state sum of the three anyons.**  On a closed oriented 4-manifold it is `|H⁰| / |H¹|`
times the sum over the second cohomology modulo three of the powers of `ω` whose exponents are the
squares `q x` of the classes on a fundamental cycle. -/
theorem eq_finsum_cubeRootUnit (h : IsStateSum ℂ (twist cyclicThreeComplex) W o T s)
    {c : singularChain W 4} (hc : Manifold.IsFundamentalCycle o c)
    {q : singularCohomologyB (ZMod 3) W (ZMod 3) 2 → ZMod 3}
    (hq : ∀ φ : singularCocyclesB (ZMod 3) W (ZMod 3) 2, q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 3) (ZMod 3)) 2 2 φ.1 φ.1) c) :
    s = (Nat.card (singularCohomologyB (ZMod 3) W (ZMod 3) 0) : ℂ) /
        Nat.card (singularCohomologyB (ZMod 3) W (ZMod 3) 1) *
      ∑ᶠ x, (cubeRootUnit : ℂ) ^ (q x).val := by
  rw [eq_finsum_cohomology (R := ZMod 3) (Q := fun x => Additive.toMul (cubePower (q x)))
    cyclicThreeComplex_fst h hc fun φ => ?_]
  · exact congrArg _ (finsum_congr fun x => Units.val_pow_eq_pow_val _ _)
  · rw [ofMul_toMul, hq, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      map_finsuppSum]
    exact Finset.sum_congr rfl fun σ _ => (map_zsmul cubePower _ _).trans
      (congrArg _ (cubePower_mul _ _))

end FurtherTheory.LineStateSum
