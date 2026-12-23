import Canon.Lemmas.Lie.EnvelopingTwistCalculus
import Canon.Lemmas.Lie.QuasiHopfTwist
import Mathlib.Algebra.DualNumber

/-!
# The twist of `U(g)⟦h⟧` by `1 + h ε x ⊗ y²` when `[y, x] = y`

For `x`, `y` in a Lie algebra `g` with `[y, x] = y`, the twist of the undeformed `U(g)⟦h⟧` by
`1 + h ε x ⊗ y²` is a quasi-Hopf QUE algebra whose comultiplication has `2ε x ⊗ y²` as term of
index `1` at `x`, and whose `Φ` has `2ε x ⊗ y ⊗ y` as term of index `1`. Conversely such a
comultiplication forces the term of index `1` of `Φ` not to commute with `(id ⊗ Δ)(Δ(x))`.

## Main results

* `QuasiHopfQUEAlgebra.exists_twist_of_lie_eq`: the twist, with its terms of index `1`.
* `QuasiHopfQUEAlgebra.comul_one_sub_eq_commutator`: coassociativity up to `Φ` in `h`-degree
  one.
* `QuasiHopfQUEAlgebra.assoc_one_mul_sub_of_comul_one`: if the comultiplication has
  `c x ⊗ y²` as term of index `1` at `x`, the commutator of the term of index `1` of `Φ` with
  `(id ⊗ Δ)(Δ(x))` is `2c x ⊗ y ⊗ y`.
* `QuasiHopfQUEAlgebra.assoc_one_ne_zero_of_comul_one`: over an associative algebra `B` with
  linear forms that take the value `1` at `a` and `b`, such a comultiplication with `2c ≠ 0`
  forces `Φ ≢ 1` modulo `h²`.
-/

noncomputable section

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open UniversalEnvelopingAlgebra (ι)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace QuasiHopfQUEAlgebra

section Twist

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- If `[y, x] = y` in `g` and `ε² = 0`, the twist of the undeformed `U(g)⟦h⟧` by
`1 + h ε x ⊗ y²` has the multiplication and unit of `U(g)`, a comultiplication with
`2ε x ⊗ y²` as term of index `1` at `x`, and `2ε x ⊗ y ⊗ y` as term of index `1` of `Φ`. -/
theorem exists_twist_of_lie_eq {ε : k} (hε : ε * ε = 0) {x y : g} (h : ⁅y, x⁆ = y) :
    ∃ A : QuasiHopfQUEAlgebra k g,
      A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
      A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∧
      A.comul 1 (ι k x) = (2 * ε) • (ι k x ⊗ₜ[k] (ι k y * ι k y)) ∧
      A.assoc 1 1 = (2 * ε) • (ι k x ⊗ₜ[k] (ι k y ⊗ₜ[k] ι k y)) := by
  obtain ⟨A, hm, hu, -, hc, hΦ⟩ := exists_twist hε x y
  refine ⟨A, hm, hu, ?_, hΦ⟩
  rw [hc, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    UniversalEnvelopingAlgebra.tmul_mul_comul_sub h, smul_smul, mul_comm]

/-- With the unit of `U(g)`, the term of index `1` of the comultiplication vanishes at `1`. -/
theorem comul_one_one (A : QuasiHopfQUEAlgebra k g)
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))) :
    A.comul 1 1 = 0 := by
  have h := LinearMap.congr_fun (congrFun A.comul_unit 1) (1 : k)
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, hu] using h

/-- Coassociativity up to `Φ` in `h`-degree one: with the multiplication of `U(g)`, the term of
index `1` of `(id ⊗ Δ)Δ(a) - (Δ ⊗ id)Δ(a)` is the commutator `φ X - X φ` of the term `φ` of
index `1` of `Φ` with `X = (id ⊗ Δ₀)Δ₀(a)`. -/
theorem comul_one_sub_eq_commutator (A : QuasiHopfQUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (a : UniversalEnvelopingAlgebra k g) :
    TensorProduct.map LinearMap.id Coalgebra.comul (A.comul 1 a) +
        TensorProduct.map LinearMap.id (A.comul 1) (Coalgebra.comul a) -
      TensorProduct.assoc k _ _ _
        (TensorProduct.map Coalgebra.comul LinearMap.id (A.comul 1 a) +
          TensorProduct.map (A.comul 1) LinearMap.id (Coalgebra.comul a)) =
      A.assoc 1 1 * TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul a) -
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul a) * A.assoc 1 1 := by
  have h0 : A.assoc 0 1 = 1 := by rw [A.assoc_zero, Algebra.linearMap_apply, map_one]
  have hc : A.comul 0 = Coalgebra.comul := A.comul_zero
  have hp := LinearMap.congr_fun (congrFun A.comul_comul 1) a
  simp [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, hm, hc, h0] at hp
  simp only [m₃_tmul] at hp
  have hco : TensorProduct.assoc k _ _ _
      (TensorProduct.map Coalgebra.comul LinearMap.id (Coalgebra.comul a)) =
      TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul a) :=
    Coalgebra.coassoc_apply a
  rw [hco, mul_one_tensor, one_mul_tensor, ← map_add] at hp
  rw [sub_eq_sub_iff_add_eq_add, add_comm (A.assoc 1 1 * _), ← hp, add_comm]

/-- With the multiplication and unit of `U(g)`, if the comultiplication has `c x ⊗ y²` as term of
index `1` at `x`, then the term `φ` of index `1` of `Φ` satisfies `φ X - X φ = 2c x ⊗ y ⊗ y`
for `X = (id ⊗ Δ₀)Δ₀(x)`. -/
theorem assoc_one_mul_sub_of_comul_one (A : QuasiHopfQUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    (x y : g) (c : k) (hc : A.comul 1 (ι k x) = c • (ι k x ⊗ₜ[k] (ι k y * ι k y))) :
    A.assoc 1 1 * TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul (ι k x)) -
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul (ι k x)) * A.assoc 1 1 =
      (2 * c) • (ι k x ⊗ₜ[k] (ι k y ⊗ₜ[k] ι k y)) := by
  rw [← comul_one_sub_eq_commutator A hm]
  exact UniversalEnvelopingAlgebra.map_comul_sub_assoc_map_comul x y (A.comul 1) c
    (comul_one_one A hu) hc

end Twist

section OfAssociative

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- Over an associative algebra `B` with linear forms `φ`, `ψ` that take the value `1` at `a`,
`b`: with the multiplication and unit of `U(B)`, a comultiplication with `c a ⊗ b²` as term of
index `1` at `a`, where `2c ≠ 0`, is not coassociative, and the term of index `1` of `Φ` is not
zero. -/
theorem assoc_one_ne_zero_of_comul_one (A : QuasiHopfQUEAlgebra k B)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k B)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k B)))
    (φ ψ : B →ₗ[k] k) {a b : B} (ha : φ a = 1) (hb : ψ b = 1) {c : k}
    (hc : A.comul 1 (ι k a) = c • (ι k a ⊗ₜ[k] (ι k b * ι k b))) (h2c : 2 * c ≠ 0) :
    A.assoc 1 1 ≠ 0 := fun h => by
  have h1 := assoc_one_mul_sub_of_comul_one A hm hu a b c hc
  rw [h, zero_mul, MulZeroClass.mul_zero, sub_zero] at h1
  exact h2c (UniversalEnvelopingAlgebra.smul_tmul_tmul_eq_zero φ ψ ha hb h1.symm)

end OfAssociative

end QuasiHopfQUEAlgebra

/-- `4ε ≠ 0` in the dual numbers over `ℚ`. -/
theorem DualNumber.two_mul_two_mul_eps_ne_zero :
    2 * (2 * (DualNumber.eps : DualNumber ℚ)) ≠ 0 := fun h => by
  have h4 := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_mul, DualNumber.snd_mul, DualNumber.snd_eps, DualNumber.fst_eps, mul_one,
    mul_zero, add_zero, TrivSqZeroExt.snd_zero, show TrivSqZeroExt.fst (2 : DualNumber ℚ) = 2 from
      map_ofNat (TrivSqZeroExt.fstHom ℚ ℚ ℚ) 2,
    show TrivSqZeroExt.snd (2 : DualNumber ℚ) = 0 from rfl] at h4
  norm_num at h4
