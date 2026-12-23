/-
The homomorphisms from the fundamental group of the torus `ℝ² / ℤ²` to a group are the commuting
pairs.
-/
import Canon.Lemmas.FundamentalGroup.FlatTorus

/-!
# Homomorphisms from the fundamental group of the two-dimensional torus

The fundamental group of the torus `ℝ² / ℤ²` is `ℤ²`, so its homomorphisms to a group `G`, which
need not be commutative, are the pairs of commuting elements of `G`: the values on the two
generators.

## Main definitions and results

* `Manifold.FlatTorus.commutingPairEquiv G`: the homomorphisms from `ℤ²` to `G` are the pairs of
  commuting elements.
* `Manifold.FlatTorus.card_monoidHom_fundamentalGroup_two`: the number of the homomorphisms from
  the fundamental group of the torus, at any base point, is the number of these pairs.
* `Manifold.FlatTorus.card_commutingPairs_perm_three`: the symmetric group on three letters has
  eighteen of them.
-/

namespace Manifold

namespace FlatTorus

/-- An element of `ℤ²` is the product of the powers of the two generators by its components. -/
theorem eq_mulSingle_zpow_mul_mulSingle_zpow (v : Fin 2 → Multiplicative ℤ) :
    v = (Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ)) : Fin 2 → Multiplicative ℤ) ^
        Multiplicative.toAdd (v 0) *
      (Pi.mulSingle 1 (Multiplicative.ofAdd (1 : ℤ)) : Fin 2 → Multiplicative ℤ) ^
        Multiplicative.toAdd (v 1) := by
  have h : ∀ a : Multiplicative ℤ,
      Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd a = a := fun a => by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  funext i
  fin_cases i
  · change v 0 = ((Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ)) : Fin 2 → Multiplicative ℤ) ^
        Multiplicative.toAdd (v 0) *
      (Pi.mulSingle 1 (Multiplicative.ofAdd (1 : ℤ)) : Fin 2 → Multiplicative ℤ) ^
        Multiplicative.toAdd (v 1)) 0
    rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (by decide), one_zpow, mul_one, h]
  · change v 1 = ((Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ)) : Fin 2 → Multiplicative ℤ) ^
        Multiplicative.toAdd (v 0) *
      (Pi.mulSingle 1 (Multiplicative.ofAdd (1 : ℤ)) : Fin 2 → Multiplicative ℤ) ^
        Multiplicative.toAdd (v 1)) 1
    rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (by decide), one_zpow, one_mul, h]

/-- **The homomorphisms from `ℤ²` to a group are the pairs of commuting elements**: a
homomorphism goes to its values on the two generators, and a commuting pair `(a, b)` to the
homomorphism `(m, n) ↦ a ^ m * b ^ n`. -/
noncomputable def commutingPairEquiv (G : Type*) [Group G] :
    ((Fin 2 → Multiplicative ℤ) →* G) ≃ {p : G × G // p.1 * p.2 = p.2 * p.1} where
  toFun φ := ⟨(φ (Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ))),
      φ (Pi.mulSingle 1 (Multiplicative.ofAdd (1 : ℤ)))), by
    change φ _ * φ _ = φ _ * φ _
    rw [← map_mul, ← map_mul, mul_comm]⟩
  invFun p :=
    { toFun := fun v => p.1.1 ^ Multiplicative.toAdd (v 0) * p.1.2 ^ Multiplicative.toAdd (v 1)
      map_one' := by
        change p.1.1 ^ Multiplicative.toAdd (1 : Multiplicative ℤ) *
          p.1.2 ^ Multiplicative.toAdd (1 : Multiplicative ℤ) = 1
        rw [toAdd_one, zpow_zero, zpow_zero, one_mul]
      map_mul' := fun v w => by
        have hc : Commute p.1.1 p.1.2 := p.2
        have h := (hc.zpow_zpow (Multiplicative.toAdd (w 0)) (Multiplicative.toAdd (v 1))).eq
        change p.1.1 ^ Multiplicative.toAdd (v 0 * w 0) * p.1.2 ^ Multiplicative.toAdd (v 1 * w 1) =
          p.1.1 ^ Multiplicative.toAdd (v 0) * p.1.2 ^ Multiplicative.toAdd (v 1) *
            (p.1.1 ^ Multiplicative.toAdd (w 0) * p.1.2 ^ Multiplicative.toAdd (w 1))
        rw [toAdd_mul, toAdd_mul, zpow_add, zpow_add, mul_assoc, mul_assoc,
          ← mul_assoc (p.1.1 ^ Multiplicative.toAdd (w 0)), h, mul_assoc] }
  left_inv φ := by
    refine MonoidHom.ext fun v => ?_
    change φ _ ^ Multiplicative.toAdd (v 0) * φ _ ^ Multiplicative.toAdd (v 1) = φ v
    rw [← map_zpow, ← map_zpow, ← map_mul, ← eq_mulSingle_zpow_mul_mulSingle_zpow]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1.1 ^ Multiplicative.toAdd ((Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ)) :
          Fin 2 → Multiplicative ℤ) 0) *
        p.1.2 ^ Multiplicative.toAdd ((Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ)) :
          Fin 2 → Multiplicative ℤ) 1) = p.1.1
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide), toAdd_ofAdd, toAdd_one,
        zpow_one, zpow_zero, mul_one]
    · change p.1.1 ^ Multiplicative.toAdd ((Pi.mulSingle 1 (Multiplicative.ofAdd (1 : ℤ)) :
          Fin 2 → Multiplicative ℤ) 0) *
        p.1.2 ^ Multiplicative.toAdd ((Pi.mulSingle 1 (Multiplicative.ofAdd (1 : ℤ)) :
          Fin 2 → Multiplicative ℤ) 1) = p.1.2
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide), toAdd_ofAdd, toAdd_one,
        zpow_one, zpow_zero, one_mul]

/-- **The number of the homomorphisms from the fundamental group of the torus `ℝ² / ℤ²`**, at
any base point, to a group `G` is the number of the pairs of commuting elements of `G`. -/
theorem card_monoidHom_fundamentalGroup_two (G : Type*) [Group G] (x : FlatTorus 2) :
    Nat.card (FundamentalGroup (FlatTorus 2) x →* G) =
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} := by
  have := pathConnectedSpace 2
  rw [Nat.card_congr (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := FlatTorus 2)
    x 0).monoidHomCongrLeftEquiv, Nat.card_congr (windingEquiv 2).monoidHomCongrLeftEquiv,
    Nat.card_congr (commutingPairEquiv G)]

/-- The symmetric group on three letters has eighteen pairs of commuting elements. -/
theorem card_commutingPairs_perm_three :
    Nat.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18 := by
  rw [Nat.card_eq_fintype_card]
  decide

end FlatTorus

end Manifold
