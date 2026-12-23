/-
Stabilisation of a code multiplies Kuperberg's contraction by the value of one crossing.
-/
import Canon.Lemmas.Kuperberg.DisjointUnion
import Canon.Lemmas.Kuperberg.BasisContraction
import Canon.Lemmas.Kuperberg.BasePointMove

/-!
# Stabilisation of a code

A stabilisation of a Heegaard diagram adds a lower and an upper circle which cross each other
once and no other circle. The contraction is then multiplied by the value `φ (g v)` of this one
crossing: the form `φ` of the new upper circle at the image of the vector `v` of the new lower
circle under the map `g` of the crossing. In Kuperberg's framed rule this value is `1` when the
crossing carries a power of the tilt and one of the two circles has the index `0`.

## Main results

* `Kuperberg.contraction_stabilise`: the contraction of a stabilised code.
* `Kuperberg.framedContraction_stabilise`: the same for the framed rule.
* `Kuperberg.twistedIntegral_crossingMap_stabilise_lower`,
  `Kuperberg.twistedIntegral_crossingMap_stabilise_upper`: the new crossing has the value `1`.
-/

open WithConv

namespace Kuperberg

section Contraction

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The contraction of one lower circle and one upper circle with one crossing is the form of
the upper circle at the image of the vector of the lower circle. -/
theorem contraction_single (b : Module.Basis ι k H) (v : H) (φ : H →ₗ[k] k) (g : H →ₗ[k] H) :
    contraction b [(v, [(0 : Fin 1)])] [(φ, [(0 : Fin 1)])] (fun _ => g) = φ (g v) := by
  unfold contraction circleWeight
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [sum_fin_one_arrow fun i => (toConv (b.coord i)).ofConv v * φ (g (b i))]
  exact sum_coord_mul_apply b v (φ ∘ₗ g)

/-- **Stabilisation.** A new lower circle and a new upper circle which cross once and meet no
other circle multiply the contraction by the value of their crossing. -/
theorem contraction_stabilise (b : Module.Basis ι k H) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H) (v : H) (φ : H →ₗ[k] k)
    (g : H →ₗ[k] H) :
    contraction b ((lower.map fun c => (c.1, c.2.map Sum.inl)) ++ [(v, [Sum.inr (0 : Fin 1)])])
        ((upper.map fun c => (c.1, c.2.map Sum.inl)) ++ [(φ, [Sum.inr (0 : Fin 1)])])
        (Sum.elim f fun _ => g) =
      contraction b lower upper f * φ (g v) := by
  rw [← contraction_single b v φ g]
  exact contraction_sum b lower upper f [(v, [(0 : Fin 1)])] [(φ, [(0 : Fin 1)])] fun _ => g

end Contraction

section Framed

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Kuperberg's framed rule for a stabilised code: the scalar is multiplied by the value of the
new crossing. -/
theorem framedContraction_stabilise (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ) (el mu n₀ t₀ : ℤ) :
    framedContraction b P
        ((lower.map fun c => (c.1, c.2.map Sum.inl)) ++ [(el, [Sum.inr (0 : Fin 1)])])
        ((upper.map fun c => (c.1, c.2.map Sum.inl)) ++ [(mu, [Sum.inr (0 : Fin 1)])])
        (Sum.elim n fun _ => n₀) (Sum.elim t fun _ => t₀) =
      framedContraction b P lower upper n t *
        twistedIntegral P mu (crossingMap P n₀ t₀ (twistedCointegral P el)) := by
  unfold framedContraction
  rw [← contraction_stabilise b _ _ _ (twistedCointegral P el) (twistedIntegral P mu)
    (crossingMap P n₀ t₀)]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  congr 1
  funext z
  cases z <;> rfl

/-- The crossing of a stabilisation has the value `1` when the upper circle has the index `0`
and the crossing carries a power of the tilt. -/
theorem twistedIntegral_crossingMap_stabilise_upper (P : IntegralPair k H) (el t₀ : ℤ) :
    twistedIntegral P 0 (crossingMap P 0 t₀ (twistedCointegral P el)) = 1 := by
  rw [crossingMap, zpow_zero, LinearMap.comp_apply, tiltPow_twistedCointegral,
    twistedIntegral_zero]
  show P.integral (TensorProduct.rid k H
    ((dualPhasePow P el).lTensor H (Coalgebra.comul P.cointegral))) = 1
  rw [apply_rid_lTensor, P.isRightIntegralOn, P.integral_cointegral, one_smul]
  have h := dualPhasePow_mul P el 1 (phaseElement P)
  rw [one_mul, dualPhasePow_phaseElement] at h
  exact (mul_eq_right₀ (zpow_ne_zero el (dualPhase_phaseElement_ne_zero P))).1 h.symm

/-- The crossing of a stabilisation has the value `1` when the lower circle has the index `0`
and the crossing carries a power of the tilt. -/
theorem twistedIntegral_crossingMap_stabilise_lower (P : IntegralPair k H) (mu t₀ : ℤ) :
    twistedIntegral P mu (crossingMap P 0 t₀ (twistedCointegral P 0)) = 1 := by
  rw [crossingMap, zpow_zero, LinearMap.comp_apply, tiltPow_twistedCointegral,
    twistedCointegral_zero]
  show twistedIntegral P mu P.cointegral = 1
  rw [twistedIntegral_apply, P.isRightIntegral, map_smul, P.integral_cointegral, smul_eq_mul,
    mul_one, phaseElementPow_eq_zpow]
  have h : ((Units.map (Bialgebra.counitAlgHom k H : H →* k)) (phaseUnit P ^ mu) : k) = 1 := by
    rw [map_zpow, show Units.map (Bialgebra.counitAlgHom k H : H →* k) (phaseUnit P) = 1 from
      Units.ext (isGroupLikeElem_phaseElement P).counit_eq_one, one_zpow, Units.val_one]
  exact h

end Framed

end Kuperberg
