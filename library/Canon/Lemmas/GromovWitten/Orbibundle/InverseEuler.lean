/-
Euler classes of external sums and of powers of linear actions.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ProductEuler

/-!
# Euler classes of external sums and powers

The Euler class of an external sum of two orbibundles with linear actions of the multiplicative
group is the product of the Euler classes.  For the action of the scalars by their powers the
parameter is multiplied by the exponent.  So we know the Euler class when a scalar multiplies the
first vector of a pair and its inverse multiplies the second one.

## Main results

* `GromovWitten.Orbibundle.LinearAction.euler_prod`: external sums.
* `GromovWitten.Orbibundle.LinearAction.euler_pow`: powers.
* `GromovWitten.Orbibundle.euler_inverseAction`: the action by a scalar and its inverse.
-/

open AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {B B₀ B₁ : Type} [TopologicalSpace B] [TopologicalSpace B₀] [TopologicalSpace B₁]
  [CompactSpace B] [Nonempty B] [CompactSpace B₀] [Nonempty B₀] [CompactSpace B₁] [Nonempty B₁]
  {D D₀ D₁ v v₀ v₁ : ℕ} {chart : B → OrbifoldChart D B} {chart₀ : B₀ → OrbifoldChart D₀ B₀}
  {chart₁ : B₁ → OrbifoldChart D₁ B₁} {w : Fin v → ℕ} {w₀ : Fin v₀ → ℕ} {w₁ : Fin v₁ → ℕ}
  {E : Orbibundle chart w} {E₀ : Orbibundle chart₀ w₀} {E₁ : Orbibundle chart₁ w₁}

namespace LinearAction

/-- **The Euler class of an external sum** is the product of the Euler classes. -/
theorem euler_prod (ρ₀ : LinearAction E₀) (ρ₁ : LinearAction E₁) : (ρ₀.prod ρ₁).euler =
    ρ₀.euler.map (ComplexCohomology.pullback .fst).toRingHom *
      ρ₁.euler.map (ComplexCohomology.pullback .snd).toRingHom := by
  have h := euler_mul ρ₀ ρ₁ (c := 1) (by rw [one_smul]; exact isCup_thomCochain ρ₀ ρ₁)
  rw [h, one_smul, C_1, one_mul]

/-- **The Euler class for the powers of the scalars**: the parameter is multiplied by the
exponent. -/
theorem euler_pow (ρ : LinearAction E) (n : ℤ) : (ρ.pow n).euler = stretch B n ρ.euler := by
  obtain ⟨ν, hν, hc⟩ := exists_seqPow n
  have h := toPolynomial_pullback_powerMap (g := .id B) (hν := hν) hc ρ.euler
  rw [show (ComplexCohomology.pullback (.id B)).toRingHom = .id _ from
    congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ..), Polynomial.map_id] at h
  rw [← h, euler, euler, ofPolynomial_toPolynomial]
  refine congrArg (toPolynomial B) (Eq.trans (congrArg (ComplexCohomology.of _) ?_)
    (singularCohomologyRingMap_of _ _ _ _).symm)
  have h1 := singularCochainMap_mem_singularCoboundaries (ρ.pow n).borelZero
    (ρ.powMap_thomCochain_sub_mem hν)
  rw [map_sub, singularCochainMap_comm (g' := ρ.borelZero) (f' := powerMap (.id B) hν)
    (by exact homotopyQuotient_ext fun _ => rfl)] at h1
  exact (singularCohomologyB.mk_eq_mk_iff.2 h1).symm

end LinearAction

/-- **The Euler class for a scalar and its inverse** is the product of the Euler class of the first
orbibundle and that of the second one with the opposite parameter. -/
theorem euler_inverseAction (E₀ : Orbibundle chart₀ w₀) (E₁ : Orbibundle chart₁ w₁) :
    (inverseAction E₀ E₁).euler =
      E₀.eulerOfRank.map (ComplexCohomology.pullback .fst).toRingHom *
        (stretch B₁ (-1) E₁.eulerOfRank).map (ComplexCohomology.pullback .snd).toRingHom := by
  rw [inverseAction, LinearAction.euler_prod, LinearAction.euler_pow, euler_scaleAction,
    euler_scaleAction, Int.cast_neg, Int.cast_one]

end GromovWitten.Orbibundle
