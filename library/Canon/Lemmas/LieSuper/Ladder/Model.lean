import Canon.Lemmas.LieSuper.Ladder.Transport
import Canon.Lemmas.LieSuper.Ladder.Schur

/-!
# Ladder values from a model

A ladder value of a simple metrized Lie superalgebra can be computed on any model of it with any
metrizing form of the model, provided that the value is written as a multiple of the power of the
constant of the Killing form: the isomorphism carries the form of the model to a metrizing form
of the algebra, which differs from the given one by a non-zero scalar `c`; the constant of the
Killing form is then divided by `c` and the ladder value with `k` rungs by `c ^ k`.

## Main results

* `LieSuperalgebraB.HasLadderValue.exists_of_isIsomorphic`: if a model `g₀` with form `B₀` has
  Killing form `2 t₀ B₀` and ladder value `r t₀ ^ k`, then a simple `g` isomorphic to `g₀` with
  any metrizing form `B` has Killing form `2 t B` and ladder value `r t ^ k` for some `t`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {L₀ : Type*} [AddCommGroup L₀] [Module K L₀]
  {g : LieSuperalgebraB K L} {g₀ : LieSuperalgebraB K L₀}
  {B : LinearMap.BilinForm K L} {B₀ : LinearMap.BilinForm K L₀}

/-- **Ladder values from a model.** Let `g₀` be a Lie superalgebra metrized by `B₀` whose Killing
form is `2 t₀ B₀` and whose ladder operator with `k` rungs has the value `r t₀ ^ k`. Then every
simple Lie superalgebra `g` of finite dimension over an algebraically closed field that is
isomorphic to `g₀`, with any form `B` that metrizes it, has Killing form `2 t B` and ladder value
`r t ^ k` for some scalar `t`. -/
theorem HasLadderValue.exists_of_isIsomorphic [IsAlgClosed K] [FiniteDimensional K L]
    (h₀ : g₀.IsMetrized B₀) {k : ℕ} {r t₀ : K}
    (ht₀ : ∀ x y : L₀, g₀.supertrace (g₀.bracket x ∘ₗ g₀.bracket y) = 2 * t₀ * B₀ x y)
    (hv₀ : g₀.HasLadderValue B₀ k (r * t₀ ^ k)) (hiso : g₀.IsIsomorphic g) (hs : g.IsSimple)
    (h : g.IsMetrized B) :
    ∃ t : K, (∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y) ∧
      g.HasLadderValue B k (r * t ^ k) := by
  obtain ⟨e, hp, hb⟩ := hiso
  have h₁ := h₀.of_linearEquiv e hp hb
  obtain ⟨c, hc0, hc⟩ := h₁.exists_ne_zero_eq_smul_of_isSimple hs h
  have hB₀ : (B₀.comp (e.symm : L →ₗ[K] L₀) (e.symm : L →ₗ[K] L₀)).comp (e : L₀ →ₗ[K] L)
      (e : L₀ →ₗ[K] L) = B₀ := by
    ext x y
    simp
  have hv₁ : g.HasLadderValue (B₀.comp (e.symm : L →ₗ[K] L₀) (e.symm : L →ₗ[K] L₀)) k
      (r * t₀ ^ k) := HasLadderValue.of_linearEquiv e hp hb (by rw [hB₀]; exact hv₀)
  refine ⟨t₀ / c, fun x y => ?_, ?_⟩
  · have h1 := ht₀ (e.symm x) (e.symm y)
    rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.BilinForm.comp_apply,
      LinearEquiv.coe_coe, smul_eq_mul, ← mul_assoc, mul_assoc 2, div_mul_cancel₀ _ hc0, ← h1,
      ← supertrace_conj e hp, LinearEquiv.conj_comp, ← bracket_apply_equiv e hb,
      ← bracket_apply_equiv e hb, e.apply_symm_apply, e.apply_symm_apply]
  · have h2 := hv₁.smul h₁ hc0
    rw [← hc] at h2
    rwa [div_pow, ← mul_div_assoc]

end LieSuperalgebraB
