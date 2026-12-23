/-
Equal Hecke maps on the tensor powers give a tensor equivalence with a twist.
-/
import Canon.Lemmas.GroupCohomology.CarryCocycleZMod
import Canon.Lemmas.KazhdanWenzl.PowerEquivalence
import Canon.Lemmas.KazhdanWenzl.PowerMatch
import Canon.Lemmas.KazhdanWenzl.ThetaMatch
import Canon.Lemmas.KazhdanWenzl.TwistMatch
import Canon.Lemmas.KazhdanWenzl.TwistPower
import Canon.Lemmas.TensorCat.TwistRigid

/-!
# Equal Hecke maps give a tensor equivalence with a twist by a carry cocycle

Let `C` and `C'` be semisimple multitensor categories over a field `k` with objects `X` and
`X'`, and let `t` be a scalar with `t ≠ 0` and `1 + t ≠ 0`. Suppose that the Hecke algebras
`H_m(t)` map onto the endomorphism algebras of the tensor powers of `X` and of `X'` by
`T_i ↦ t - (1 + t) e_i`, for endomorphisms `e` of `X ⊗ X` and `e'` of `X' ⊗ X'` placed on two
neighbouring factors, with the same kernels; that the unit objects are retracts of the `n`-th
tensor powers, with the two idempotents the images of one element of `H_n(t)`; that tensor
powers with exponents not congruent modulo `n` have no nonzero morphisms between them; and that
every simple object is a retract of a tensor power.

* `KazhdanWenzl.isTensorEquivalent_of_hecke`: if moreover one element `b` of `H_(n+1)(t)`
  carries `X ⊗ ν` to `θ (ν ⊗ X)` and `X' ⊗ μ` to `θ (μ ⊗ X')` with the same scalar `θ ≠ 0`, the
  categories are tensor equivalent.
* `KazhdanWenzl.exists_isTensorEquivalent_carryTwist_of_hecke`: if `C'` is graded by the cyclic
  group of order `n` with `X'` of the degree of the generator, then `C` is tensor equivalent to
  the twist of `C'` by the carry cocycle of an `n`-th root of unity.

No condition on `t` beyond `t ≠ 0`, `1 + t ≠ 0` is used, and nothing is asked of the kernels
except that they agree; for a generic parameter, where the kernels are given by the Specht
modules, these are `KazhdanWenzl.HeckeDatum.isTensorEquivalent` and
`KazhdanWenzl.HeckeDatum.exists_isTensorEquivalent_carryTwist`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w v u v' u'

variable {k : Type w} [Field k] {n : ℕ}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']

/-- **Equal Hecke maps and equal scalars give a tensor equivalence.** Two semisimple multitensor
categories with objects `X`, `X'` on whose tensor powers the Hecke algebras `H_m(t)`,
`1 + t ≠ 0`, act through `e`, `e'` onto the endomorphism algebras with the same kernels, with
retractions `ν`, `ν'` and `μ`, `μ'` of the `n`-th powers (`n ≥ 1`) onto the unit objects whose
idempotents are the images of one element `z`, with no nonzero morphisms between tensor powers
with exponents not congruent modulo `n`, every simple object a retract of a tensor power, and
with `(X ⊗ ν) ≫ φ b = θ (ν ⊗ X)`, `(X' ⊗ μ) ≫ φ' b = θ (μ ⊗ X')` for one element `b` and one
scalar `θ ≠ 0`, are tensor equivalent. -/
theorem isTensorEquivalent_of_hecke [IsMultitensor k C] [IsSemisimple C] [IsMultitensor k C']
    [IsSemisimple C'] {X : C} {X' : C'} {t : k} (ht : 1 + t ≠ 0) (hn : 0 < n)
    {e : X ⊗ X ⟶ X ⊗ X} {e' : X' ⊗ X' ⟶ X' ⊗ X'}
    (φ : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X m))
    (φ' : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X' m))
    (hφ : ∀ m, Function.Surjective (φ m)) (hφ' : ∀ m, Function.Surjective (φ' m))
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X m) - (1 + t) • ePlace e m i)
    (hT' : ∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X' m) - (1 + t) • ePlace e' m i)
    (hker : ∀ m x, φ m x = 0 ↔ φ' m x = 0)
    {ν : 𝟙_ C ⟶ lpow X n} {ν' : lpow X n ⟶ 𝟙_ C} {μ : 𝟙_ C' ⟶ lpow X' n}
    {μ' : lpow X' n ⟶ 𝟙_ C'} (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (z : HeckeAlgebraB k (t - 1) t n) (hz : ν' ≫ ν = φ n z) (hz' : μ' ≫ μ = φ' n z)
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    (hret : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m)))
    (hret' : ∀ S : C', Simple S → ∃ m, Nonempty (Retract S (lpow X' m)))
    (b : HeckeAlgebraB k (t - 1) t (n + 1)) {θ : k} (hθ : θ ≠ 0)
    (hb : shiftL (b := 0) (b' := n) ν ≫ φ (n + 1) b = θ • ν ▷ X)
    (hb' : shiftL (b := 0) (b' := n) μ ≫ φ' (n + 1) b = θ • μ ▷ X') :
    IsTensorEquivalent k C C' := by
  obtain ⟨Φ, -, -, -⟩ := exists_powerIso_of_hecke (e := e) (e' := e') ht hn φ φ' hφ hφ' hT hT'
    hker hν hμ hzero hzero' z hz hz' b hθ hb hb'
  exact Φ.isTensorEquivalent hret hret'

/-- **Equal Hecke maps give a tensor equivalence with a twist by a carry cocycle.** Let `C` and
`C'` be semisimple multitensor categories with objects `X`, `X'` on whose tensor powers the
Hecke algebras `H_m(t)`, `t ≠ 0` and `1 + t ≠ 0`, act through `e`, `e'` onto the endomorphism
algebras with the same kernels, with retractions of the `n`-th powers onto the unit objects
whose idempotents are the images of one element `z`, with no nonzero morphisms between tensor
powers with exponents not congruent modulo `n`, and every simple object a retract of a tensor
power. Let `X` be nonzero and `C'` graded by the cyclic group of order `n`, with `X'`
homogeneous of the degree of the generator. Then `C` is tensor equivalent to the twist of `C'`
by the carry cocycle of an `n`-th root of unity. -/
theorem exists_isTensorEquivalent_carryTwist_of_hecke [NeZero n] [IsMultitensor k C]
    [IsSemisimple C] [IsMultitensor k C'] [IsSemisimple C'] {X : C} {X' : C'} {t : k}
    (ht : 1 + t ≠ 0) (ht0 : t ≠ 0) {e : X ⊗ X ⟶ X ⊗ X} {e' : X' ⊗ X' ⟶ X' ⊗ X'}
    (φ : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X m))
    (φ' : ∀ m, HeckeAlgebraB k (t - 1) t m →ₐ[k] End (lpow X' m))
    (hφ : ∀ m, Function.Surjective (φ m)) (hφ' : ∀ m, Function.Surjective (φ' m))
    (hT : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X m) - (1 + t) • ePlace e m i)
    (hT' : ∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X' m) - (1 + t) • ePlace e' m i)
    (hker : ∀ m x, φ m x = 0 ↔ φ' m x = 0)
    {ν : 𝟙_ C ⟶ lpow X n} {ν' : lpow X n ⟶ 𝟙_ C} {μ : 𝟙_ C' ⟶ lpow X' n}
    {μ' : lpow X' n ⟶ 𝟙_ C'} (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (z : HeckeAlgebraB k (t - 1) t n) (hz : ν' ≫ ν = φ n z) (hz' : μ' ≫ μ = φ' n z)
    (hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0)
    (hzero' : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X' m ⟶ lpow X' m', f = 0)
    (hret : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m)))
    (hret' : ∀ S : C', Simple S → ∃ m, Nonempty (Retract S (lpow X' m)))
    (hX : 𝟙 (lpow X 1) ≠ 0)
    (γ : Grading (Multiplicative (ZMod n)) C') (hX' : γ.component (Multiplicative.ofAdd 1) X') :
    ∃ (ζ : kˣ) (hζ : ζ ^ n = 1),
      IsTensorEquivalent k C
        (γ.Twist (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)).1 := by
  obtain ⟨b, θ, θ', hθ, hθ', hpow, hb, hb'⟩ := exists_theta_of_hecke ht ht0 φ φ' hφ hφ' hT hT'
    hker hν hμ z hz hz' hX
  have hζ : Units.mk0 (θ' / θ) (div_ne_zero hθ' hθ) ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow, hpow,
      div_self (pow_ne_zero n hθ')]
  refine ⟨Units.mk0 (θ' / θ) (div_ne_zero hθ' hθ), hζ, ?_⟩
  have hωc : IsMulCocycle₃B (carryCocycle₃ n (Units.mk0 (θ' / θ) (div_ne_zero hθ' hθ))) :=
    isMulCocycle₃_carryCocycle₃ hζ
  -- the Hecke maps of `X'` in the twist
  have hT'' : ∀ (m : ℕ) (i : Fin (m - 1)), φ' m (HeckeAlgebraB.T (t - 1) t i) =
      t • 𝟙 (lpow X' m) - (1 + t) • @ePlace C' _ (γ.twistMonoidal _ hωc) _ X' e' m i := by
    intro m i
    rw [ePlace_twist γ _ hωc hX' e' m i]
    exact hT' m i
  have hb'' : @shiftL C' _ (γ.twistMonoidal _ hωc) X' 0 n μ ≫ φ' (n + 1) b = θ • μ ▷ X' := by
    rw [shiftL_twist_zero γ _ hωc hX' n μ, Linear.smul_comp, hb', smul_smul,
      prod_carryCocycle₃_pow hζ, Units.val_inv_eq_inv_val, Units.val_mk0, inv_div,
      div_mul_cancel₀ θ hθ']
  have : IsMultitensor k (γ.Twist _ hωc).1 := Grading.Twist.isMultitensor γ _ _
  have : IsSemisimple (γ.Twist _ hωc).1 := Grading.Twist.isSemisimple γ _ _
  exact isTensorEquivalent_of_hecke (C' := (γ.Twist _ hωc).1) (X' := X') (e' := e') ht
    (Nat.pos_of_ne_zero (NeZero.ne n)) φ φ' hφ hφ' hT hT'' hker hν hμ z hz hz' hzero hzero' hret
    hret' b hθ hb hb''

end KazhdanWenzl
