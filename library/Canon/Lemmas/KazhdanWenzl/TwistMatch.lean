/-
The Hecke data of a homogeneous object in a twist by a 3-cocycle.
-/
import Canon.Lemmas.GroupCohomology.CarryCocycleZMod
import Canon.Lemmas.KazhdanWenzl.HeckeDatum
import Canon.Lemmas.KazhdanWenzl.TwistPower
import Canon.Lemmas.TensorCat.TwistRigid

/-!
# Hecke data in a twist by a 3-cocycle

Let `X` be a homogeneous object of degree `g` of a graded linear monoidal category `C` with
Hecke data `(n, q, θ)` (`KazhdanWenzl.HeckeDatum`). The twist of `C` by a 3-cocycle `ω` has the
same tensor powers of `X`, the same endomorphism algebras and placed endomorphisms, and the
morphism `X ⊗ ν` of the twist is that of `C` divided by `∏ j < n, ω g (g ^ j) g`. So in the twist
`X` has the Hecke data `(n, q, θ')` with `θ'` the quotient of `θ` by this product. For the
grading by the cyclic group of order `n` and `X` of the degree of the generator, the product
takes every `n`-th root of unity as a value, on the carry cocycles; hence two categories with
Hecke data `(n, q, θ)` and `(n, q, θ')` with `θ' ^ n = θ ^ n` are tensor equivalent up to a
twist by a carry cocycle.

* `KazhdanWenzl.ePlace_twist`: the placed endomorphisms are the same in the twist.
* `KazhdanWenzl.HeckeDatum.twist`: the Hecke data of `X` in the twist.
* `KazhdanWenzl.HeckeDatum.exists_isTensorEquivalent_carryTwist`: the tensor equivalence with
  a twist by a carry cocycle.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat groupCohomology HeckeAlgebraB.Seminormal

universe w w' v u v' u'

section Place

variable {k : Type w} [CommRing k] {G : Type w'} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)

/-- For a homogeneous object `X`, an endomorphism of `X ⊗ X` placed on two neighbouring factors
of a tensor power of `X` is the same endomorphism in the twist. -/
theorem ePlace_twist {X : C} {g : G} (hX : γ.component g X) (e : X ⊗ X ⟶ X ⊗ X) :
    ∀ m i : ℕ, @ePlace C _ (γ.twistMonoidal ω hω) _ X e m i = ePlace e m i
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, i => by
    have ih := ePlace_twist hX e (m + 1) i
    have h1 : @ePlace C _ (γ.twistMonoidal ω hω) _ X e (m + 2) i =
        if i = m then @lastTwo C _ (γ.twistMonoidal ω hω) X e (lpow X m)
        else @ePlace C _ (γ.twistMonoidal ω hω) _ X e (m + 1) i ▷ X := rfl
    have h2 : ePlace e (m + 2) i =
        if i = m then lastTwo e (lpow X m) else ePlace e (m + 1) i ▷ X := rfl
    rw [h1, h2, lastTwo_twist γ ω hω hX e (lpow X m), ih]

end Place

namespace HeckeDatum

variable {k : Type w} [Field k] {q : k} {hgen : IsGeneric q} {n : ℕ} {c : YDn n n}
  {b : HeckeAlgebraB k (q - 1) q (n + 1)}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']

/-- **Hecke data in a twist.** A homogeneous object `X` of degree `g` with Hecke data
`(n, q, θ)` has, in the twist by a 3-cocycle `ω`, the Hecke data `(n, q, θ')` with
`θ' = (∏ j < n, ω g (g ^ j) g)⁻¹ θ`. -/
theorem twist {G : Type w'} [Group G] [DecidableEq G] (γ : Grading G C) (ω : G → G → G → kˣ)
    (hω : IsMulCocycle₃B ω) {X : C} {g : G} (hX : γ.component g X) {θ : k}
    (h : HeckeDatum hgen n c b θ X) :
    HeckeDatum hgen n c b ((((∏ j ∈ Finset.range n, ω g (g ^ j) g)⁻¹ : kˣ) : k) * θ)
      (C := (γ.Twist ω hω).1) X := by
  obtain ⟨e, φ, ν, ν', hφ, hT, hker, hν, hz, hb⟩ := h.exists_hom
  have hT' : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (HeckeAlgebraB.T (q - 1) q i) =
      q • 𝟙 (lpow X m) - (1 + q) • @ePlace C _ (γ.twistMonoidal ω hω) _ X e m i := by
    intro m i
    rw [ePlace_twist γ ω hω hX e m i]
    exact hT m i
  have hb' : @shiftL C _ (γ.twistMonoidal ω hω) X 0 n ν ≫ φ (n + 1) b =
      ((((∏ j ∈ Finset.range n, ω g (g ^ j) g)⁻¹ : kˣ) : k) * θ) • ν ▷ X := by
    rw [shiftL_twist_zero γ ω hω hX n ν, Linear.smul_comp, hb, smul_smul]
  exact ⟨⟨e, φ, ν, ν', hφ, hT', hker, hν, hz, hb'⟩, h.hom_eq_zero, h.retract⟩

/-- **Tensor equivalence with a twist by a carry cocycle.** Let `C` and `C'` be semisimple
multitensor categories with objects `X` and `X'` that have Hecke data `(n, q, θ)` and
`(n, q, θ')` with `θ ≠ 0` and `θ' ^ n = θ ^ n`, and let `C'` be graded by the cyclic group of
order `n`, with `X'` homogeneous of the degree of the generator. Then `C` is tensor equivalent
to the twist of `C'` by the carry cocycle of the `n`-th root of unity `θ' / θ`. -/
theorem exists_isTensorEquivalent_carryTwist [NeZero n] [IsMultitensor k C] [IsSemisimple C]
    [IsMultitensor k C'] [IsSemisimple C'] {X : C} {X' : C'} {θ θ' : k} (hθ : θ ≠ 0)
    (hθ' : θ' ^ n = θ ^ n) (h : HeckeDatum hgen n c b θ X) (h' : HeckeDatum hgen n c b θ' X')
    (γ : Grading (Multiplicative (ZMod n)) C') (hX' : γ.component (Multiplicative.ofAdd 1) X') :
    ∃ (ζ : kˣ) (hζ : ζ ^ n = 1),
      IsTensorEquivalent k C (γ.Twist (carryCocycle₃ n ζ) (isMulCocycle₃_carryCocycle₃ hζ)).1 := by
  have hθ'0 : θ' ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hθ'
    exact pow_ne_zero n hθ hθ'.symm
  have hζ : Units.mk0 (θ' / θ) (div_ne_zero hθ'0 hθ) ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow, hθ',
      div_self (pow_ne_zero n hθ)]
  refine ⟨Units.mk0 (θ' / θ) (div_ne_zero hθ'0 hθ), hζ, ?_⟩
  have h'' := h'.twist γ _ (isMulCocycle₃_carryCocycle₃ hζ) hX'
  rw [prod_carryCocycle₃_pow hζ, Units.val_inv_eq_inv_val, Units.val_mk0, inv_div,
    div_mul_cancel₀ θ hθ'0] at h''
  have : IsMultitensor k (γ.Twist (carryCocycle₃ n (Units.mk0 (θ' / θ) (div_ne_zero hθ'0 hθ)))
      (isMulCocycle₃_carryCocycle₃ hζ)).1 := Grading.Twist.isMultitensor γ _ _
  have : IsSemisimple (γ.Twist (carryCocycle₃ n (Units.mk0 (θ' / θ) (div_ne_zero hθ'0 hθ)))
      (isMulCocycle₃_carryCocycle₃ hζ)).1 := Grading.Twist.isSemisimple γ _ _
  exact HeckeDatum.isTensorEquivalent (Nat.pos_of_ne_zero (NeZero.ne n)) hθ h h''

end HeckeDatum

end KazhdanWenzl
