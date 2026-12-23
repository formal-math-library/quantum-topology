import Canon.Lemmas.KazhdanWenzl.HeckeDatum
import Canon.Lemmas.KazhdanWenzl.HeckePlace
import Canon.Lemmas.KazhdanWenzl.ThetaPower

/-!
# The scalars of Hecke data with the same parameter

Let `X` and `X'` be objects of two linear monoidal categories with Hecke data `(n, q, θ)` and
`(n, q, θ')` (`KazhdanWenzl.HeckeDatum`), for the same label and the same element of the Hecke
algebra on `n + 1` strands.

* `KazhdanWenzl.HeckeDatum.pow_eq`: the scalars have the same `n`-th power. With
  `KazhdanWenzl.HeckeDatum.exists_isTensorEquivalent_carryTwist` the two categories are then
  tensor equivalent up to a twist by a carry cocycle.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.Seminormal

universe w v u v' u'

namespace HeckeDatum

variable {k : Type w} [Field k] {q : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']

/-- **The scalars of Hecke data have the same `n`-th power.** If objects `X` and `X'` of two
linear monoidal categories have Hecke data `(n, q, θ)` and `(n, q, θ')`, for the same label and
the same element of the Hecke algebra on `n + 1` strands, and the unit object of the second
category is not zero, then `θ ^ n = θ' ^ n`. -/
theorem pow_eq {X : C} {X' : C'} {hgen : IsGeneric q} {n : ℕ} {c : YDn n n}
    {b : HeckeAlgebraB k (q - 1) q (n + 1)} {θ θ' : k} (h : HeckeDatum hgen n c b θ X)
    (h' : HeckeDatum hgen n c b θ' X') (h1 : 𝟙 (𝟙_ C') ≠ 0) : θ ^ n = θ' ^ n := by
  obtain ⟨e, φ, ν, ν', -, hT, hker, -, hz, hb⟩ := h.exists_hom
  obtain ⟨e', φ', μ, μ', -, hT', hker', hμ, hz', hb'⟩ := h'.exists_hom
  obtain ⟨z, hz1, hz0⟩ := exists_smul_eq hgen c
  exact theta_pow_eq (fun m => HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m))
    (fun m => HeckeAlgebraB.shiftOne (q - 1) q m) φ φ'
    (fun x hx => (hker' _ x).mpr ((hker _ x).mp hx))
    (hom_incl_of_ePlace φ hT) (hom_shiftOne_of_ePlace φ hT)
    (hom_incl_of_ePlace φ' hT') (hom_shiftOne_of_ePlace φ' hT')
    hμ h1 (hz z hz1 hz0) (hz' z hz1 hz0) hb hb'

end HeckeDatum

end KazhdanWenzl
