/-
The idempotented quantum group of `gl_1`.
-/
import Canon.QuantumGroup.GlDatum
import Canon.QuantumGroup.Idempotented

/-!
# The idempotented quantum group of `gl_1`

`gl_1` has no roots, so `U̇_q(gl_1)` is the scalars at each weight and nothing between different
weights.

* `FoamCat.OneUpright.coeff`: the scalar of an element.
* `FoamCat.OneUpright.coeff_one`, `FoamCat.OneUpright.coeff_comp`: it respects unit and product.
* `FoamCat.OneUpright.eq_zero_of_ne`: between different weights every element is zero.
-/

namespace FoamCat.OneUpright

open QuantumGroup UdotOver

/-- The morphisms of `U̇_q(gl_1)`. -/
abbrev H (lam mu : Fin 1 → ℤ) : Type _ :=
  Udot.Hom (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot lam mu

/-- There are no relations for `gl_1`. -/
theorem relIdeal_eq_bot (lam : Fin 1 → ℤ) :
    relIdeal (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot (RatFunc ℚ)
      Udot.indeterminate lam = ⊥ := by
  rw [relIdeal, Submodule.span_eq_bot]
  rintro x ((((⟨i, -⟩ | ⟨i, -⟩) | ⟨-, i, -⟩) | h))
  · exact i.elim0
  · exact i.elim0
  · exact i.elim0
  · exact absurd (fun i => i.elim0) h

/-- The class map is bijective. -/
theorem mkFrom_bijective (lam : Fin 1 → ℤ) : Function.Bijective
    ((mkFrom (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot (RatFunc ℚ)
      Udot.indeterminate lam).restrictScalars (RatFunc ℚ)) :=
  ⟨fun a b h => by
    have h' := (Submodule.Quotient.eq _).1 h
    rwa [relIdeal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h',
  Submodule.Quotient.mk_surjective _⟩

/-- The scalar of an element of `U̇ 1_λ`. -/
noncomputable def coeffFrom (lam : Fin 1 → ℤ) :
    From (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot (RatFunc ℚ)
      Udot.indeterminate lam →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (FreeAlgebra.algebraMapInv (R := RatFunc ℚ) (X := ℤˣ × Fin (1 - 1))).toLinearMap ∘ₗ
    (LinearEquiv.ofBijective _ (mkFrom_bijective lam)).symm.toLinearMap

/-- The scalar of the class of an element of the free algebra. -/
theorem coeffFrom_mkFrom (lam : Fin 1 → ℤ) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (1 - 1))) :
    coeffFrom lam (mkFrom _ _ _ _ _ lam a) = FreeAlgebra.algebraMapInv a :=
  congrArg (FreeAlgebra.algebraMapInv (R := RatFunc ℚ) (X := ℤˣ × Fin (1 - 1)))
    ((LinearEquiv.ofBijective _ (mkFrom_bijective lam)).symm_apply_apply a)

/-- The scalar of an element. -/
noncomputable def coeff (lam mu : Fin 1 → ℤ) : H lam mu →ₗ[RatFunc ℚ] RatFunc ℚ where
  toFun x := coeffFrom lam x.1
  map_add' x y := map_add (coeffFrom lam) x.1 y.1
  map_smul' c x := map_smul (coeffFrom lam) c x.1

/-- The idempotent has scalar one. -/
theorem coeff_one (lam : Fin 1 → ℤ) :
    coeff lam lam (one (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot
      (RatFunc ℚ) Udot.indeterminate lam) = 1 :=
  (coeffFrom_mkFrom lam 1).trans (map_one _)

/-- The scalar of a product is the product of the scalars. -/
theorem coeff_comp (lam mu nu : Fin 1 → ℤ) (x : H mu nu) (y : H lam mu) :
    coeff lam nu (comp (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot
      (RatFunc ℚ) Udot.indeterminate lam mu nu x y) = coeff mu nu x * coeff lam mu y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  change coeffFrom lam (mulFrom _ _ _ _ _ lam mu y hy x) = coeffFrom mu x * coeffFrom lam y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change coeffFrom lam (mkFrom _ _ _ _ _ lam (a * b)) =
    coeffFrom mu (mkFrom _ _ _ _ _ mu a) * coeffFrom lam (mkFrom _ _ _ _ _ lam b)
  simp only [coeffFrom_mkFrom, map_mul]

/-- Between different weights there is nothing. -/
theorem eq_zero_of_ne {lam mu : Fin 1 → ℤ} (h : lam ≠ mu) (x : H lam mu) : x = 0 := by
  obtain ⟨x, hx⟩ := x
  apply Subtype.ext
  have hb : homSubmodule (glCartan 1) (ReductiveDatum.gl 1).root (ReductiveDatum.gl 1).coroot
      (RatFunc ℚ) Udot.indeterminate lam mu = ⊥ := by
    rw [homSubmodule, Submodule.span_eq_bot]
    rintro y ⟨v, hv, -⟩
    cases v with
    | nil => exact absurd (by simpa [wt] using hv) h
    | cons s v => exact s.2.elim0
  rw [hb, Submodule.mem_bot] at hx
  exact hx

end FoamCat.OneUpright
