/-
The relations of foams hold for all values of the two variables.
-/
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.Bicategory.PresentedPathCoefficients
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Specialising the variables of the evaluation

All factors of the evaluation of foams with the variables `X` and `-X` are polynomials in `X` with
integral coefficients, divided by powers of `2X`. So a combination of foams that evaluates to zero
for these variables does so for all variables `x` and `-x` of a field in which `2x` is not zero.

* `FoamCat.Sl2.Colouring.pieceValue_mem_range`: the factors of the elementary foams.
* `FoamCat.Sl2.Colouring.evaluation_specialise`: the specialisation.
-/

open Polynomial

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ}

section Range

variable {A K K' : Type*} [CommRing A] [Field K] [Field K'] {φ : A →+* K} {ψ : A →+* K'}
  {w : Bool → A} {x : Bool → K} {y : Bool → K'}

/-- Inverses of units. -/
theorem inv_mem_range {a : A} (ha : IsUnit a) : ((φ a)⁻¹, (ψ a)⁻¹) ∈ (φ.prod ψ).range := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨((u⁻¹ : Aˣ) : A), Prod.ext (map_units_inv φ u) (map_units_inv ψ u)⟩

/-- The coefficients of one list. -/
theorem single_mem_range {a : K} {b : K'} (h : (a, b) ∈ (φ.prod ψ).range)
    (s t : List (Colouring m)) :
    (Finsupp.single s a t, Finsupp.single s b t) ∈ (φ.prod ψ).range := by
  classical
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact h
  · exact zero_mem _

/-- The coefficients of a sum over the two pigments. -/
theorem sum_mem_range {f : Bool → (List (Colouring m) →₀ K)} {g : Bool → (List (Colouring m) →₀ K')}
    {t : List (Colouring m)} (h : ∀ p, (f p t, g p t) ∈ (φ.prod ψ).range) :
    ((∑ p, f p) t, (∑ p, g p) t) ∈ (φ.prod ψ).range := by
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, prod_mk_sum]
  exact sum_mem fun p _ => h p

/-- The factors of the elementary foams come from one ring if the variables do and the inverse of
their difference does. -/
theorem pieceValue_mem_range (hx : ∀ p, φ (w p) = x p) (hy : ∀ p, ψ (w p) = y p)
    (hw : IsUnit (w true - w false)) ⦃lo hi : List (Rung m)⦄ (g : Piece m lo hi)
    (s t : List (Colouring m)) :
    (pieceValue x g s t, pieceValue y g s t) ∈ (φ.prod ψ).range := by
  have hv (p : Bool) : (x p, y p) ∈ (φ.prod ψ).range := ⟨w p, Prod.ext (hx p) (hy p)⟩
  have ha (a : Step m) (p q : Bool) : (across x a p q, across y a p q) ∈ (φ.prod ψ).range :=
    ⟨((a.1 : ℤ) : A) * (w q - w p), Prod.ext (by simp [across, hx]) (by simp [across, hy])⟩
  have hi (a : Step m) (p q : Bool) (hpq : p ≠ q) :
      ((across x a p q)⁻¹, (across y a p q)⁻¹) ∈ (φ.prod ψ).range := by
    have hu : IsUnit (((a.1 : ℤ) : A) * (w q - w p)) := by
      refine (a.1.isUnit.map (Int.castRingHom A)).mul ?_
      cases p <;> cases q
      · exact absurd rfl hpq
      · exact hw
      · rw [← neg_sub]
        exact hw.neg
      · exact absurd rfl hpq
    have := inv_mem_range (φ := φ) (ψ := ψ) hu
    simpa [across, hx, hy] using this
  unfold pieceValue
  split
  · exact single_mem_range (pow_mem (hv false) 2) _ _
  · exact single_mem_range (hv _) _ _
  · refine sum_mem_range fun p => ?_
    split_ifs
    · exact single_mem_range (hv p) _ _
    · exact zero_mem _
  · refine sum_mem_range fun p => ?_
    split_ifs
    · exact single_mem_range (ha _ _ _) _ _
    · exact single_mem_range (one_mem _) _ _
    · exact zero_mem _
  · refine sum_mem_range fun p => ?_
    split_ifs
    · exact single_mem_range (hi _ _ _ (Bool.not_ne_self p)) _ _
    · exact single_mem_range (one_mem _) _ _
    · exact zero_mem _
  · exact sum_mem_range fun p => single_mem_range (one_mem _) _ _
  · refine sum_mem_range fun p => ?_
    split_ifs
    · exact single_mem_range (neg_mem (hi _ _ _ (Bool.not_ne_self p).symm)) _ _
    · exact zero_mem _
  · refine sum_mem_range fun p => sum_mem_range fun q => ?_
    split_ifs
    · exact single_mem_range (ha _ _ _) _ _
    · exact single_mem_range (one_mem _) _ _
    · exact zero_mem _
  · exact zero_mem _

end Range

/-- **Specialising the variables.** A combination of foams that evaluates to zero for the variables
`X` and `-X` does so for any two different variables with sum zero. -/
theorem evaluation_specialise {K : Type*} [Field K] {x : Bool → K} (hx : x false ≠ x true)
    (h0 : x false + x true = 0) {c : Cell m} {s : List (Colouring m)}
    (h : evaluation genericVar c (Finsupp.single s 1) = 0) :
    evaluation x c (Finsupp.single s 1) = 0 := by
  -- the factors are the images of elements of `ℤ[X, 1 / (2X)]`
  let g₁ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))
  let g₂ : ℤ[X] →+* K := eval₂RingHom (Int.castRingHom K) (x true)
  have hg₁ : Function.Injective g₁ :=
    (RatFunc.algebraMap_injective ℚ).comp (map_injective _ Int.cast_injective)
  have h2 : g₂ (2 * X) ≠ 0 := by
    refine fun h' => hx ?_
    simp only [g₂, coe_eval₂RingHom, eval₂_mul, eval₂_ofNat, eval₂_X] at h'
    linear_combination h0 - h'
  have h1 : g₁ (2 * X) ≠ 0 := (map_ne_zero_iff g₁ hg₁).2 (mul_ne_zero two_ne_zero X_ne_zero)
  let ι : ℤ[X] →+* Localization.Away (2 * X : ℤ[X]) := algebraMap _ _
  let φ := IsLocalization.Away.lift (S := Localization.Away (2 * X : ℤ[X])) _ h1.isUnit
  let ψ := IsLocalization.Away.lift (S := Localization.Away (2 * X : ℤ[X])) _ h2.isUnit
  have hφ (P : ℤ[X]) : φ (ι P) = g₁ P := IsLocalization.Away.lift_eq _ h1.isUnit P
  have hψ (P : ℤ[X]) : ψ (ι P) = g₂ P := IsLocalization.Away.lift_eq _ h2.isUnit P
  have hloc := pieceValue_mem_range (m := m) (φ := φ) (ψ := ψ) (x := genericVar) (y := x)
    (w := fun p => ι (if p then X else -X)) (fun p => ?_) (fun p => ?_) ?_
  · ext t
    obtain ⟨a, ha⟩ := pathOp_mem_range φ ψ (fun g : Gen m => hloc g.1.2.2.2) c
      (single_mem_range (one_mem _) s) t
    have h₁ : φ a = 0 := (congrArg Prod.fst ha).trans (DFunLike.congr_fun h t)
    have h₂ : ψ a = evaluation x c (Finsupp.single s 1) t := congrArg Prod.snd ha
    obtain ⟨n, P, hP⟩ := IsLocalization.Away.surj (2 * X : ℤ[X]) a
    have h₃ : P = 0 := (map_eq_zero_iff g₁ hg₁).1 (by rw [← hφ, ← hP, map_mul, h₁, zero_mul])
    have h₄ := congrArg ψ hP
    rw [h₃, map_zero, map_zero, map_mul, map_pow, h₂, mul_eq_zero] at h₄
    exact h₄.resolve_right (pow_ne_zero n ((hψ _).trans_ne h2))
  · rw [hφ]
    cases p <;> simp [g₁, genericVar]
  · rw [hψ]
    cases p <;> simp [g₂, eq_neg_of_add_eq_zero_left h0]
  · have e : ι X - ι (-X) = ι (2 * X) := (map_sub ι _ _).symm.trans (congrArg ι (by ring))
    exact (congrArg IsUnit e).mpr (IsLocalization.Away.algebraMap_isUnit _)

end FoamCat.Sl2.Colouring
