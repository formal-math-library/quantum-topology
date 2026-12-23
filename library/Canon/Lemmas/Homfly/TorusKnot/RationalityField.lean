/-
The invariants of a torus knot as elements of `ℚ(q^(1/2), λ^(1/2))`.
-/
import Canon.Homfly.TorusKnotFraction
import Canon.Lemmas.Homfly.TorusKnot.Rationality

/-!
# The invariants in the field `ℚ(q^(1/2), λ^(1/2))`

The fraction of `Homfly.TorusKnot.exists_fraction_colouredTorusKnot`, with its variables
interchanged, is the element of the field; the same fraction shows that it is regular at `λ = q²`.

## Main results

* `Homfly.TorusKnot.exists_element_colouredTorusKnot`: the element and its uniqueness.
-/

noncomputable section

namespace Homfly.TorusKnot

open MvPolynomial

/-- The exchange of the two variables, as an evaluation point. -/
theorem aeval_rename_swap {A : Type*} [CommSemiring A] [Algebra ℚ A] (x y : A)
    (p : MvPolynomial (Fin 2) ℚ) :
    aeval ![x, y] (rename ![(1 : Fin 2), 0] p) = aeval ![y, x] p := by
  rw [aeval_rename]
  congr 1
  refine algHom_ext fun i => ?_
  fin_cases i <;> simp

/-- Every invariant is one element of the field, regular at `λ = q²`. -/
theorem exists_element_colouredTorusKnot {P : ℕ} (Q : ℕ) (hP : 0 < P)
    (hΦ : ∀ (l : ℂˣ) (L : List ℕ+), twistedDimension ((Q : ℂ) / P) l
      (L.map fun w : ℕ+ => SymmetricFunction.powerSum ℚ (w : ℕ)).prod =
        evalStar l (framedProduct ((Q : ℂ) / P) (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))))
    (R : YoungDiagram) :
    ∃ f : AQField, IsExpansionFamily f (fun l => colouredTorusKnot P Q l R) ∧
      IsRegularAtRank 2 f ∧
        ∀ f', IsExpansionFamily f' (fun l => colouredTorusKnot P Q l R) → f' = f := by
  obtain ⟨num, den, hreg, hW, huniq⟩ := exists_fraction_colouredTorusKnot Q hP hΦ R
  set σ : Fin 2 → Fin 2 := ![1, 0] with hσ
  have hsw : ∀ p : MvPolynomial (Fin 2) ℚ, rename σ (rename σ p) = p := fun p => by
    rw [rename_rename, show σ ∘ σ = id from funext fun i => by fin_cases i <;> rfl, rename_id,
      AlgHom.id_apply]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) AQField) :=
    IsFractionRing.injective _ _
  have hden : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (rename σ den) ≠ 0 := fun h => by
    apply hreg
    rw [← hsw den, (map_eq_zero_iff _ hinj).1 h, map_zero, map_zero]
  refine ⟨algebraMap _ _ (rename σ num) / algebraMap _ _ (rename σ den),
    ⟨rename σ num, rename σ den, div_mul_cancel₀ _ hden, fun l => ?_⟩,
    ⟨rename σ num, rename σ den, ?_, div_mul_cancel₀ _ hden⟩, ?_⟩
  · simpa only [fieldPoint, hσ, aeval_rename_swap] using hW l
  · simpa only [hσ, aeval_rename_swap] using hreg
  rintro f' ⟨num', den', hf', hW'⟩
  have hk := huniq (rename σ num') (rename σ den') fun l => by
    simpa only [fieldPoint, hσ, aeval_rename_swap] using (hW' l).2
  have hk' := congrArg (fun p => algebraMap (MvPolynomial (Fin 2) ℚ) AQField (rename σ p)) hk
  simp only [map_mul, hsw] at hk'
  rw [eq_div_iff hden]
  have hd' : algebraMap (MvPolynomial (Fin 2) ℚ) AQField den' ≠ 0 := fun h =>
    (hW' 1).1 (by rw [(map_eq_zero_iff _ hinj).1 h, map_zero])
  refine mul_right_cancel₀ hd' ?_
  rw [← hk', ← hf']
  ring

end Homfly.TorusKnot
