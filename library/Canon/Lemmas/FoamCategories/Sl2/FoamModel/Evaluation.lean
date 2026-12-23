/-
The evaluation of foams with the parameter free.
-/
import Canon.Lemmas.FoamCategories.Sl2.ClosedFaithful
import Canon.Lemmas.FoamCategories.Sl2.Decorations
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Kills
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The evaluation is faithful on closed webs

In the model with the variables `X` and `-X` of a field of rational functions the parameter acts as
`X ^ 2`, so the powers of the parameter are independent as foams. When the endomorphisms of the
empty ladder over zeros and twos are polynomials in the parameter, the model separates the foams
between closed ladders.

* `FoamCat.Sl2.Colouring.aeval_param_mem_foamIdeal_iff`: polynomials in the parameter.
* `FoamCat.Sl2.Colouring.mem_foamIdeal_of_evaluation`: faithfulness on closed
  ladders.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory Polynomial

variable {m : ℕ}

/-- The square of the variable satisfies no polynomial equation with integral coefficients. -/
theorem eq_zero_of_eval₂_genericVar {f : ℤ[X]}
    (h : f.eval₂ (Int.castRingHom (RatFunc ℚ)) (genericVar false ^ 2) = 0) : f = 0 := by
  have hX : genericVar false ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2) := by
    simp [genericVar, RatFunc.algebraMap_X]
  have hc : f.eval₂ (Int.castRingHom ℚ[X]) (Polynomial.X ^ 2) =
      (f.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ 2) := by
    rw [Polynomial.comp, eval₂_map]
    exact congrArg (fun φ => eval₂ φ _ f) (RingHom.ext_int _ _)
  have hh := hom_eval₂ f (Int.castRingHom ℚ[X]) (algebraMap ℚ[X] (RatFunc ℚ)) (Polynomial.X ^ 2)
  rw [RingHom.ext_int ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Int.castRingHom ℚ[X]))
    (Int.castRingHom _), ← hX, h, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ), hc,
    comp_eq_zero_iff] at hh
  rcases hh with hh | ⟨-, hh⟩
  · exact (Polynomial.map_eq_zero_iff (Int.castRingHom ℚ).injective_int).1 hh
  · have := congrArg natDegree hh
    simp at this

/-- All labels are those of a colouring. -/
theorem exists_fits (ℓ : Labels m) : ∃ R : Colouring m, fits (some ℓ) R := by
  refine ⟨fun p s => if p then decide (ℓ s = 2) else decide (ℓ s ≠ 0), ?_⟩
  simp only [fits, Option.some.injEq]
  funext s
  refine Fin.ext ?_
  simp only [labels_val, number]
  generalize ℓ s = n
  fin_cases n <;> rfl

variable {K : Type*} [Field K] {x : Bool → K} {B : Option (Labels m)} {R : Colouring m}

/-- The parameter acts as the square of a variable. -/
theorem pathOp_param (hR : fits B R) :
    pathOp ℤ (genOp x) (foamCell B [] .param []) (Finsupp.single [R] 1) =
      x false ^ 2 • Finsupp.single [R] 1 := by
  have hs : IsPath fits rungMove B ([] ++ (Piece.param : Piece m _ _).dom ++ []) [R] :=
    ⟨⟨R, rfl⟩, R, rfl, hR⟩
  rw [pathOp_foamCell _ hs]
  exact labelOp_param (pre := []) (post := []) rfl rfl

/-- Polynomials in the parameter act as their values. -/
theorem pathOp_aeval_param (hR : fits B R) (f : ℤ[X]) :
    pathOp ℤ (genOp x) (aeval (foamCell B [] .param []) f) (Finsupp.single [R] 1) =
      aeval (x false ^ 2) f • Finsupp.single [R] 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, add_smul]
  | monomial n r =>
    have hn : pathOp ℤ (genOp x) (foamCell B [] .param [] ^ n) (Finsupp.single [R] 1) =
        (x false ^ 2) ^ n • Finsupp.single [R] 1 := by
      induction n with
      | zero => simp [pathOp_one]
      | succ n ih =>
        rw [pow_succ', pathOp_mul, LinearMap.comp_apply, pathOp_param hR, map_smul, ih,
          smul_smul, ← pow_succ']
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      LinearMap.smul_apply, hn, smul_assoc]

variable {ℓ : Labels m} (hx : x false ≠ x true) (hs' : x false + x true = 0)
  (ht : ∀ f : ℤ[X], f.eval₂ (Int.castRingHom K) (x false ^ 2) = 0 → f = 0)

include hx hs' ht in
/-- A polynomial in the parameter that is zero as a foam is zero. -/
theorem eq_zero_of_aeval_param_mem {f : ℤ[X]}
    (h : aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] []) : f = 0 := by
  obtain ⟨R, hR⟩ := exists_fits ℓ
  refine ht f ?_
  have e := pathOp_eq_zero_of_mem_ideal_relations hx hs' h
    (Finsupp.single_mem_supported K 1 (show [R] ∈ {s | IsPath fits rungMove (some ℓ) [] s} from
      ⟨⟨R, rfl⟩, R, rfl, hR⟩))
  rwa [pathOp_aeval_param hR, Finsupp.smul_single, Finsupp.single_eq_zero, smul_eq_mul,
    mul_one, aeval_def, algebraMap_int_eq] at e

include hx hs' ht in
/-- A decoration over zeros and twos that the model kills is zero as a foam. -/
theorem mem_foamIdeal_of_bottom (h02 : ∀ j, ℓ j ≠ 1) {c : Cell m}
    (hc : Bottom (some ℓ) c) (hk : ∀ s, IsPath fits rungMove (some ℓ) [] s →
      pathOp ℤ (genOp x) c (Finsupp.single s 1) = 0) :
    c ∈ foamIdeal (some ℓ) [] [] := by
  obtain ⟨f, hf⟩ := hc.exists_polynomial h02
  obtain ⟨R, hR⟩ := exists_fits ℓ
  have hs : IsPath fits rungMove (some ℓ) [] [R] := ⟨⟨R, rfl⟩, R, rfl, hR⟩
  have e := pathOp_eq_zero_of_mem_ideal_relations hx hs' hf
    (Finsupp.single_mem_supported K 1 (show [R] ∈ {s | IsPath fits rungMove (some ℓ) [] s} from hs))
  rw [map_sub, LinearMap.sub_apply, hk _ hs, pathOp_aeval_param hR, zero_sub, neg_eq_zero,
    Finsupp.smul_single, Finsupp.single_eq_zero, smul_eq_mul, mul_one, aeval_def,
    algebraMap_int_eq] at e
  rw [ht f e, map_zero, sub_zero] at hf
  exact hf

include hx hs' ht in
/-- **The evaluation is faithful on closed ladders**, as soon as the endomorphisms of the empty
ladder are decorations. -/
theorem mem_foamIdeal_of_evaluation (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hmono : Monotone ℓ) (hend : ∀ c ∈ foamCells (some ℓ) [] [], Bottom (some ℓ) c)
    {u v : List (Rung m)} (hu : wordAct Rung.act u (some ℓ) = some ℓ)
    (hv : wordAct Rung.act v (some ℓ) = some ℓ) {c : Cell m}
    (hc : c ∈ foamCells (some ℓ) u v)
    (hk : ∀ s, IsPath fits rungMove (some ℓ) u s →
      pathOp ℤ (genOp x) c (Finsupp.single s 1) = 0) :
    c ∈ foamIdeal (some ℓ) u v := by
  refine mem_foamIdeal_of_killed h02 hmono (Killed := fun u _ c => ∀ s,
    IsPath fits rungMove (some ℓ) u s → pathOp ℤ (genOp x) c (Finsupp.single s 1) = 0)
    ?_ ?_ hu hv hc hk
  · intro u' u v v' α c β hα _ _ hck s hs
    rw [pathOp_mul, pathOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [map_eq_zero_of_forall_single (pathOp ℤ (genOp x) c) hck
      (pathOp_mem_paths fits_step genOp_mem hα (Finsupp.single_mem_supported K 1 hs)), map_zero]
  · exact fun c hc hck => mem_foamIdeal_of_bottom hx hs' ht
      (fun j hj => by rcases h02 j with h | h <;> simp [h] at hj) (hend c hc) hck

omit hx hs' ht in
/-- The powers of the parameter are independent as foams. -/
theorem aeval_param_mem_foamIdeal_iff {f : ℤ[X]} :
    aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] [] ↔ f = 0 :=
  ⟨eq_zero_of_aeval_param_mem genericVar_ne genericVar_add
    fun _ => eq_zero_of_eval₂_genericVar, fun h => by simp [h]⟩

end FoamCat.Sl2.Colouring
