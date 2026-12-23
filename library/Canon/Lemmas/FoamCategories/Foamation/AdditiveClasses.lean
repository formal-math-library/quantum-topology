/-
The classes of the additive category of webs among the classes of its idempotent completion.
-/
import Canon.Lemmas.FurtherTheory.Foamation.ClassMap
import Canon.Lemmas.FurtherTheory.Foamation.KhovanovLauda
import Canon.Lemmas.KTheory.IdempotentCompletion
import Canon.Lemmas.KTheory.Shift
import Mathlib.RingTheory.Flat.Localization

/-!
# Classes of sums of webs

The groups `FoamCat.FoamK0` and `FoamCat.FoamK0Rat` are those of the idempotent completion of the
category of sums of shifted webs between two objects of `nFoam`. The split Grothendieck group of
that category itself is a part of them: the classes of sums of webs satisfy no relations but those
that hold before images of idempotents are adjoined. Over a field the part is everything: see
`Canon.Lemmas.FoamCategories.Foamation.WebSpan`.

* `Supplements.T_smul_sumClass`: the variable acts on the class of a sum as the grading shift.
* `Supplements.exists_linear_embedding`: the embedding over `ℤ[T, T⁻¹]`.
* `Supplements.exists_linear_embedding_rat`: the embedding over `ℚ(q)`.
* `Supplements.sumClass_eq_iff`: two sums of webs have the same class exactly when they become
  isomorphic after adding a sum of webs.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory KTheory FoamCat FurtherTheory.Foamation
open scoped TensorProduct

noncomputable section

namespace Supplements

attribute [local instance] shiftAlgebra Shifted.formalSumsHomShift

/-- The structure map `T ↦ q⁻¹` of `ℚ(q)` over `ℤ[T, T⁻¹]` is injective. -/
theorem shiftAlgebra_injective :
    Function.Injective (algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ)) := fun p r h =>
  QuantumGroup.UdotOver.ratFunc_laurentEval_injective <| QuantumGroup.ratFuncBar.injective <|
    (ratFuncBar_laurentEval_inv p).trans (h.trans (ratFuncBar_laurentEval_inv r).symm)

/-- Extending scalars from `ℤ[T, T⁻¹]` to `ℚ(q)` along `T ↦ q⁻¹` is exact. -/
theorem flat_shiftAlgebra : Module.Flat (LaurentPolynomial ℤ) (RatFunc ℚ) := by
  have : FaithfulSMul (LaurentPolynomial ℤ) (RatFunc ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 shiftAlgebra_injective
  let _ := FractionRing.liftAlgebra (LaurentPolynomial ℤ) (RatFunc ℚ)
  have := IsLocalization.flat (FractionRing (LaurentPolynomial ℤ))
    (nonZeroDivisors (LaurentPolynomial ℤ))
  exact Module.Flat.trans _ (FractionRing (LaurentPolynomial ℤ)) _

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The grading shifts of sums of shifted 1-morphisms are additive. -/
theorem additive_sumShift (a b : FormalSums (Shifted B)) (t : ℤ) :
    (shiftFunctor (a ⟶ b) t).Additive :=
  ⟨rfl⟩

attribute [local instance] additive_sumShift

/-- The variable acts on the class of a sum of shifted 1-morphisms as the grading shift. -/
theorem T_smul_sumClass {a b : FormalSums (Shifted B)} (F : a ⟶ b) (t : ℤ) :
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) • sumClass F = sumClass (F⟦t⟧) := by
  have h : (LaurentPolynomial.T t : LaurentPolynomial ℤ) • sumClass F =
      sumClass F ≫ ((LaurentPolynomial.T t : LaurentPolynomial ℤ) • 𝟙 _) := by
    rw [Linear.comp_smul, Category.comp_id]
  rw [h, ← sumClass_id_shift, ← sumClass_comp, comp_shift]
  exact sumClass_congr ((shiftFunctor (a ⟶ b) t).mapIso (ρ_ F))

variable (a b : FormalSums (Shifted B))

/-- The split Grothendieck group of the additive category of sums of shifted 1-morphisms embeds in
that of its idempotent completion, linearly over `ℤ[T, T⁻¹]`, with `T` acting as the grading shift
on both. -/
theorem exists_linear_embedding : ∃ ι : SplitK0 (a ⟶ b) →ₗ[LaurentPolynomial ℤ] SumClasses a b,
    Function.Injective ι ∧ ∀ F, ι (SplitK0.of F) = sumClass F := by
  let f : SplitK0 (a ⟶ b) →+ SumClasses a b := SplitK0.map (Idempotents.toKaroubi (a ⟶ b))
  have hof (F : a ⟶ b) : f (SplitK0.of F) = sumClass F := SplitK0.map_of _ F
  have hT (t : ℤ) (x : SplitK0 (a ⟶ b)) : f ((LaurentPolynomial.T t : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T t : LaurentPolynomial ℤ) • f x := by
    induction x using SplitK0.induction_on with
    | h0 => rw [smul_zero, map_zero, smul_zero]
    | hneg x hx => rw [smul_neg, map_neg, map_neg, smul_neg, hx]
    | hadd x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
    | hof F => rw [SplitK0.T_smul_of, hof, hof, T_smul_sumClass]
  refine ⟨{ f with map_smul' := fun p x => ?_ }, splitK0_toKaroubi_injective, hof⟩
  change f (p • x) = p • f x
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [add_smul, add_smul, map_add, hp, hr]
  | C_mul_T t c =>
    rw [mul_smul, mul_smul, ← hT]
    generalize (LaurentPolynomial.T t : LaurentPolynomial ℤ) • x = y
    rw [eq_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

/-- The split Grothendieck group of the additive category of sums of shifted 1-morphisms, with
scalars extended to `ℚ(q)`, embeds in that of its idempotent completion: a sum goes to its
class. -/
theorem exists_linear_embedding_rat :
    ∃ ι : RatFunc ℚ ⊗[LaurentPolynomial ℤ] SplitK0 (a ⟶ b) →ₗ[RatFunc ℚ] K0Rat a b,
      Function.Injective ι ∧ ∀ F, ι (1 ⊗ₜ SplitK0.of F) = K0Rat.of F := by
  have := flat_shiftAlgebra
  obtain ⟨ι, hι, h⟩ := exists_linear_embedding a b
  exact ⟨ι.baseChange (RatFunc ℚ), Module.Flat.lTensor_preserves_injective_linearMap ι hι,
    fun F => congrArg (1 ⊗ₜ[LaurentPolynomial ℤ] ·) (h F)⟩

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts

variable {a b} in
/-- Two sums of shifted 1-morphisms have the same class exactly when they become isomorphic after
adding a third such sum; no images of idempotents are needed. -/
theorem sumClass_eq_iff {F G : a ⟶ b} :
    sumClass F = sumClass G ↔ ∃ H : a ⟶ b, Nonempty (F ⊞ H ≅ G ⊞ H) := by
  obtain ⟨ι, hι, h⟩ := exists_linear_embedding a b
  rw [← h, ← h, hι.eq_iff, SplitK0.of_eq_of_iff]

end Supplements
