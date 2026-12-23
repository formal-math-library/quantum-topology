/-
The complexification of the rational cohomology of a space.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Coefficients
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.ComplexLevels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Linear

/-!
# The complexification of rational cohomology

The complexification `ℂ ⊗ H^q(X; ℚ)` of the rational cohomology of a space maps to that of the real
cohomology, which consists of pairs of a real and an imaginary part.

## Main definitions

* `FurtherNotions.WeightFiltration.extendClass X q`: the map.

## Main results

* `FurtherNotions.WeightFiltration.extendClass_bijective`
* `FurtherNotions.WeightFiltration.extendClass_conjTensor`
-/

open AlgebraicTopology
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.WeightFiltration

section Tensor

variable (H : Type) [AddCommGroup H] [Module ℚ H]

/-- The real part of an element of `ℂ ⊗ H`. -/
def reTensor : ℂ ⊗[ℚ] H →ₗ[ℚ] ℝ ⊗[ℚ] H :=
  TensorProduct.map (Complex.reLm.restrictScalars ℚ) LinearMap.id

/-- The imaginary part of an element of `ℂ ⊗ H`. -/
def imTensor : ℂ ⊗[ℚ] H →ₗ[ℚ] ℝ ⊗[ℚ] H :=
  TensorProduct.map (Complex.imLm.restrictScalars ℚ) LinearMap.id

/-- A real combination as a complex one. -/
def ofRealTensor : ℝ ⊗[ℚ] H →ₗ[ℚ] ℂ ⊗[ℚ] H :=
  TensorProduct.map (Complex.ofRealAm.toLinearMap.restrictScalars ℚ) LinearMap.id

variable {H}

/-- An element of `ℂ ⊗ H` is the sum of its real part and `i` times its imaginary part. -/
theorem ofReal_reTensor_add (x : ℂ ⊗[ℚ] H) :
    ofRealTensor H (reTensor H x) + Complex.I • ofRealTensor H (imTensor H x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    simp only [map_add, smul_add]
    abel
  | tmul w c =>
    change (w.re : ℂ) ⊗ₜ[ℚ] c + (Complex.I * (w.im : ℂ)) ⊗ₜ[ℚ] c = w ⊗ₜ[ℚ] c
    rw [← TensorProduct.add_tmul, mul_comm, Complex.re_add_im]

end Tensor

variable (X : Type) [TopologicalSpace X] (q : ℕ)

/-- The complex class of a combination of rational classes. -/
def extendClass : ℂ ⊗[ℚ] singularCohomologyB ℚ X ℚ q →ₗ[ℂ]
    Complexification (singularCohomologyB ℝ X ℝ q) :=
  letI := Module.compHom (Complexification (singularCohomologyB ℝ X ℝ q)) (algebraMap ℚ ℂ)
  haveI : IsScalarTower ℚ ℂ (Complexification (singularCohomologyB ℝ X ℝ q)) :=
    .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange ℂ
    { toFun c := Complexification.ofReal _ (realClass X q c)
      map_add' _ _ := by simp only [map_add]
      map_smul' r c := by
        rw [map_smulₛₗ, map_smulₛₗ]
        exact congrArg (· • _) (Complex.ofReal_ratCast r) }

variable {X q}

/-- The map takes `z ⊗ c` to `z` times the real class of `c`. -/
theorem extendClass_tmul (z : ℂ) (c : singularCohomologyB ℚ X ℚ q) :
    extendClass X q (z ⊗ₜ c) = z • Complexification.ofReal _ (realClass X q c) := rfl

/-- A real combination of rational classes goes to a real class. -/
theorem extendClass_ofRealTensor (x : ℝ ⊗[ℚ] singularCohomologyB ℚ X ℚ q) :
    extendClass X q (ofRealTensor _ x) =
      Complexification.ofReal _ (coefficientTensor ℚ ℝ X q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r c =>
    rw [coefficientTensor_tmul, map_smulₛₗ]
    rfl

variable (X q) in
/-- The map from `ℂ ⊗ H^q(X; ℚ)` to the complexification of the real cohomology is injective. -/
theorem extendClass_injective : Function.Injective (extendClass X q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [← ofReal_reTensor_add x, map_add, map_smul, extendClass_ofRealTensor,
    extendClass_ofRealTensor, Complexification.ofReal_add] at hx
  have h1 := coefficientTensor_injective ℚ ℝ X q ((congrArg Prod.fst hx).trans (map_zero _).symm)
  have h2 := coefficientTensor_injective ℚ ℝ X q ((congrArg Prod.snd hx).trans (map_zero _).symm)
  rw [← ofReal_reTensor_add x, h1, h2, map_zero, smul_zero, add_zero]

/-- The map is bijective if the rational cohomology has finite dimension. -/
theorem extendClass_bijective [FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ q)] :
    Function.Bijective (extendClass X q) := by
  refine ⟨extendClass_injective X q, fun c => ?_⟩
  obtain ⟨u, v⟩ := c
  obtain ⟨x, rfl⟩ := (coefficientTensor_bijective (k := ℚ) (K := ℝ)).2 u
  obtain ⟨y, rfl⟩ := (coefficientTensor_bijective (k := ℚ) (K := ℝ)).2 v
  exact ⟨ofRealTensor _ x + Complex.I • ofRealTensor _ y, by
    rw [map_add, map_smul, extendClass_ofRealTensor, extendClass_ofRealTensor,
      Complexification.ofReal_add]⟩

/-- The map commutes with the conjugations. -/
theorem extendClass_conjTensor (x : ℂ ⊗[ℚ] singularCohomologyB ℚ X ℚ q) :
    extendClass X q (conjTensor _ x) = Complexification.conj _ (extendClass X q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z c =>
    rw [conjTensor_tmul, extendClass_tmul, extendClass_tmul, map_smulₛₗ]
    exact congrArg _ (Prod.ext rfl neg_zero.symm)

variable {Y : Type} [TopologicalSpace Y]

/-- The map is natural in the space. -/
theorem extendClass_map (f : C(X, Y)) (x : ℂ ⊗[ℚ] singularCohomologyB ℚ Y ℚ q) :
    extendClass X q ((singularCohomologyB.map ℚ ℚ q f).baseChange ℂ x) =
      Complexification.map (singularCohomologyB.map ℝ ℝ q f) (extendClass Y q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z c =>
    rw [LinearMap.baseChange_tmul, extendClass_tmul, extendClass_tmul, map_smul, coefficientMap_map]
    exact congrArg _ (Prod.ext rfl (map_zero _).symm)

/-- The combinations of the rational classes with the pull-back zero. -/
theorem mem_baseChange_ker_iff_extendClass (f : C(X, Y)) {x : ℂ ⊗[ℚ] singularCohomologyB ℚ Y ℚ q} :
    x ∈ (LinearMap.ker (singularCohomologyB.map ℚ ℚ q f)).baseChange ℂ ↔
      singularCohomologyB.map ℝ ℝ q f (extendClass Y q x).1 = 0 ∧
        singularCohomologyB.map ℝ ℝ q f (extendClass Y q x).2 = 0 := by
  rw [mem_baseChange_ker_iff, ← coefficientTensor_map,
    (coefficientTensor_injective ℚ ℂ X q).eq_iff' (map_zero _),
    ← (extendClass_injective X q).eq_iff' (map_zero _), extendClass_map]
  exact Prod.ext_iff

end FurtherNotions.WeightFiltration
