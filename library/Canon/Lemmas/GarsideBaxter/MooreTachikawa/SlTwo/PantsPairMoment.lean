/-
The moment maps of two glued trinions in slices.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Pants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsPairFunctions
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product

/-!
# The moment maps of two glued pants in slices

In the slices of `ℂ² ⊗ ℂ² ⊗ ℂ²` along one index the comoment maps are the values at a tangent
vector of symmetric matrices: the moment matrices of the two other indices and the Gram matrix of
the slices for the polar form of the determinant.

## Main definitions

* `GarsideBaxter.MooreTachikawa.tangentValue S ξ`: the value of a symmetric matrix at a tangent
  vector.

## Main results

* `GarsideBaxter.MooreTachikawa.pantsPair_comoment`: the comoment maps of the free legs.
* `GarsideBaxter.MooreTachikawa.pantsPair_pairIdeal`: the zero fibre of the glued legs.
-/

noncomputable section

open MvPolynomial TensorProduct Matrix Sum

namespace GarsideBaxter.MooreTachikawa

/-- The value of a symmetric matrix of size two at a tangent vector of `SL₂`. -/
def tangentValue {R : Type*} [AddCommGroup R] [Module ℂ R] (S : Matrix (Fin 2) (Fin 2) R)
    (ξ : _root_.SlTwo.Lie) : R :=
  _root_.SlTwo.mat ξ 0 0 • S 0 1 + (_root_.SlTwo.mat ξ 0 1 / 2) • S 1 1 -
    (_root_.SlTwo.mat ξ 1 0 / 2) • S 0 0

/-- Values at tangent vectors commute with linear maps. -/
theorem map_tangentValue {R R' : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup R']
    [Module ℂ R'] (f : R →ₗ[ℂ] R') (S : Matrix (Fin 2) (Fin 2) R) (ξ : _root_.SlTwo.Lie) :
    f (tangentValue S ξ) = tangentValue (S.map f) ξ := by
  simp [tangentValue]

/-- An entry of a symmetric matrix is its value at a tangent vector. -/
theorem exists_tangentValue_eq {R : Type*} [AddCommGroup R] [Module ℂ R] (i k : Fin 2) :
    ∃ ξ, ∀ S : Matrix (Fin 2) (Fin 2) R, Sᵀ = S → tangentValue S ξ = S i k := by
  refine ⟨!![(-2 : ℂ) • _root_.SlTwo.tangentF, _root_.SlTwo.tangentH;
    _root_.SlTwo.tangentH, (2 : ℂ) • _root_.SlTwo.tangentE] i k, fun S hS => ?_⟩
  have h10 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  fin_cases i <;> fin_cases k <;>
    simp [tangentValue, _root_.SlTwo.mat_e, _root_.SlTwo.mat_h, _root_.SlTwo.mat_f, h10]

/-- A symmetric matrix with all values zero is zero. -/
theorem eq_zero_of_tangentValue {R : Type*} [AddCommGroup R] [Module ℂ R]
    {S : Matrix (Fin 2) (Fin 2) R} (hS : Sᵀ = S) (h : ∀ ξ, tangentValue S ξ = 0) : S = 0 := by
  ext i k
  obtain ⟨ξ, hξ⟩ := exists_tangentValue_eq (R := R) i k
  rw [← hξ S hS, h, Matrix.zero_apply]

section Symmetric

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
  (m : Fin 2 → Matrix (Fin 2) (Fin 2) R)

/-- The first moment matrix commutes with algebra maps. -/
theorem map_sliceMoment₁ :
    (sliceMoment₁ m).map φ = sliceMoment₁ fun a => (m a).map φ := by
  ext i j
  simp [sliceMoment₁, planeForm, mul_apply, Fin.sum_univ_two]

/-- The second moment matrix commutes with algebra maps. -/
theorem map_sliceMoment₂ :
    (sliceMoment₂ m).map φ = sliceMoment₂ fun a => (m a).map φ := by
  ext i j
  simp [sliceMoment₂, planeForm, mul_apply, Fin.sum_univ_two]

/-- The first moment matrix is symmetric. -/
theorem sliceMoment₁_transpose : (sliceMoment₁ m)ᵀ = sliceMoment₁ m := by
  ext i j
  simp [sliceMoment₁, planeForm, mul_apply, Fin.sum_univ_two]
  ring

/-- The second moment matrix is symmetric. -/
theorem sliceMoment₂_transpose : (sliceMoment₂ m)ᵀ = sliceMoment₂ m := by
  ext i j
  simp [sliceMoment₂, planeForm, mul_apply, Fin.sum_univ_two]
  ring

/-- The moment matrices of the four free indices are symmetric. -/
theorem fourMoment_transpose (b : Fin 4) : (fourMoment b)ᵀ = fourMoment b := by
  fin_cases b <;> simp [fourMoment, sliceMoment₁_transpose, sliceMoment₂_transpose]

end Symmetric

/-- The slices of the coordinates along the last index. -/
def lastSlices : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 → Fin 2) ℂ) :=
  fun a => Matrix.of fun i j => X ![i, j, a]

/-- The slices of the coordinates along the first index. -/
def firstSlices : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 → Fin 2) ℂ) :=
  fun a => Matrix.of fun k l => X ![a, k, l]

/-- The comoment maps of pants in slices. -/
theorem pants_comoment_slices (ξ : _root_.SlTwo.Lie) :
    ((pants.action 0).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
        tangentValue (sliceMoment₁ lastSlices) ξ ∧
      ((pants.action 1).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
        tangentValue (sliceMoment₂ lastSlices) ξ ∧
      ((pants.action 2).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
        tangentValue (Matrix.of fun a b => detPolar (lastSlices a) (lastSlices b)) ξ ∧
      ((pants.action 0).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
        tangentValue (Matrix.of fun a b => detPolar (firstSlices a) (firstSlices b)) ξ ∧
      ((pants.action 1).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
        tangentValue (sliceMoment₁ firstSlices) ξ ∧
      ((pants.action 2).comoment ξ : MvPolynomial (Fin 3 → Fin 2) ℂ) =
        tangentValue (sliceMoment₂ firstSlices) ξ := by
  refine ⟨(pants_comoment 0 ξ).trans ?_, (pants_comoment 1 ξ).trans ?_,
    (pants_comoment 2 ξ).trans ?_, (pants_comoment 0 ξ).trans ?_, (pants_comoment 1 ξ).trans ?_,
    (pants_comoment 2 ξ).trans ?_⟩
  all_goals
    simp [legPairing, legMap, legForm, planeForm, tangentValue, sum_legs, Fin.sum_univ_two,
      Fin.prod_univ_three, update_zero_eq, update_one_eq, update_two_eq, sliceMoment₁,
      sliceMoment₂, planeForm, detPolar, lastSlices, firstSlices, mul_apply,
      _root_.SlTwo.mat_one_one, smul_eq_C_mul]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_sub, map_neg, map_mul, eval_C, eval_X]
    ring

/-- The comoment maps of the four free legs of two glued pants. -/
theorem pantsPair_comoment (b : Fin 4) (ξ : _root_.SlTwo.Lie) :
    (((prod pants pants).action (![inl 0, inl 1, inr 1, inr 2] b)).comoment ξ : PairFunctions) =
      tangentValue (fourMoment b) ξ := by
  obtain ⟨h₀, h₁, -, -, k₁, k₂⟩ := pants_comoment_slices ξ
  have hl : ∀ S : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 → Fin 2) ℂ),
      (tangentValue S ξ ⊗ₜ[ℂ] (1 : MvPolynomial (Fin 3 → Fin 2) ℂ) : PairFunctions) =
        tangentValue (S.map fun p => p ⊗ₜ[ℂ] (1 : MvPolynomial (Fin 3 → Fin 2) ℂ)) ξ := fun S =>
    map_tangentValue ((TensorProduct.mk ℂ _ _).flip 1) S ξ
  have hr : ∀ S : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3 → Fin 2) ℂ),
      ((1 : MvPolynomial (Fin 3 → Fin 2) ℂ) ⊗ₜ[ℂ] tangentValue S ξ : PairFunctions) =
        tangentValue (S.map fun p => (1 : MvPolynomial (Fin 3 → Fin 2) ℂ) ⊗ₜ[ℂ] p) ξ := fun S =>
    map_tangentValue (TensorProduct.mk ℂ (MvPolynomial (Fin 3 → Fin 2) ℂ)
      (MvPolynomial (Fin 3 → Fin 2) ℂ) 1) S ξ
  let L : MvPolynomial (Fin 3 → Fin 2) ℂ →+* PairFunctions :=
    Algebra.TensorProduct.includeLeftRingHom
  let R : MvPolynomial (Fin 3 → Fin 2) ℂ →+* PairFunctions :=
    ((Algebra.TensorProduct.includeRight :
      MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] PairFunctions) : _ →+* _)
  have hL₁ : (sliceMoment₁ lastSlices).map L = fourMoment 0 := map_sliceMoment₁ L lastSlices
  have hL₂ : (sliceMoment₂ lastSlices).map L = fourMoment 1 := map_sliceMoment₂ L lastSlices
  have hR₁ : (sliceMoment₁ firstSlices).map R = fourMoment 2 := map_sliceMoment₁ R firstSlices
  have hR₂ : (sliceMoment₂ firstSlices).map R = fourMoment 3 := map_sliceMoment₂ R firstSlices
  fin_cases b
  · exact (prod_comoment_inl 0 ξ).trans ((congrArg (· ⊗ₜ[ℂ] _) h₀).trans
      ((hl _).trans (congrArg (tangentValue · ξ) hL₁)))
  · exact (prod_comoment_inl 1 ξ).trans ((congrArg (· ⊗ₜ[ℂ] _) h₁).trans
      ((hl _).trans (congrArg (tangentValue · ξ) hL₂)))
  · exact (prod_comoment_inr 1 ξ).trans ((congrArg (_ ⊗ₜ[ℂ] ·) k₁).trans
      ((hr _).trans (congrArg (tangentValue · ξ) hR₁)))
  · exact (prod_comoment_inr 2 ξ).trans ((congrArg (_ ⊗ₜ[ℂ] ·) k₂).trans
      ((hr _).trans (congrArg (tangentValue · ξ) hR₂)))

/-- The zero fibre of the glued legs, at points. -/
theorem pantsPair_pairIdeal (m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ f ∈ (pairIdeal (prod pants pants) (fun _ : Unit => inl 2) (fun _ => inr 0) :
      Ideal PairFunctions), pairEval m n f = 0) ↔ IsPairZero m n := by
  have key : ∀ ξ, pairEval m n
      (((prod pants pants).action (inl 2)).comoment ξ +
        ((prod pants pants).action (inr 0)).comoment ξ : PairFunctions) =
      tangentValue (sliceGram m + sliceGram n) ξ := by
    intro ξ
    obtain ⟨-, -, h₂, k₀, -, -⟩ := pants_comoment_slices ξ
    refine (congrArg (pairEval m n) (congrArg₂ (· + ·)
      ((prod_comoment_inl 2 ξ).trans (congrArg (· ⊗ₜ[ℂ] (1 : pants.carrier)) h₂))
      ((prod_comoment_inr 0 ξ).trans (congrArg ((1 : pants.carrier) ⊗ₜ[ℂ] ·) k₀)))).trans ?_
    change pairEval m n
      ((tangentValue (Matrix.of fun a b => detPolar (lastSlices a) (lastSlices b)) ξ ⊗ₜ[ℂ]
          (1 : MvPolynomial (Fin 3 → Fin 2) ℂ) : PairFunctions) +
        ((1 : MvPolynomial (Fin 3 → Fin 2) ℂ) ⊗ₜ[ℂ]
          tangentValue (Matrix.of fun a b => detPolar (firstSlices a) (firstSlices b)) ξ :
          PairFunctions)) = _
    simp [tangentValue, pairEval, detPolar, lastSlices, firstSlices, sliceGram]
    ring
  have hsym : (sliceGram m + sliceGram n)ᵀ = sliceGram m + sliceGram n := by
    ext a b
    simp [sliceGram, detPolar_comm (m b), detPolar_comm (n b)]
  constructor
  · intro h
    exact eq_zero_of_tangentValue hsym fun ξ =>
      (key ξ).symm.trans (h _ (Ideal.subset_span ⟨((), ξ), rfl⟩))
  · intro h f hf
    refine (Ideal.span_le (I := RingHom.ker (pairEval m n))).2 ?_ hf
    rintro _ ⟨⟨u, ξ⟩, rfl⟩
    exact (key ξ).trans (by rw [show sliceGram m + sliceGram n = 0 from h]; simp [tangentValue])

end GarsideBaxter.MooreTachikawa
