import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The sign-twisted adjoint of `Vec_G^ω`

On the matrix model of `Vec_G^ω` over `ℂ` the conjugate transpose of a morphism `X ⟶ Y` is
multiplied by the signs of `X` and `Y`, where the sign of an object is `-1` to the power of the
exponent of `2` in its dimension.  The signs are multiplicative, so this operation keeps the laws
of the conjugate transpose (`f† ∘ f = 0` only for `f = 0`, compatibility with the tensor product,
unitary associator and unitors) except for positivity: `f† ∘ f` is negative for the diagonal
morphism from the unit object to the sum of two copies of it.

* `FurtherNotions.signAdjoint f`: the sign-twisted adjoint.
* `FurtherNotions.exists_comp_signAdjoint_ne`: some `f† ∘ f` is no `g† ∘ g`.
-/

universe v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

noncomputable section

namespace FurtherNotions

variable {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G ℂˣ}

/-- The sign of an object: `-1` to the power of the exponent of `2` in its dimension. -/
def objSign (X : VecG ℂ ω) : ℂ :=
  (-1) ^ padicValNat 2 (Fintype.card X.ι)

theorem objSign_mul_self (X : VecG ℂ ω) : objSign X * objSign X = 1 := by
  rw [objSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem conj_objSign (X : VecG ℂ ω) : starRingEnd ℂ (objSign X) = objSign X := by
  rw [objSign, map_pow, map_neg, map_one]

theorem objSign_ne_zero (X : VecG ℂ ω) : objSign X ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

theorem objSign_eq_of_equiv {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) : objSign X = objSign Y := by
  rw [objSign, objSign, Fintype.card_congr e]

/-- The sign is multiplicative on objects of nonzero dimension. -/
theorem objSign_tensor (X Y : VecG ℂ ω) [Nonempty X.ι] [Nonempty Y.ι] :
    objSign (X ⊗ Y) = objSign X * objSign Y := by
  have h : Fintype.card (X ⊗ Y).ι = Fintype.card X.ι * Fintype.card Y.ι := Fintype.card_prod _ _
  rw [objSign, objSign, objSign, h, padicValNat.mul Fintype.card_ne_zero Fintype.card_ne_zero,
    pow_add]

/-- The conjugate transpose of a morphism, multiplied by the signs of its source and target. -/
def signAdjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : Y ⟶ X :=
  (objSign X * objSign Y) • adjoint f

theorem mat_signAdjoint_apply {X Y : VecG ℂ ω} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    mat (signAdjoint f) j i = objSign X * objSign Y * star (mat f i j) := by
  rw [signAdjoint, mat_smul_apply, mat_adjoint_apply]

theorem signAdjoint_add {X Y : VecG ℂ ω} (f g : X ⟶ Y) :
    signAdjoint (f + g) = signAdjoint f + signAdjoint g := by
  rw [signAdjoint, adjoint_add, smul_add, ← signAdjoint, ← signAdjoint]

theorem signAdjoint_smul {X Y : VecG ℂ ω} (c : ℂ) (f : X ⟶ Y) :
    signAdjoint (c • f) = starRingEnd ℂ c • signAdjoint f := by
  rw [signAdjoint, adjoint_smul, smul_comm, ← signAdjoint]

theorem signAdjoint_comp {X Y Z : VecG ℂ ω} (f : X ⟶ Y) (g : Y ⟶ Z) :
    signAdjoint (f ≫ g) = signAdjoint g ≫ signAdjoint f := by
  rw [signAdjoint, signAdjoint, signAdjoint, adjoint_comp, Linear.smul_comp, Linear.comp_smul,
    smul_smul]
  congr 1
  linear_combination -(objSign X * objSign Z) * objSign_mul_self Y

theorem signAdjoint_signAdjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) :
    signAdjoint (signAdjoint f) = f := by
  have h : objSign Y * objSign X * (objSign X * objSign Y) = 1 := by
    linear_combination objSign Y * objSign Y * objSign_mul_self X + objSign_mul_self Y
  rw [signAdjoint, signAdjoint, adjoint_smul, adjoint_adjoint, smul_smul, map_mul, conj_objSign,
    conj_objSign, h, one_smul]

theorem eq_zero_of_signAdjoint_comp_self {X Y : VecG ℂ ω} (f : X ⟶ Y)
    (h : signAdjoint f ≫ f = 0) : f = 0 := by
  rw [signAdjoint, Linear.smul_comp, smul_eq_zero] at h
  exact eq_zero_of_adjoint_comp_self f
    (h.resolve_left (mul_ne_zero (objSign_ne_zero X) (objSign_ne_zero Y)))

/-- Between objects of the same dimension the sign-twisted adjoint is the adjoint. -/
theorem signAdjoint_eq_adjoint {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) (f : X ⟶ Y) :
    signAdjoint f = adjoint f := by
  rw [signAdjoint, objSign_eq_of_equiv e, objSign_mul_self, one_smul]

theorem signAdjoint_associator_hom [IsUnitaryCocycle ω] (X Y Z : VecG ℂ ω) :
    signAdjoint (α_ X Y Z).hom = (α_ X Y Z).inv := by
  rw [signAdjoint_eq_adjoint (Equiv.prodAssoc X.ι Y.ι Z.ι), adjoint_associator_hom]

theorem signAdjoint_leftUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    signAdjoint (λ_ X).hom = (λ_ X).inv := by
  rw [signAdjoint_eq_adjoint (Equiv.punitProd X.ι), adjoint_leftUnitor_hom]

theorem signAdjoint_rightUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    signAdjoint (ρ_ X).hom = (ρ_ X).inv := by
  rw [signAdjoint_eq_adjoint (Equiv.prodPUnit X.ι), adjoint_rightUnitor_hom]

/-- The sign-twisted adjoint commutes with the tensor product of morphisms. -/
theorem signAdjoint_tensorHom {W X Y Z : VecG ℂ ω} (f : W ⟶ X) (g : Y ⟶ Z) :
    signAdjoint (f ⊗ₘ g) = signAdjoint f ⊗ₘ signAdjoint g := by
  apply VecG.hom_ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  have : Nonempty W.ι := ⟨j⟩
  have : Nonempty X.ι := ⟨i⟩
  have : Nonempty Y.ι := ⟨l⟩
  have : Nonempty Z.ι := ⟨k⟩
  rw [mat_signAdjoint_apply, mat_tensorHom, mat_tensorHom, mat_signAdjoint_apply,
    mat_signAdjoint_apply, objSign_tensor, objSign_tensor, star_mul']
  ring

/-- For the sign-twisted adjoint `f† ∘ f` need not be `g† ∘ g` for an endomorphism `g` of the source
of `f`: it is `-2` for the diagonal morphism `f` from the unit object to the sum of two copies of
it. -/
theorem exists_comp_signAdjoint_ne (ω : groupCohomology.mulCocycles₃ G ℂˣ) :
    ∃ (X Y : VecG ℂ ω) (f : X ⟶ Y), ∀ g : X ⟶ X, f ≫ signAdjoint f ≠ g ≫ signAdjoint g := by
  refine ⟨𝟙_ (VecG ℂ ω), unitSum, unitDiag, fun g hg => ?_⟩
  have h1 : objSign (𝟙_ (VecG ℂ ω)) = 1 := by
    have : Fintype.card (𝟙_ (VecG ℂ ω)).ι = 1 := Fintype.card_punit
    rw [objSign, this, padicValNat_one_right, pow_zero]
  have h2 : objSign (unitSum (ω := ω)) = -1 := by
    have : Fintype.card (unitSum (ω := ω)).ι = 2 := Fintype.card_fin 2
    rw [objSign, this, padicValNat_self, pow_one]
  let u : (𝟙_ (VecG ℂ ω)).ι := PUnit.unit
  have h3 : ∑ i : Fin 2, mat unitDiag u i * mat (signAdjoint (unitDiag (ω := ω))) i u =
      ∑ j : PUnit, mat g u j * mat (signAdjoint g) j u :=
    congrArg (fun φ : 𝟙_ (VecG ℂ ω) ⟶ 𝟙_ (VecG ℂ ω) => mat φ u u) hg
  rw [Fin.sum_univ_two, Fintype.sum_unique, mat_signAdjoint_apply, mat_signAdjoint_apply,
    mat_signAdjoint_apply, mat_unitDiag, mat_unitDiag, h1, h2] at h3
  have h4 : ((-2 : ℝ) : ℂ) = Complex.normSq (mat g u u) := by
    rw [← Complex.mul_conj]
    refine Eq.trans ?_ (h3.trans ?_)
    · norm_num
    · rw [one_mul, one_mul]
      rfl
  have h5 : (-2 : ℝ) = Complex.normSq (mat g u u) := Complex.ofReal_injective h4
  linarith [Complex.normSq_nonneg (mat g u u)]

end FurtherNotions
