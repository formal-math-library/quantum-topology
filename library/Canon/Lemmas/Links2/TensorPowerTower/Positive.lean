import Canon.Lemmas.Links2.TensorPowerTower.DirectLimit

/-!
# Positivity of the limit algebra

In a unitary fusion category the tensor product with an object that is not zero is faithful.  So the
algebras `End (A^{⊗n})` are subalgebras of the limit algebra of `A`, and its involution is positive.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Published2.TensorPowerTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

/-- The tensor product with an object of a unitary fusion category that is not zero is faithful. -/
theorem whiskerLeft_injective (hA : ¬ Limits.IsZero A) (X Y : C) :
    Function.Injective fun f : X ⟶ Y => A ◁ f := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  refine (injective_iff_map_eq_zero (AddMonoidHom.mk' (fun f : X ⟶ Y => A ◁ f) fun f g =>
    MonoidalPreadditive.whiskerLeft_add f g)).2 fun f hf => ?_
  replace hf : A ◁ f = 0 := hf
  let η := η_ (ᘁA) A
  obtain ⟨r, hr⟩ := (IsFusion.unit_end (k := ℂ) (C := C)).2 (η ≫ dagger η)
  replace hr : r • 𝟙 (𝟙_ C) = η ≫ dagger η := hr
  have hr' : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr
    have h0 : η_ (ᘁA) A = 0 := IsUnitaryFusion.eq_zero_of_comp_dagger_self η hr.symm
    have h := ExactPairing.coevaluation_evaluation (ᘁA) A
    rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at h
    refine hA ((Limits.IsZero.iff_id_eq_zero A).2 ?_)
    simpa using congrArg (fun g => (ρ_ A).inv ≫ g ≫ (λ_ A).hom) h.symm
  have h : 𝟙_ C ◁ f ≫ (η ≫ dagger η) ▷ Y = 0 := by
    rw [comp_whiskerRight, whisker_exchange_assoc, tensor_whiskerLeft, hf]
    simp
  rw [← hr, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, id_whiskerRight,
    Category.comp_id, smul_eq_zero_iff_right hr', id_whiskerLeft] at h
  simpa using h

namespace LimitAlgebra

/-- The endomorphisms of a power of an object that is not zero are a subalgebra of the limit
algebra. -/
theorem ofLevel_injective_of_not_isZero (hA : ¬ Limits.IsZero A) (n : ℕ) :
    Function.Injective (ofLevel n : End (BraidRep.tensorPow A n) →ₐ[ℂ] LimitAlgebra A) :=
  ofLevel_injective (fun _ => whiskerLeft_injective hA _ _) n

/-- The involution of the limit algebra is positive. -/
theorem eq_zero_of_star_mul_self {x : LimitAlgebra A} (h : star x * x = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := exists_ofLevel x
  obtain ⟨f, rfl⟩ := hm (m + 1) m.le_succ
  refine (congrArg (ofLevel (m + 1)) ?_).trans (map_zero _)
  by_cases hA : Limits.IsZero A
  · refine Limits.IsZero.eq_of_src ((Limits.IsZero.iff_id_eq_zero _).2 ?_) f 0
    exact (id_whiskerRight A (BraidRep.tensorPow A m)).symm.trans
      ((congrArg (· ▷ _) (hA.eq_of_src (𝟙 A) 0)).trans MonoidalPreadditive.zero_whiskerRight)
  · rw [star_ofLevel, ← map_mul, ← map_zero (ofLevel (m + 1))] at h
    exact IsUnitaryFusion.eq_zero_of_comp_dagger_self f (ofLevel_injective_of_not_isZero hA _ h)

end LimitAlgebra

end Published2.TensorPowerTower
