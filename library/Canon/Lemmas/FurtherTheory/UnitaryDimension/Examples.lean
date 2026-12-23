import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.Grothendieck.FibonacciEigenvalue
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.ExactPairingSum
import Canon.Lemmas.TensorCat.CStar.OrthogonalSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.Unitary

/-!
# A normalised solution which is not standard, and the Fibonacci anyon

* `FurtherTheory.UnitaryDim.exists_scaled_pairing`: a normalised solution which is not standard.
* `FurtherTheory.UnitaryDim.FPdim_fib_one`: the Frobenius–Perron dimension of `τ` is the golden
  ratio.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherTheory.UnitaryDim

open TensorCat DaggerCategory

section ScaledPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The factors by which the two copies of the solution of the unit object are rescaled. -/
noncomputable def scale : Fin 2 → ℂ :=
  ![2, 1 / 2]

/-- Neither factor is zero. -/
theorem scale_ne_zero (j : Fin 2) : scale j ≠ 0 := by
  fin_cases j <;> simp [scale]

/-- **A normalised solution which is not standard.** On the orthogonal sum of two copies of the
unit object the unit solution scaled by `2` and by `1 / 2` is normalised with squared norm `17 / 4`,
while the Frobenius–Perron dimension is `2`. -/
theorem exists_scaled_pairing :
    ∃ (X Y : C) (P : ExactPairing X Y) (f : Fin 2 → (𝟙_ C ⟶ X)) (g : Fin 2 → (𝟙_ C ⟶ Y)),
      P.coevaluation' ≫ dagger P.coevaluation' = ((17 / 4 : ℝ) : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger P.evaluation' ≫ P.evaluation' = ((17 / 4 : ℝ) : ℂ) • 𝟙 (𝟙_ C) ∧
      (∀ j, f j ≫ dagger (f j) = 𝟙 _) ∧ (∀ i j, i ≠ j → f i ≫ dagger (f j) = 0) ∧
      ∑ j, dagger (f j) ≫ f j = 𝟙 X ∧
      (∀ j, g j ≫ dagger (g j) = 𝟙 _) ∧ (∀ i j, i ≠ j → g i ≫ dagger (g j) = 0) ∧
      ∑ j, dagger (g j) ≫ g j = 𝟙 Y ∧
      dagger P.evaluation' =
        ∑ j, (scale j)⁻¹ • (dagger (ρ_ (𝟙_ C)).hom ≫ (g j ⊗ₘ f j)) ∧
      FPdim X = 2 := by
  classical
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  let k := SimpleClass.mk (𝟙_ C)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨u, hu⟩ :=
    exists_unitary_iso_of_isCStarPositive (IsCStarFusion.cstarPositive (C := C)) e.symm
  obtain ⟨X, f₀, hf, hf0, hfs⟩ := exists_isometries_of_simpleClass fun _ : Fin 2 => k
  let f : Fin 2 → (𝟙_ C ⟶ X) := fun j => u.hom ≫ f₀ j
  have hF : ∀ j, f j ≫ dagger (f j) = 𝟙 _ := fun j => by
    simp only [f]
    rw [dagger_comp, Category.assoc, ← Category.assoc (f₀ j), hf, Category.id_comp, hu,
      Iso.hom_inv_id]
  have hF0 : ∀ i j, i ≠ j → f i ≫ dagger (f j) = 0 := fun i j h => by
    simp only [f]
    rw [dagger_comp, Category.assoc, ← Category.assoc (f₀ i), hf0 i j h, Limits.zero_comp,
      Limits.comp_zero]
  have hFs : ∑ j, dagger (f j) ≫ f j = 𝟙 X := by
    simp only [f]
    rw [← hfs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dagger_comp, hu, Category.assoc, u.inv_hom_id_assoc]
  let _ : ∀ _ : Fin 2, ExactPairing (𝟙_ C) (𝟙_ C) := fun _ => exactPairingUnit
  let P : ExactPairing X X := exactPairingOfSum (T := fun _ : Fin 2 => 𝟙_ C)
    (T' := fun _ : Fin 2 => 𝟙_ C) (fun j => scale j • f j)
    (fun j => (scale j)⁻¹ • dagger (f j)) f (fun j => dagger (f j))
    (fun j => by
      simp only [Linear.smul_comp, Linear.comp_smul, hF, smul_smul]
      rw [inv_mul_cancel₀ (scale_ne_zero j), one_smul])
    (fun i j h => by simp only [Linear.smul_comp, Linear.comp_smul, hF0 i j h, smul_zero])
    (by
      rw [← hFs]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
      rw [mul_inv_cancel₀ (scale_ne_zero j), one_smul])
    hF hF0 hFs
  have hr : ∀ (c : Fin 2 → ℂ) (a : 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C), a ≫ dagger a = 𝟙 (𝟙_ C) →
      (∑ j, c j • (a ≫ (f j ⊗ₘ f j))) ≫ dagger (∑ j, c j • (a ≫ (f j ⊗ₘ f j))) =
        (∑ j, starRingEnd ℂ (c j) * c j) • 𝟙 (𝟙_ C) := by
    intro c a ha
    rw [map_sum, Preadditive.sum_comp, Finset.sum_smul]
    simp only [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [dagger_smul, dagger_comp, IsUnitaryFusion.dagger_tensorHom, Linear.smul_comp,
        Linear.comp_smul, Category.assoc, ← Category.assoc (f i ⊗ₘ f i), tensorHom_comp_tensorHom,
        hF, id_tensorHom_id, Category.id_comp, ha, smul_smul, mul_comm]
    · intro j _ hj
      rw [dagger_smul, dagger_comp, IsUnitaryFusion.dagger_tensorHom, Linear.smul_comp,
        Linear.comp_smul, Category.assoc, ← Category.assoc (f i ⊗ₘ f i), tensorHom_comp_tensorHom,
        hF0 i j hj.symm, MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero,
        smul_zero, smul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have hη : P.coevaluation' = ∑ j, scale j • ((ρ_ (𝟙_ C)).inv ≫ (f j ⊗ₘ f j)) := by
    show sumCoevaluation (fun j => scale j • f j) f = _
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    rfl
  have hε : dagger P.evaluation' =
      ∑ j, (scale j)⁻¹ • (dagger (ρ_ (𝟙_ C)).hom ≫ (f j ⊗ₘ f j)) := by
    show dagger (sumEvaluation (fun j => (scale j)⁻¹ • dagger (f j)) fun j => dagger (f j)) = _
    rw [sumEvaluation, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : starRingEnd ℂ (scale j) = scale j := by
      fin_cases j <;> simp [scale, map_ofNat]
    rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_dagger, dagger_smul, dagger_dagger,
      map_inv₀, hs]
    simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    rfl
  refine ⟨X, X, P, f, f, ?_, ?_, hF, hF0, hFs, hF, hF0, hFs, hε, ?_⟩
  · rw [hη, hr _ _ (by rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.inv_hom_id])]
    congr 1
    simp [scale, Fin.sum_univ_two, map_ofNat]
    norm_num
  · rw [← dagger_dagger P.evaluation', hε, dagger_dagger (∑ j, _),
      hr _ _ (by rw [dagger_dagger, IsUnitaryFusion.dagger_rightUnitor, Iso.inv_hom_id])]
    congr 1
    simp [scale, Fin.sum_univ_two, map_ofNat]
    norm_num
  · apply Complex.ofReal_injective
    rw [← fpTrace_id, ← hFs, map_sum, Fin.sum_univ_two, fpTrace_comp_comm, hF,
      fpTrace_comp_comm (dagger (f 1)), hF, fpTrace_id, FrobeniusPerron.FPdim_unit ℂ]
    norm_num

end ScaledPairing

section Fibonacci

open FSymbol FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

/-- The anyon `τ` has the golden ratio as Frobenius–Perron dimension. -/
theorem FPdim_fib_one : FPdim (Fib.obj complexDatum 1) = Real.goldenRatio := by
  obtain ⟨χ, hχ⟩ := FrobeniusPerron.exists_ringHom_eq_FPdim ℂ (C := Fib complexDatum)
  have h := congrArg χ (GrothendieckRing.mk_fib_one_mul_self complexDatum)
  rw [map_mul, map_add, map_one, hχ] at h
  have h0 := FrobeniusPerron.FPdim_nonneg (Fib.obj complexDatum 1)
  have hg := Real.goldenRatio_sq
  have hp := Real.one_lt_goldenRatio
  nlinarith

end Fibonacci

end FurtherTheory.UnitaryDim
