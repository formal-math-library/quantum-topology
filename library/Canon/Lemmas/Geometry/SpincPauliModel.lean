import Canon.LinearAlgebra.CliffordAlgebra.SpinRepresentationData
import Canon.Manifold.FrameCalculus
import Canon.Lemmas.Manifold.ExpFrame
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# A model for spin-c connections on three-space

The unitary spin representation of `ℝ³` on `ℂ²` by the matrices `-i σ_j`, and the Levi-Civita
coefficients of the frames `Manifold.stdFrame` and `Manifold.expFrame`.
-/

open CliffordAlgebra InnerProductSpace
open scoped TensorProduct Matrix Manifold ContDiff InnerProductSpace

noncomputable section

namespace InnerProductSpace.SpinRepresentation

/-- The matrix `-i (v₀ σ₁ + v₁ σ₂ + v₂ σ₃)`. -/
def pauliModelMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := !![-Complex.I * v 2, -Complex.I * v 0 - v 1; -Complex.I * v 0 + v 1, Complex.I * v 2]
  map_add' v w := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' r v := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring

theorem pauliModelMap_sq (v : EuclideanSpace ℝ (Fin 3)) :
    pauliModelMap v * pauliModelMap v =
      algebraMap ℝ _ (negNormSq (EuclideanSpace ℝ (Fin 3)) v) := by
  have h : negNormSq (EuclideanSpace ℝ (Fin 3)) v = -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    simp [negNormSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [h]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliModelMap, Matrix.mul_apply, Matrix.algebraMap_matrix_apply, pow_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The algebra map `Cl^c(ℝ³) → M₂(ℂ)` with `e_j ↦ -i σ_j`. -/
def pauliModelHom : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin 3))) →ₐ[ℂ]
    Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
    (Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
      (CliffordAlgebra.lift _ ⟨pauliModelMap, pauliModelMap_sq⟩) fun z x =>
        show Commute (Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ) z)
          (CliffordAlgebra.lift _ ⟨pauliModelMap, pauliModelMap_sq⟩ x) from Algebra.commutes z _)

theorem pauliModelHom_ι (v : EuclideanSpace ℝ (Fin 3)) :
    pauliModelHom (1 ⊗ₜ ι (negNormSq (EuclideanSpace ℝ (Fin 3))) v) =
      Matrix.toLinAlgEquiv' (pauliModelMap v) := by
  show Matrix.toLinAlgEquiv' _ = _
  erw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, CliffordAlgebra.lift_ι_apply]
  exact fun z _ => Algebra.commutes z _

theorem pauliModelHom_irreducible (W : Submodule ℂ (Fin 2 → ℂ))
    (hW : ∀ a w, w ∈ W → pauliModelHom a w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  refine Or.inr ?_
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hbot
  have flip : ∀ u ∈ W, ![u 1, u 0] ∈ W := fun u hu => by
    have h := W.smul_mem Complex.I
      (hW (1 ⊗ₜ ι (negNormSq _) (EuclideanSpace.single 0 1)) u hu)
    rw [pauliModelHom_ι] at h
    convert h using 1
    ext i
    fin_cases i <;> simp [pauliModelMap, dotProduct, ← mul_assoc]
  have sign : ∀ u ∈ W, ![u 0, -u 1] ∈ W := fun u hu => by
    have h := W.smul_mem Complex.I
      (hW (1 ⊗ₜ ι (negNormSq _) (EuclideanSpace.single 2 1)) u hu)
    rw [pauliModelHom_ι] at h
    convert h using 1
    ext i
    fin_cases i <;> simp [pauliModelMap, dotProduct, ← mul_assoc]
  have h0 : ![w 0, 0] ∈ W := by
    have h := W.smul_mem (1 / 2 : ℂ) (W.add_mem hw (sign w hw))
    convert h using 1
    ext i
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    ring
  have h1 : ![0, w 1] ∈ W := by
    have h := W.smul_mem (1 / 2 : ℂ) (W.sub_mem hw (sign w hw))
    convert h using 1
    ext i
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
    ring
  have e0 : ![(1 : ℂ), 0] ∈ W := by
    by_cases h : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun h' => hw0 (by ext i; fin_cases i <;> simp [h, h'])
      simpa [hw1] using W.smul_mem (w 1)⁻¹ (flip _ h1)
    · simpa [h] using W.smul_mem (w 0)⁻¹ h0
  have e1 : ![(0 : ℂ), 1] ∈ W := by simpa using flip _ e0
  refine Submodule.eq_top_iff'.2 fun u => ?_
  have hu : u = u 0 • ![(1 : ℂ), 0] + u 1 • ![(0 : ℂ), 1] := by
    ext i
    fin_cases i <;> simp
  rw [hu]
  exact W.add_mem (W.smul_mem _ e0) (W.smul_mem _ e1)

/-- The spin representation of `ℝ³` on `ℂ²` with `c(e_j) = -i σ_j`. -/
def pauliModel : SpinRepresentation.{0, 0} (EuclideanSpace ℝ (Fin 3)) where
  Δ := Fin 2 → ℂ
  clifford := pauliModelHom
  nontrivial := inferInstance
  irreducible := pauliModelHom_irreducible

/-- The module of `pauliModel` with the standard Hermitian product. -/
def pauliModelEquiv : pauliModel.Δ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm

theorem pauliModel_clifford_apply (v : EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℂ (Fin 2)) :
    pauliModelEquiv.toLinearMap.comp
        ((pauliModel.clifford (1 ⊗ₜ ι (negNormSq (EuclideanSpace ℝ (Fin 3))) v)).comp
          pauliModelEquiv.symm.toLinearMap) s =
      WithLp.toLp 2 (pauliModelMap v *ᵥ s.ofLp) := by
  show pauliModelEquiv (pauliModelHom _ (pauliModelEquiv.symm s)) = _
  rw [pauliModelHom_ι]
  rfl

/-- The representation `pauliModel` is unitary. -/
theorem pauliModel_skew (v : EuclideanSpace ℝ (Fin 3)) (s t : EuclideanSpace ℂ (Fin 2)) :
    ⟪pauliModelEquiv.toLinearMap.comp
        ((pauliModel.clifford (1 ⊗ₜ ι (negNormSq (EuclideanSpace ℝ (Fin 3))) v)).comp
          pauliModelEquiv.symm.toLinearMap) s, t⟫_ℂ =
      -⟪s, pauliModelEquiv.toLinearMap.comp
        ((pauliModel.clifford (1 ⊗ₜ ι (negNormSq (EuclideanSpace ℝ (Fin 3))) v)).comp
          pauliModelEquiv.symm.toLinearMap) t⟫_ℂ := by
  rw [pauliModel_clifford_apply, pauliModel_clifford_apply]
  simp [PiLp.inner_apply, pauliModelMap, dotProduct, Fin.sum_univ_two]
  ring

end InnerProductSpace.SpinRepresentation

namespace Manifold

open Set

/-- The Levi-Civita coefficients of the coordinate frame vanish. -/
theorem leviCivitaCoeff_stdFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    frameLeviCivitaCoeff isLocalFrameOn_stdFrame i j k x = 0 := by
  simp [frameLeviCivitaCoeff, structureFunction, mlieBracket_stdFrame]

/-- Along the second field of `Manifold.expFrame`, `∇ e₀ = -e₁` and `∇ e₁ = e₀`. -/
theorem leviCivitaCoeff_expFrame_one (j k : Fin 3) (x : Fin 3 → ℝ) :
    frameLeviCivitaCoeff isLocalFrameOn_expFrame 1 j k x =
      if j = 0 ∧ k = 1 then -1 else if j = 1 ∧ k = 0 then 1 else 0 := by
  have h := fun a b => VectorField.mlieBracket_swap_apply (I := 𝓘(ℝ, Fin 3 → ℝ))
    (V := expFrame a) (W := expFrame b) (x := x)
  fin_cases j <;> fin_cases k <;>
    simp [frameLeviCivitaCoeff, structureFunction, h 1 0, h 2 0, h 2 1,
      mlieBracket_expFrame_zero_one, mlieBracket_expFrame_zero_two, mlieBracket_expFrame_one_two,
      IsLocalFrameOn.coeff_self isLocalFrameOn_expFrame (mem_univ x)]
  norm_num

end Manifold
