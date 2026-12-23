/-
Tuples of matrices in SL₂ as points of the moduli algebra at q = 1.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.SLTwoAction

/-!
# Tuples in `SL₂` as points of the moduli algebra at `q = 1`

At `q = 1` every tuple `A i`, `B i` of matrices in `SL(2, ℂ)` is a point of the moduli algebra of
the surface of genus `g`: the loops `a i`, `b i` take the values `A i`, `B i`, and the boundary the
value `∏ B i * (A i)⁻¹ * (B i)⁻¹ * A i`.

* `FurtherTheory.exists_slTwoPoint`: the point, on all objects.
* `FurtherTheory.exists_slTwoPoint_vector`: its values on the vector representation, and when the
  boundary acts trivially.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization
open scoped MatrixGroups

noncomputable section

-- the endomorphisms of a tensor product are a module two classes deep
set_option maxSynthPendingDepth 3

namespace FurtherTheory

open QuantumGroup.ReductiveDatum (sl2)

variable {g : ℕ} (A B : Fin g → SL(2, ℂ))

/-- The value of a loop for a tuple of matrices. -/
def tupleValue : SurfaceLoop g → SL(2, ℂ)
  | .a i => A i
  | .aInv i => (A i)⁻¹
  | .b i => B i
  | .bInv i => (B i)⁻¹

/-- **The tuples in `SL(2, ℂ)` are points of the moduli algebra at `q = 1`.** -/
theorem exists_slTwoPoint : ∃ φ : moduliAlgebra slTwoClassical g →ₐ[ℂ] ℂ,
    (∀ l V, matrixValue φ (loopMatrix slTwoClassical g l V) =
      slTwoAction V (tupleValue A B l)) ∧
    ∀ V, matrixValue φ (momentMatrix slTwoClassical g V) =
      slTwoAction V (List.ofFn fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod := by
  have key : ∃ φ : moduliAlgebra slTwoClassical g →ₐ[ℂ] ℂ, ∀ l V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix slTwoClassical g l V) =
        slTwoAction V (tupleValue A B l) ⊗ₜ[ℂ] 1 := by
    refine exists_classicalPoint slTwoClassical rMatrix_slTwo_one
      (fun l V => slTwoAction V (tupleValue A B l) ⊗ₜ[ℂ] 1) ?_ ?_ ?_ ?_
    · intro l V hV _
      rw [slTwoAction_of_trivial V hV, Algebra.TensorProduct.one_def]
    · intro l V W f
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) (comp_slTwoAction f _)
    · intro l V W
      let T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) → Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] ℂ :=
        fun X => X ⊗ₜ[ℂ] 1
      refine (congrArg T (slTwoAction_tensorObj V W (tupleValue A B l))).trans ?_
      simp only [T, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact congrArg T (TensorProduct.ext' fun v w => rfl)
    · intro l V
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul]
      cases l <;> simp [tupleValue, SurfaceLoop.inv, ← Algebra.TensorProduct.one_def]
  obtain ⟨φ, hφ⟩ := key
  have hl : ∀ l V, matrixValue φ (loopMatrix slTwoClassical g l V) =
      slTwoAction V (tupleValue A B l) := fun l V => by
    rw [matrixValue, AlgHom.comp_apply, hφ]
    simp
  refine ⟨φ, hl, fun V => ?_⟩
  rw [momentMatrix, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, handleMatrix, twistSqInv_slTwo_one,
    ← Algebra.TensorProduct.one_def, one_mul, map_mul, hl, tupleValue]

/-- **The value of a tuple on the vector representation**, and the boundary: it acts trivially on
every object exactly when the product of the commutators is `1`. -/
theorem exists_slTwoPoint_vector : ∃ φ : moduliAlgebra slTwoClassical g →ₐ[ℂ] ℂ,
    (∀ i, (show Module.End ℂ (Fin 2 → ℂ) from
      matrixValue φ (loopMatrix slTwoClassical g (.a i) slTwoVector)) = Matrix.toLin' (A i).1) ∧
    (∀ i, (show Module.End ℂ (Fin 2 → ℂ) from
      matrixValue φ (loopMatrix slTwoClassical g (.b i) slTwoVector)) = Matrix.toLin' (B i).1) ∧
    ((∀ V, matrixValue φ (momentMatrix slTwoClassical g V) = 1) ↔
      (List.ofFn fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod = 1) := by
  obtain ⟨φ, hl, hm⟩ := exists_slTwoPoint A B
  refine ⟨φ, fun i => ?_, fun i => ?_, fun h => ?_, fun h V => ?_⟩
  · exact (hl (.a i) slTwoVector).trans (slTwoAction_slTwoVector (A i))
  · exact (hl (.b i) slTwoVector).trans (slTwoAction_slTwoVector (B i))
  · have h1 := ((slTwoAction_slTwoVector _).symm.trans ((hm slTwoVector).symm.trans
      (h slTwoVector)))
    refine Subtype.ext (Matrix.toLin'.injective (h1.trans ?_))
    exact Matrix.toLin'_one.symm
  · rw [hm, h, map_one]

end FurtherTheory

end
