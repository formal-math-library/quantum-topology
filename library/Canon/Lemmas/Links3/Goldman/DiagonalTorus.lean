import Canon.Lemmas.Links3.Goldman.FoxChain
import Canon.Lemmas.Links3.Goldman.SpecialLinearTrace
import Canon.Published3.Goldman.TraceVariation

/-!
# A diagonal representation of the group of the torus

The representation of `ℤ × ℤ` in `SL(2, ℂ)` that sends the first generator to the diagonal matrix
with the entries `2` and `1 / 2` has the cocycle `(k, l) ↦ k X`, where `X` is the diagonal matrix
with the entries `1` and `-1`.

## Main results

* `Published3.cupPairing_zero`: the cup product with the cochain zero.
* `Published3.cupPairing_torus`: the cup product of two cochains on a torus.
* `Published3.SpecialLinear.diagonalCocycle_mul`: the cocycle.
-/

open Matrix
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published3

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G))

/-- The cup product with the cochain zero. -/
theorem cupPairing_zero {π : Type*} [Group π] (φ : π →* G) (c : π × π →₀ ℤ)
    (u : π → GroupLieAlgebra I G) : Goldman.cupPairing I B φ c u 0 = 0 := by
  simp [Goldman.cupPairing]

open scoped commutatorElement in
/-- The cup product of two cochains on the torus. -/
theorem cupPairing_torus (φ : Multiplicative (ℤ × ℤ) →* G)
    {u v : Multiplicative (ℤ × ℤ) → GroupLieAlgebra I G} (hu : u 1 = 0) :
    Goldman.cupPairing I B φ (surfaceFundamentalCycle (fun _ : Fin 1 => Multiplicative.ofAdd (1, 0))
        fun _ => Multiplicative.ofAdd (0, 1)) u v =
      B (u (.ofAdd (1, 0)))
          (LieGroup.adRepresentation I G (φ (.ofAdd (1, 0))) (v (.ofAdd (0, 1)))) -
        B (u (.ofAdd (0, 1)))
          (LieGroup.adRepresentation I G (φ (.ofAdd (0, 1))) (v (.ofAdd (1, 0)))) := by
  have hc (x y : Multiplicative (ℤ × ℤ)) : ⁅x, y⁆ = 1 := (Commute.all x y).commutator_eq
  refine (linearCombination_surfaceFundamentalCycle _ _ fun xy =>
    B (u xy.1) (LieGroup.adRepresentation I G (φ xy.1) (v xy.2))).trans ?_
  rw [Fin.sum_univ_one]
  simp [hc, hu]

end

namespace SpecialLinear

open scoped Matrix.Norms.L2Operator

attribute [local instance] chartedSpace lieGroup

/-- The diagonal matrix with the entries `2` and `1 / 2`. -/
def diagonalMatrix : SL(2, ℂ) :=
  ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

/-- The representation that sends the first generator to this matrix. -/
def diagonalTorus : Multiplicative (ℤ × ℤ) →* SL(2, ℂ) :=
  (zpowersHom _ diagonalMatrix).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ))

theorem diagonalTorus_ofAdd : diagonalTorus (.ofAdd (1, 0)) = diagonalMatrix := by
  simp [diagonalTorus]

/-- The diagonal matrix with the entries `1` and `-1`. -/
def diagonalVector : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by
    show (_ : Matrix (Fin 2) (Fin 2) ℂ).trace = 0
    simp [trace_fin_two]⟩

/-- The representation fixes the diagonal matrices of trace zero. -/
theorem conj_diagonalVector (x : Multiplicative (ℤ × ℤ)) :
    (diagonalTorus x).1 * diagonalVector.1 * (diagonalTorus x)⁻¹.1 = diagonalVector.1 := by
  have h : Commute diagonalVector.1 (SpecialLinearGroup.toGL diagonalMatrix).1 := by
    show (!![1, 0; 0, -1] * !![2, 0; 0, 1 / 2] : M₂) = !![2, 0; 0, 1 / 2] * !![1, 0; 0, -1]
    simp
  have h1 : (diagonalTorus x).1 = (SpecialLinearGroup.toGL diagonalMatrix ^ x.toAdd.1).1 := by
    rw [← map_zpow]
    rfl
  have h2 : (diagonalTorus x).1 * (diagonalTorus x)⁻¹.1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel (diagonalTorus x))
  rw [h1, ← (h.units_zpow_right x.toAdd.1).eq, ← h1, mul_assoc, h2, mul_one]

/-- The cocycle of the first coordinate. -/
def diagonalCocycle (x : Multiplicative (ℤ × ℤ)) : GroupLieAlgebra 𝓘(ℝ, Traceless) SL(2, ℂ) :=
  x.toAdd.1 • ofSl diagonalVector

theorem diagonalCocycle_mul (x y : Multiplicative (ℤ × ℤ)) : diagonalCocycle (x * y) =
    diagonalCocycle x +
      LieGroup.adRepresentation 𝓘(ℝ, Traceless) SL(2, ℂ) (diagonalTorus x) (diagonalCocycle y) := by
  revert x y
  refine cocycle_iff.2 fun x y => ?_
  rw [diagonalCocycle, diagonalCocycle, diagonalCocycle, map_zsmul, map_zsmul, map_zsmul,
    toMatrix_ofSl, mul_smul_comm, smul_mul_assoc, conj_diagonalVector, ← add_smul, toAdd_mul,
    Prod.fst_add]

theorem diagonalCocycle_one : diagonalCocycle 1 = 0 :=
  zero_smul ℤ _

theorem diagonalCocycle_fst : diagonalCocycle (.ofAdd (1, 0)) = ofSl diagonalVector :=
  one_smul ℤ _

theorem diagonalCocycle_snd : diagonalCocycle (.ofAdd (0, 1)) = 0 :=
  zero_smul ℤ _

/-- The derivative of the trace in the direction of the cocycle. -/
theorem equivariantDifferential_diagonal :
    realTrace.equivariantDifferential (diagonalTorus (.ofAdd (1, 0)))
      (diagonalCocycle (.ofAdd (1, 0))) = 3 := by
  rw [diagonalTorus_ofAdd, diagonalCocycle_fst]
  refine (equivariantDifferential_realTrace diagonalMatrix
    (⟨diagonalVector.1, diagonalVector.2⟩ : Traceless)).trans ?_
  simp [diagonalMatrix, diagonalVector, trace_fin_two]
  norm_num

/-- The representation fixes the vector of the cocycle. -/
theorem adRepresentation_diagonalVector (x : Multiplicative (ℤ × ℤ)) :
    LieGroup.adRepresentation 𝓘(ℝ, Traceless) SL(2, ℂ) (diagonalTorus x) (ofSl diagonalVector) =
      ofSl diagonalVector :=
  Subtype.ext ((adRepresentation_apply (diagonalTorus x)
    (⟨diagonalVector.1, diagonalVector.2⟩ : Traceless)).trans (conj_diagonalVector x))

/-- The variation of the trace at the image of the first generator. -/
theorem ofSl_traceVariation : ofSl (traceVariation (diagonalTorus (.ofAdd (1, 0)))) =
    (3 / 4 : ℝ) • ofSl diagonalVector := by
  rw [diagonalTorus_ofAdd]
  refine Subtype.ext (?_ : diagonalMatrix.1 - (diagonalMatrix.1.trace / Fintype.card (Fin 2)) • 1 =
    (3 / 4 : ℝ) • diagonalVector.1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalMatrix, diagonalVector, trace_fin_two] <;> norm_num

theorem traceForm_diagonalVector :
    traceForm.form (ofSl diagonalVector) (ofSl diagonalVector) = 4 := by
  show 2 * (diagonalVector.1 * diagonalVector.1).trace.re = 4
  simp [diagonalVector, trace_fin_two]
  norm_num

end SpecialLinear

end Published3
