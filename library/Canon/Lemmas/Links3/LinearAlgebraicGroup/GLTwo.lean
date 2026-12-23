/-
The Lie algebra of the group of invertible matrices of size two: its diagonal matrices, its positive
root vectors and its action on column vectors.
-/
import Canon.Lemmas.LinearAlgebraicGroup.Diagonal
import Canon.Lemmas.LinearAlgebraicGroup.ExteriorWeights
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.Published3.LinearAlgebraicGroup.DiagonalTorus
import Canon.Published3.LinearAlgebraicGroup.Integrable

/-!
# The group of invertible matrices of size two

Let `T` be the torus of diagonal matrices in `GL 2 ℂ`, and let `x` be an element of its Lie algebra
whose first entry has the greater real part.

* `Published3.LinearAlgebraicGroup.isIntegrable_definingHom`: the action of the Lie algebra of a
  group of matrices on column vectors is integrable.
* `Published3.LinearAlgebraicGroup.GLTwo.diagonalSingle`: the diagonal matrices with one entry `1`.
* `Published3.LinearAlgebraicGroup.GLTwo.upperRoot`: the root `h ↦ h₀₀ - h₁₁`, with root vector
  `upperVector`.
* `Published3.LinearAlgebraicGroup.GLTwo.apply_eq_zero`: a root vector whose root has positive real
  part at `x` has no entry but that above the diagonal.
-/

namespace Published3.LinearAlgebraicGroup

open _root_.LinearAlgebraicGroup

section Defining

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The action of a group of matrices on column vectors is rational. -/
theorem isRational_definingRep (G : Subgroup (GL n ℂ)) : IsRational G (definingRep G) := by
  intro v φ
  refine ⟨∑ i, ∑ j, (v j * φ (fun k => if i = k then 1 else 0)) •
    fun g : GL n ℂ => (g : Matrix n n ℂ) i j, sum_mem fun i _ => sum_mem fun j _ =>
      Subalgebra.smul_mem _ (entry_mem_regularFunctions ℂ i j) _, fun g => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ φ]
  simp only [definingRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The action of the Lie algebra of a group of matrices on column vectors is integrable. -/
theorem isIntegrable_definingHom (G : Subgroup (GL n ℂ)) : IsIntegrable G (definingHom G) :=
  ⟨definingRep G, isRational_definingRep G, isDifferential_definingRep⟩

end Defining

namespace GLTwo

open scoped Matrix.Norms.L2Operator

attribute [local instance] LieRing.ofAssociativeRing

/-- Every matrix of size two lies in the Lie algebra. -/
theorem mem_lieAlgebra (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
  LieSubalgebra.subset_lieSpan fun t =>
    ⟨(Matrix.isUnit_exp (t • A)).unit, Subgroup.mem_top _, rfl⟩

/-- The diagonal matrix with one entry `1`, in the Lie algebra of the torus. -/
def diagonalSingle (i : Fin 2) :
    lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ) :=
  ⟨⟨Matrix.diagonal (Pi.single i 1), mem_lieAlgebra _⟩, LieSubalgebra.subset_lieSpan fun t =>
    ⟨(Matrix.isUnit_exp (t • Matrix.diagonal (Pi.single i 1))).unit, by
      change (NormedSpace.exp (t • Matrix.diagonal (Pi.single i (1 : ℂ)))).IsDiag
      rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
      exact Matrix.isDiag_diagonal _, rfl⟩⟩

/-- The matrices of the Lie algebra of the torus are diagonal. -/
theorem isDiag (h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)) :
    h.1.1.IsDiag := by
  have h1 := isDiag_conj_of_mem_lieAlgebra (P := 1) isClosed_zariskiTopology_setOf_isDiag
    (T := diagonalTorus (Fin 2) ℂ) (fun t ht => by rwa [one_mul, inv_one, mul_one]) h.2
  simpa using h1

/-- The bracket with a diagonal matrix, entry by entry. -/
theorem lie_apply (h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ))
    (e : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ))) (i j : Fin 2) :
    ⁅h.1, e⁆.1 i j = (h.1.1 i i - h.1.1 j j) * e.1 i j := by
  rw [LieSubalgebra.coe_bracket, ← (isDiag h).diagonal_diag, Ring.lie_def, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq]
  ring

/-- The root `h ↦ h₀₀ - h₁₁`. -/
def upperRoot :
    Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)) :=
  (Matrix.entryLinearMap ℂ ℂ 0 0 - Matrix.entryLinearMap ℂ ℂ 1 1) ∘ₗ
    (lieAlgebra ⊤).toSubmodule.subtype ∘ₗ (lieSubalgebra ⊤ _).toSubmodule.subtype

theorem upperRoot_apply
    (h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)) :
    upperRoot h = h.1.1 0 0 - h.1.1 1 1 :=
  rfl

/-- The root vector with one entry `1`, above the diagonal. -/
def upperVector : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
  ⟨Matrix.single 0 1 1, mem_lieAlgebra _⟩

theorem lie_upperVector
    (h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)) :
    ⁅h.1, upperVector⁆ = upperRoot h • upperVector := by
  ext i j
  rw [lie_apply, upperRoot_apply]
  fin_cases i <;> fin_cases j <;> simp [upperVector]

theorem isRootOf_upperRoot :
    (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)).IsRootOf ⊤
      upperRoot := by
  refine ⟨fun h1 => ?_, upperVector, trivial, fun h1 => ?_, lie_upperVector⟩
  · have h2 := upperRoot_apply (diagonalSingle 0)
    simp [h1, diagonalSingle] at h2
  · have h2 := congrArg (fun A : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) => A.1 0 1) h1
    simp [upperVector] at h2

/-- The root of a root vector with a given entry that is not zero is a difference of two entries. -/
theorem root_apply {α : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ))
      (diagonalTorus (Fin 2) ℂ))} {e : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ))}
    (he : ∀ h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ),
      ⁅h.1, e⁆ = α h • e) {i j : Fin 2} (hij : e.1 i j ≠ 0)
    (h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)) :
    α h = h.1.1 i i - h.1.1 j j :=
  (mul_right_cancel₀ hij (by rw [← lie_apply, he]; rfl)).symm

/-- The positive root vectors, for an element whose first entry has the greater real part, have
only one entry that is not zero, above the diagonal. -/
theorem apply_eq_zero {x : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ)}
    (hx : (x.1.1 1 1).re < (x.1.1 0 0).re)
    {α : Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ))}
    {e : lieAlgebra (⊤ : Subgroup (GL (Fin 2) ℂ))} (h0 : 0 < (α x).re)
    (he : ∀ h : lieSubalgebra (⊤ : Subgroup (GL (Fin 2) ℂ)) (diagonalTorus (Fin 2) ℂ),
      ⁅h.1, e⁆ = α h • e) (i j : Fin 2) (hij : ¬ (i = 0 ∧ j = 1)) : e.1 i j = 0 := by
  by_contra hne
  rw [root_apply he hne, Complex.sub_re] at h0
  fin_cases i <;> fin_cases j <;> simp_all
  linarith

end GLTwo

end Published3.LinearAlgebraicGroup
