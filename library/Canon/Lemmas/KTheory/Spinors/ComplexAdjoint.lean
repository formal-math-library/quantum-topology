/-
Spinors of the complexified adjoint representation of a group of unitary matrices.
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.Spinors.Complex

/-!
# Spinors of the complexified adjoint representation

Every group of unitary matrices, simply connected or not, has spinors of the space of all matrices
and of two copies of its Lie algebra, on which it acts by conjugation: both are unitary
representations.

## Main results

* `KTheory.Spinors.exists_coordinates`: orthonormal coordinates from an embedding into an inner
  product space.
* `KTheory.Spinors.nonempty_spinorModule_matrices`: the matrices.
* `KTheory.Spinors.nonempty_spinorModule_adjoint_prod`: two copies of the Lie algebra.
-/

noncomputable section

open Matrix Module

namespace KTheory.Spinors

/-- Orthonormal coordinates of a space embedded in an inner product space. -/
theorem exists_coordinates {V E : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ι : V →ₗ[ℝ] E) (hι : Function.Injective ι)
    {p : ℕ} (hp : finrank ℝ V = p) :
    ∃ e : V ≃ₗ[ℝ] (Fin p → ℝ), ∀ v, e v ⬝ᵥ e v = ‖ι v‖ ^ 2 := by
  let r := LinearEquiv.ofInjective ι hι
  have hrank : finrank ℝ (LinearMap.range ι) = p := by rw [← r.finrank_eq, hp]
  let B := (stdOrthonormalBasis ℝ (LinearMap.range ι)).reindex (finCongr hrank)
  refine ⟨r.trans (B.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin p → ℝ))), fun v => ?_⟩
  rw [show ‖ι v‖ = ‖B.repr (r v)‖ from (B.repr.norm_map (r v)).symm,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The embedding of the matrices in Euclidean space. -/
def toEuclidean : MatrixConj G →ₗ[ℝ] EuclideanSpace ℂ (n × n) where
  toFun A := WithLp.toLp 2 fun ij => A.out ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- It preserves squared lengths. -/
theorem norm_toEuclidean_sq (A : MatrixConj G) : ‖toEuclidean A‖ ^ 2 = MatrixConj.form A := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, MatrixConj.form]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (Complex.normSq_eq_norm_sq _).symm

/-- It is injective. -/
theorem toEuclidean_injective : Function.Injective (toEuclidean (G := G)) := fun _ _ h =>
  Matrix.ext fun i j => congrFun (congrArg WithLp.ofLp h) (i, j)

/-- Conjugation by unitary matrices preserves the squared length. -/
theorem form_smul (g : G) (A : MatrixConj G) : MatrixConj.form (g • A) = MatrixConj.form A := by
  have key : ∀ M : Matrix n n ℂ, ((∑ i, ∑ j, Complex.normSq (M i j) : ℝ) : ℂ) = (Mᴴ * M).trace :=
    fun M => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
      exact Finset.sum_comm
  refine Complex.ofReal_injective ?_
  rw [MatrixConj.form, MatrixConj.form, key, key]
  set U := toMatrix G g
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 (g : Matrix.unitaryGroup n ℂ).2
  show ((U * A.out * Uᴴ)ᴴ * (U * A.out * Uᴴ)).trace = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    show U * (A.outᴴ * Uᴴ) * (U * A.out * Uᴴ) = U * (A.outᴴ * (Uᴴ * U) * A.out * Uᴴ) by
      noncomm_ring, hU, mul_one, Matrix.trace_mul_comm, mul_assoc, hU, mul_one]

/-- **Spinors of the matrices**, on which a group of unitary matrices acts by conjugation. -/
theorem nonempty_spinorModule_matrices :
    Nonempty (SpinorModule G (MatrixConj G) MatrixConj.form) := by
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  let E : Matrix n n ℂ ≃ₗ[ℂ] (Fin (Fintype.card (n × n)) → ℂ) :=
    (LinearEquiv.curry ℂ ℂ n n).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin (n × n)).symm)
  let e : MatrixConj G ≃ₗ[ℝ] (Fin (Fintype.card (n × n)) → ℂ) := E.restrictScalars ℝ
  have he : ∀ A, MatrixConj.form A = linesNorm (e A) := fun A => by
    refine (Fintype.sum_prod_type' fun i j => Complex.normSq (A.out i j)).symm.trans ?_
    exact Fintype.sum_equiv (Fintype.equivFin (n × n)) _ _ fun p =>
      (Complex.normSq_eq_norm_sq _).trans (congrArg (fun x : n × n => ‖A.out x.1 x.2‖ ^ 2)
        ((Fintype.equivFin (n × n)).symm_apply_apply p).symm)
  refine nonempty_spinorModule_of_unitary e he fun g => ?_
  let C : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    LinearMap.mulRight ℂ (star (toMatrix G g)) ∘ₗ LinearMap.mulLeft ℂ (toMatrix G g)
  have hC : ∀ A, e (g • A) =
      LinearMap.toMatrix' (E.toLinearMap ∘ₗ C ∘ₗ E.symm.toLinearMap) *ᵥ e A := fun A => by
    refine Eq.trans ?_ (LinearMap.toMatrix'_mulVec _ (E A.out)).symm
    exact congrArg E (congrArg C (E.symm_apply_apply A.out).symm)
  refine ⟨_, mem_unitaryGroup_of_linesNorm fun z => ?_, hC⟩
  obtain ⟨A, rfl⟩ := e.surjective z
  rw [← hC, ← he, ← he, form_smul]

/-- **Spinors of the complexified adjoint representation** of a group of unitary matrices. -/
theorem nonempty_spinorModule_adjoint_prod :
    Nonempty (SpinorModule G (AdjointSpace G × AdjointSpace G) fun v =>
      MatrixConj.form v.1.out + MatrixConj.form v.2.out) := by
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : FiniteDimensional ℝ (MatrixConj G) :=
    inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : FiniteDimensional ℝ (AdjointSpace G) :=
    inferInstanceAs (FiniteDimensional ℝ (adjointSubspace G))
  let out : AdjointSpace G →ₗ[ℝ] MatrixConj G := (adjointSubspace G).subtype
  obtain ⟨e, he⟩ := exists_coordinates (toEuclidean (G := G) ∘ₗ out)
    (fun A B h => Subtype.ext (toEuclidean_injective h)) (p := finrank ℝ (AdjointSpace G)) rfl
  have hf : ∀ g : G, ∃ f : AdjointSpace G →ₗ[ℝ] AdjointSpace G, ∀ A, f A = g • A := fun g => by
    refine ⟨⟨⟨fun A => g • A, fun A B => Subtype.ext ?_⟩, fun r A => Subtype.ext ?_⟩, fun _ => rfl⟩
    · change toMatrix G g * (A.out.out + B.out.out) * star (toMatrix G g) = _
      rw [mul_add, add_mul]
      rfl
    · change toMatrix G g * (r • A.out.out) * star (toMatrix G g) = _
      rw [mul_smul_comm, smul_mul_assoc]
      rfl
  have hq : ∀ A : AdjointSpace G, MatrixConj.form A.out = e A ⬝ᵥ e A := fun A =>
    ((he A).trans (norm_toEuclidean_sq A.out)).symm
  exact nonempty_spinorModule_complexification e hq (fun g A => form_smul g A.out) hf

end KTheory.Spinors

end
