/-
Von Neumann algebras of complex matrices, given as commutants.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Von Neumann algebras of complex matrices

Two examples of von Neumann algebras on a finite-dimensional Hilbert space: the diagonal matrices,
and the square matrices `m` of size `n` that act on `ℂⁿ ⊗ ℂⁿ` by `m ⊗ 1`.
-/

namespace Published2.MatrixCommutant

open Matrix
open scoped InnerProductSpace Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The von Neumann algebra of the matrices that commute with those of a set `S` and with their
adjoints. -/
noncomputable def commutant (S : Set (Matrix n n ℂ)) : VonNeumannAlgebra (EuclideanSpace ℂ n) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) '' S)
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

theorem mem_commutant {S : Set (Matrix n n ℂ)} {X : Matrix n n ℂ} :
    toEuclideanCLM (n := n) (𝕜 := ℂ) X ∈ commutant S ↔
      ∀ A ∈ S, A * X = X * A ∧ Aᴴ * X = X * Aᴴ := by
  show _ ∈ StarSubalgebra.centralizer ℂ _ ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_image, ← map_star, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- Every operator of a von Neumann algebra on `ℂⁿ` is a matrix. -/
theorem forall_mem_iff {M : VonNeumannAlgebra (EuclideanSpace ℂ n)}
    {P : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) → Prop} :
    (∀ x ∈ M, P x) ↔ ∀ X : Matrix n n ℂ, toEuclideanCLM (n := n) (𝕜 := ℂ) X ∈ M →
      P (toEuclideanCLM (n := n) (𝕜 := ℂ) X) :=
  ((toEuclideanCLM (n := n) (𝕜 := ℂ)).surjective.forall (p := fun x => x ∈ M → P x))

/-- The square matrices `m` of size `n`, acting on `ℂⁿ ⊗ ℂⁿ` by `m ⊗ 1`. -/
noncomputable def leftMatrices (n : Type*) [Fintype n] [DecidableEq n] :
    VonNeumannAlgebra (EuclideanSpace ℂ (n × n)) :=
  commutant (Set.range fun a : Matrix n n ℂ => (1 : Matrix n n ℂ) ⊗ₖ a)

theorem mem_leftMatrices {X : Matrix (n × n) (n × n) ℂ} :
    toEuclideanCLM (n := n × n) (𝕜 := ℂ) X ∈ leftMatrices n ↔
      ∃ m : Matrix n n ℂ, X = m ⊗ₖ (1 : Matrix n n ℂ) := by
  rw [leftMatrices, mem_commutant, Set.forall_mem_range]
  constructor
  · intro h
    have key : ∀ i j k l l', X (i, l) (j, l') = if l = l' then X (i, k) (j, k) else 0 := by
      intro i j k l l'
      have e := congrFun (congrFun (h (single k l 1)).1 (i, k)) (j, l')
      simpa [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, single_apply,
        ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using e
    refine ⟨of fun i j => X (i, i) (j, i), ?_⟩
    ext ⟨i, l⟩ ⟨j, l'⟩
    rw [key i j i l l', kroneckerMap_apply, one_apply, of_apply, mul_ite, mul_one, mul_zero]
  · rintro ⟨m, rfl⟩ a
    simp [conjTranspose_kronecker, ← mul_kronecker_mul]

/-- The vector `∑ cᵢ eᵢ ⊗ eᵢ` of `ℂⁿ ⊗ ℂⁿ`. -/
noncomputable def pairing (c : n → ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then c p.1 else 0

theorem norm_pairing_sq (c : n → ℂ) : ‖pairing c‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [pairing]
  · intro j _ hj
    simp [pairing, hj.symm]
  · simp

theorem left_pairing (m : Matrix n n ℂ) (c : n → ℂ) (i k : n) :
    toEuclideanCLM (n := n × n) (𝕜 := ℂ) (m ⊗ₖ (1 : Matrix n n ℂ)) (pairing c) (i, k) =
      m i k * c k := by
  rw [ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, pairing, one_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k] <;> simp +contextual [eq_comm]
  · intro j _ hj
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : k = l
    · subst hl
      simp [hj]
    · simp [hl]
  · simp

/-- The value of the vector functional of `∑ cᵢ eᵢ ⊗ eᵢ` at a product of two matrices. -/
theorem inner_pairing (m m' : Matrix n n ℂ) (c : n → ℂ) :
    ⟪pairing c, (toEuclideanCLM (n := n × n) (𝕜 := ℂ) (m ⊗ₖ (1 : Matrix n n ℂ)) *
        toEuclideanCLM (n := n × n) (𝕜 := ℂ) (m' ⊗ₖ (1 : Matrix n n ℂ))) (pairing c)⟫_ℂ =
      ∑ i, (‖c i‖ ^ 2 : ℝ) * ∑ j, m i j * m' j i := by
  rw [← map_mul, ← mul_kronecker_mul, one_mul, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [left_pairing, mul_apply, show (pairing c) (i, i) = c i from if_pos rfl, RCLike.inner_apply,
      mul_assoc, Complex.mul_conj']
    push_cast
    ring
  · intro k _ hk
    simp [pairing, hk.symm]
  · simp

/-- The vector functional of `∑ cᵢ eᵢ ⊗ eᵢ` is a trace exactly when the `cᵢ` all have one length. -/
theorem inner_pairing_comm_iff (c : n → ℂ) :
    (∀ x ∈ leftMatrices n, ∀ y ∈ leftMatrices n,
      ⟪pairing c, (x * y) (pairing c)⟫_ℂ = ⟪pairing c, (y * x) (pairing c)⟫_ℂ) ↔
      ∀ i j, ‖c i‖ = ‖c j‖ := by
  simp only [forall_mem_iff, mem_leftMatrices]
  constructor
  · intro h i j
    have e := h _ ⟨single i j 1, rfl⟩ _ ⟨single j i 1, rfl⟩
    rw [inner_pairing, inner_pairing] at e
    simp only [single_apply, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at e
    have e' : ‖c i‖ ^ 2 = ‖c j‖ ^ 2 := by exact_mod_cast e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'
  · rintro h _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
    rw [inner_pairing, inner_pairing]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h i j, mul_comm (m j i)]

/-- The vector `∑ cᵢ eᵢ ⊗ eᵢ` is separating exactly when no `cᵢ` vanishes. -/
theorem eq_zero_of_pairing_iff (c : n → ℂ) :
    (∀ x ∈ leftMatrices n, x (pairing c) = 0 → x = 0) ↔ ∀ i, c i ≠ 0 := by
  simp only [forall_mem_iff, mem_leftMatrices]
  constructor
  · intro h i hi
    have e := h _ ⟨single i i 1, rfl⟩ (by
      ext ⟨j, k⟩
      rw [left_pairing]
      by_cases hk : i = k
      · subst hk
        simp [hi]
      · simp [hk])
    have e' := (toEuclideanCLM (n := n × n) (𝕜 := ℂ)).injective (e.trans (map_zero _).symm)
    simpa [kroneckerMap_apply] using congrFun (congrFun e' (i, i)) (i, i)
  · rintro h _ ⟨m, rfl⟩ e
    have hm : m = 0 := by
      ext i k
      have := congrArg (fun v : EuclideanSpace ℂ (n × n) => v (i, k)) e
      simp only [left_pairing] at this
      exact (mul_eq_zero.mp this).resolve_right (h k)
    rw [hm, zero_kronecker, map_zero]

/-- The diagonal matrices. -/
noncomputable def diagonalMatrices (n : Type*) [Fintype n] [DecidableEq n] :
    VonNeumannAlgebra (EuclideanSpace ℂ n) :=
  commutant (Set.range (diagonal : (n → ℂ) → Matrix n n ℂ))

theorem mem_diagonalMatrices {X : Matrix n n ℂ} :
    toEuclideanCLM (n := n) (𝕜 := ℂ) X ∈ diagonalMatrices n ↔ ∃ d : n → ℂ, X = diagonal d := by
  rw [diagonalMatrices, mem_commutant, Set.forall_mem_range]
  constructor
  · intro h
    refine ⟨fun i => X i i, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · have e := congrFun (congrFun (h (Pi.single i 1)).1 i) j
      simpa [diagonal_mul, mul_diagonal, hij, Ne.symm hij] using e
  · rintro ⟨d, rfl⟩ a
    simp [diagonal_conjTranspose, mul_comm]

/-- Diagonal matrices commute. -/
theorem mul_comm_of_mem_diagonalMatrices {x y : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (hx : x ∈ diagonalMatrices n) (hy : y ∈ diagonalMatrices n) : x * y = y * x := by
  obtain ⟨X, rfl⟩ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).surjective x
  obtain ⟨Y, rfl⟩ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).surjective y
  obtain ⟨d, rfl⟩ := mem_diagonalMatrices.mp hx
  obtain ⟨d', rfl⟩ := mem_diagonalMatrices.mp hy
  rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp_rw [mul_comm]

/-- A vector is separating for the diagonal matrices exactly when none of its coordinates
vanishes. -/
theorem eq_zero_of_diagonal_iff (ξ : EuclideanSpace ℂ n) :
    (∀ x ∈ diagonalMatrices n, x ξ = 0 → x = 0) ↔ ∀ i, ξ i ≠ 0 := by
  simp only [forall_mem_iff, mem_diagonalMatrices]
  have key : ∀ (d : n → ℂ) i, toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d) ξ i = d i * ξ i :=
    fun d i => by rw [ofLp_toEuclideanCLM, mulVec_diagonal]
  constructor
  · intro h i hi
    have e := h _ ⟨Pi.single i 1, rfl⟩ (by
      ext j
      rw [key]
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj])
    have e' := (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective (e.trans (map_zero _).symm)
    simpa using congrFun (congrFun e' i) i
  · rintro h _ ⟨d, rfl⟩ e
    have hd : d = 0 := by
      funext i
      have := congrArg (fun v : EuclideanSpace ℂ n => v i) e
      simp only [key] at this
      exact (mul_eq_zero.mp this).resolve_right (h i)
    rw [hd, diagonal_zero', map_zero]

end Published2.MatrixCommutant
