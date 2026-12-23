/-
Vector fields of matrices on a chart of a product of Grassmannians.
-/
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.Derivation.Lie

/-!
# Vector fields of matrices on a chart of a product of Grassmannians

A subspace complementary to `k^κ` in `k^(ι ⊕ κ)` is the row span of `(1 | Y)` for one matrix `Y`.
An invertible matrix `G` sends it to that of `(G₁₁ + Y G₂₁)⁻¹ (G₁₂ + Y G₂₂)`, where the inverse
exists. So a matrix `A` gives the derivation `Y ↦ A₁₂ + Y A₂₂ - A₁₁ Y - Y A₂₁ Y` of the polynomial
algebra in the entries of `Y`, on a product of such charts a family of these.

## Main definitions

* `GrassmannianChart.genericBlock`: the matrix of coordinates.
* `GrassmannianChart.blockField`: the derivation of a family of matrices.

## Main results

* `GrassmannianChart.lie_blockField`: the commutator is the field of the commutator.
* `GrassmannianChart.constantCoeff_blockField`: the value at the origin.
* `GrassmannianChart.derivation_apply_algHom`: along a family of matrices `G` with `δ G = G A`,
  differentiation is the field of `A`.
-/

noncomputable section

open MvPolynomial Matrix

namespace GrassmannianChart

variable {k : Type*} [CommRing k] {J : Type*} {ι κ : J → Type*}
  [∀ j, Fintype (ι j)] [∀ j, Fintype (κ j)]

variable (k) in
/-- The matrix of the coordinates of one factor. -/
def genericBlock (j : J) : Matrix (ι j) (κ j) (MvPolynomial (Σ j, ι j × κ j) k) :=
  Matrix.of fun a b => X ⟨j, a, b⟩

/-- The velocity of the coordinates along a matrix. -/
def velocity (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) (j : J) :
    Matrix (ι j) (κ j) (MvPolynomial (Σ j, ι j × κ j) k) :=
  let c : k →+* MvPolynomial (Σ j, ι j × κ j) k := C
  let Y := genericBlock k j
  ((A j).toBlocks₁₂.map c + (Y * (A j).toBlocks₂₂.map c :)) -
    (((A j).toBlocks₁₁.map c + (Y * (A j).toBlocks₂₁.map c :)) * Y :)

/-- A matrix without a lower left block has a linear velocity. -/
theorem velocity_of_toBlocks₂₁_eq_zero {A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k} {j : J}
    (hA : (A j).toBlocks₂₁ = 0) : velocity A j = (A j).toBlocks₁₂.map C +
      (genericBlock (ι := ι) k j * (A j).toBlocks₂₂.map C :) -
      ((A j).toBlocks₁₁.map C * genericBlock (κ := κ) k j :) := by
  simp [velocity, hA]

/-- The derivation given by a family of matrices on the chart. -/
def blockField : (∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) →ₗ[k]
    Derivation k (MvPolynomial (Σ j, ι j × κ j) k) (MvPolynomial (Σ j, ι j × κ j) k) where
  toFun A := mkDerivation k fun p => velocity A p.1 p.2.1 p.2.2
  map_add' A B := derivation_ext fun p => by
    simp [velocity, Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_add,
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c A := derivation_ext fun p => by
    simp [velocity, Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, smul_add,
      smul_sub, Finset.smul_sum, smul_eq_C_mul, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]

theorem blockField_X (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) (j : J) (a : ι j) (b : κ j) :
    blockField A (X ⟨j, a, b⟩) = velocity A j a b :=
  mkDerivation_X _ _ _

/-- The field on the matrix of coordinates. -/
theorem map_blockField_genericBlock (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) (j : J) :
    (genericBlock k j).map (blockField A) = velocity A j :=
  Matrix.ext fun a b => blockField_X A j a b

/-- **The value of a field at the origin.** -/
theorem constantCoeff_blockField (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) (j : J) (a : ι j)
    (b : κ j) : constantCoeff (blockField A (X ⟨j, a, b⟩)) = A j (Sum.inl a) (Sum.inr b) := by
  simp [blockField_X, velocity, genericBlock, Matrix.mul_apply, toBlocks₁₂, map_sum]

section Map

variable {R : Type*} [CommRing R] [Algebra k R] (δ : Derivation k R R)
  {l m n : Type*} [Fintype m]

/-- The Leibniz rule for matrices. -/
theorem map_derivation_mul (M : Matrix l m R) (N : Matrix m n R) :
    (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib, Matrix.add_apply]
  rw [add_comm]
  exact congrArg₂ _ (Finset.sum_congr rfl fun x _ => mul_comm _ _) rfl

/-- A derivation over `k` kills matrices with entries in `k`. -/
theorem map_derivation_algebraMap (M : Matrix l n k) :
    (M.map (algebraMap k R)).map δ = 0 :=
  Matrix.ext fun _ _ => δ.map_algebraMap _

end Map

/-- The field applied to the velocity along a matrix without a lower left block. -/
theorem map_blockField_velocity (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k)
    {B : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k} {j : J} (hB : (B j).toBlocks₂₁ = 0) :
    (velocity B j).map (blockField A) =
      velocity A j * (B j).toBlocks₂₂.map C - (B j).toBlocks₁₁.map C * velocity A j := by
  rw [velocity_of_toBlocks₂₁_eq_zero hB, ← MvPolynomial.algebraMap_eq,
    Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), map_derivation_mul,
    map_derivation_mul, map_derivation_algebraMap, map_derivation_algebraMap,
    map_derivation_algebraMap, map_blockField_genericBlock]
  simp

/-- **The commutator of two fields is the field of the commutator.** -/
theorem lie_blockField (A B : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k)
    (hA : ∀ j, (A j).toBlocks₂₁ = 0) (hB : ∀ j, (B j).toBlocks₂₁ = 0) :
    ⁅blockField A, blockField B⁆ = blockField fun j => A j * B j - B j * A j := by
  refine derivation_ext fun ⟨j, a, b⟩ => ?_
  rw [Derivation.commutator_apply, blockField_X, blockField_X, blockField_X]
  have key : (velocity B j).map (blockField A) - (velocity A j).map (blockField B) =
      velocity (fun j => A j * B j - B j * A j) j := by
    have e : ∀ M N : Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k, M.toBlocks₂₁ = 0 → N.toBlocks₂₁ = 0 →
        (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ ∧
        (M * N).toBlocks₁₂ = M.toBlocks₁₁ * N.toBlocks₁₂ + M.toBlocks₁₂ * N.toBlocks₂₂ ∧
        (M * N).toBlocks₂₁ = 0 ∧ (M * N).toBlocks₂₂ = M.toBlocks₂₂ * N.toBlocks₂₂ := by
      intro M N hM hN
      have h : M * N = fromBlocks (M.toBlocks₁₁ * N.toBlocks₁₁)
          (M.toBlocks₁₁ * N.toBlocks₁₂ + M.toBlocks₁₂ * N.toBlocks₂₂) 0
          (M.toBlocks₂₂ * N.toBlocks₂₂) := by
        conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply]
        simp [hM, hN]
      rw [h]; simp
    obtain ⟨h1, h2, h0, h3⟩ := e _ _ (hA j) (hB j)
    obtain ⟨h1', h2', h0', h3'⟩ := e _ _ (hB j) (hA j)
    have hsub : ∀ M N : Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k,
        (M - N).toBlocks₁₁ = M.toBlocks₁₁ - N.toBlocks₁₁ ∧
        (M - N).toBlocks₁₂ = M.toBlocks₁₂ - N.toBlocks₁₂ ∧
        (M - N).toBlocks₂₁ = M.toBlocks₂₁ - N.toBlocks₂₁ ∧
        (M - N).toBlocks₂₂ = M.toBlocks₂₂ - N.toBlocks₂₂ := fun M N => ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, s2, s0, s3⟩ := hsub (A j * B j) (B j * A j)
    rw [map_blockField_velocity _ (hB j), map_blockField_velocity _ (hA j),
      velocity_of_toBlocks₂₁_eq_zero (hA j), velocity_of_toBlocks₂₁_eq_zero (hB j),
      velocity_of_toBlocks₂₁_eq_zero (by rw [s0, h0, h0', sub_zero])]
    simp only [s1, s2, s3, h1, h2, h3, h1', h2', h3', Matrix.map_sub _ (map_sub C),
      Matrix.map_add _ (map_add C), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  exact congrFun (congrFun key a) b

variable {R : Type*} [CommRing R] [Algebra k R] (δ : Derivation k R R)

/-- **Differentiation along a family of matrices is the field.** If `δ G = G A`, then along
`Y ↦ G₁₁⁻¹ (G₁₂ + y G₂₂)` the derivation `δ` is the field of `A`. -/
theorem derivation_apply_algHom [∀ j, DecidableEq (ι j)]
    (A : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) k) (hA : ∀ j, (A j).toBlocks₂₁ = 0)
    (γ : MvPolynomial (Σ j, ι j × κ j) k →ₐ[k] R)
    (G : ∀ j, Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) R) (hG₂₁ : ∀ j, (G j).toBlocks₂₁ = 0)
    (hG : ∀ j, (G j).map δ = G j * (A j).map (algebraMap k R))
    (G' : ∀ j, Matrix (ι j) (ι j) R) (hG' : ∀ j, G' j * (G j).toBlocks₁₁ = 1)
    (y : ∀ j, Matrix (ι j) (κ j) R) (hy : ∀ j, (y j).map δ = 0)
    (hγ : ∀ j, (G j).toBlocks₁₁ * (genericBlock k j).map γ =
      (G j).toBlocks₁₂ + y j * (G j).toBlocks₂₂)
    (r : MvPolynomial (Σ j, ι j × κ j) k) : δ (γ r) = γ (blockField A r) := by
  have hvel : ∀ j, ((genericBlock k j).map γ).map δ = (velocity A j).map γ := by
    intro j
    set Γ := (genericBlock k j).map γ
    let a : Matrix (ι j ⊕ κ j) (ι j ⊕ κ j) R := (A j).map (algebraMap k R)
    have ha : a.toBlocks₂₁ = 0 := Matrix.ext fun x y => by
      exact (congrArg (algebraMap k R) (congrFun (congrFun (hA j) x) y)).trans (map_zero _)
    have hGa : (G j).map δ = fromBlocks ((G j).toBlocks₁₁ * a.toBlocks₁₁)
        ((G j).toBlocks₁₁ * a.toBlocks₁₂ + (G j).toBlocks₁₂ * a.toBlocks₂₂) 0
        ((G j).toBlocks₂₂ * a.toBlocks₂₂) := by
      rw [hG]
      change G j * a = _
      conv_lhs => rw [← fromBlocks_toBlocks (G j), ← fromBlocks_toBlocks a, fromBlocks_multiply]
      simp [ha, hG₂₁]
    have h11 : (G j).toBlocks₁₁.map δ = (G j).toBlocks₁₁ * a.toBlocks₁₁ :=
      (congrArg toBlocks₁₁ hGa).trans (toBlocks_fromBlocks₁₁ _ _ _ _)
    have h12 : (G j).toBlocks₁₂.map δ =
        (G j).toBlocks₁₁ * a.toBlocks₁₂ + (G j).toBlocks₁₂ * a.toBlocks₂₂ :=
      (congrArg toBlocks₁₂ hGa).trans (toBlocks_fromBlocks₁₂ _ _ _ _)
    have h22 : (G j).toBlocks₂₂.map δ = (G j).toBlocks₂₂ * a.toBlocks₂₂ :=
      (congrArg toBlocks₂₂ hGa).trans (toBlocks_fromBlocks₂₂ _ _ _ _)
    have h := congrArg (fun M : Matrix (ι j) (κ j) R => M.map δ) (hγ j)
    simp only [Matrix.map_add _ (map_add δ), map_derivation_mul, hy, Matrix.zero_mul,
      zero_add, h11, h12, h22] at h
    have hcan : (G j).toBlocks₁₁ * Γ.map δ = (G j).toBlocks₁₁ *
        (a.toBlocks₁₂ + Γ * a.toBlocks₂₂ - a.toBlocks₁₁ * Γ) := by
      rw [eq_sub_of_add_eq' h]
      simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc]
      rw [hγ, Matrix.add_mul]
      abel
    have h' := congrArg (G' j * ·) hcan
    simp only [← Matrix.mul_assoc, hG', Matrix.one_mul] at h'
    rw [h', velocity_of_toBlocks₂₁_eq_zero (hA j)]
    ext x z
    simp [a, Γ, Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  induction r using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p q hp =>
    obtain ⟨j, i, l⟩ := q
    have hX : δ (γ (X ⟨j, i, l⟩)) = γ (blockField A (X ⟨j, i, l⟩)) := by
      rw [blockField_X]
      exact congrFun (congrFun (hvel j) i) l
    simp [hp, hX]

end GrassmannianChart
