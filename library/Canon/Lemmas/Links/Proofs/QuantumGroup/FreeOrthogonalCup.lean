import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TensorMatrix
import Canon.Published.QuantumGroup.FreeOrthogonalCup
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The cup of a free orthogonal quantum group as a matrix

The vector `t_F = ∑ i, e_i ⊗ F e_i` of the free orthogonal quantum group `O⁺(F)` and the maps
`1_r ⊗ t_F ⊗ 1_s` are given once as vectors and linear maps of tensor powers of `ℂⁿ`
(`Published.FreeOrthogonal.cup`, `cupAt`) and once by their entries in the basis of pure tensors of
standard basis vectors (`FreeOrth.CupData.cupVec`, `cupAt`). The coefficient of `e_a ⊗ e_b` in `t_F`
is `F b a`, so the matrix of coefficients in `FreeOrth.CupData` is the transpose of `F`.

## Main results

* `Published.Links.FreeOrthogonalCup.cupDataEquiv`: normalised parameters `F` and solutions of the
  conjugate equations are the same data.
* `Published.Links.FreeOrthogonalCup.cup_repr`: the two vectors agree.
* `Published.Links.FreeOrthogonalCup.toMatrix_cupAt`: the two maps agree.
-/

open Matrix Module PiTensorProduct TensorProduct

namespace Published.Links.FreeOrthogonalCup

open FreeOrth Published.FreeOrthogonal

variable {n : ℕ}

/-! ### The parameters -/

/-- The vectors of a matrix and of its transpose have the same norm. -/
theorem trace_conjTranspose_transpose (F : Matrix (Fin n) (Fin n) ℂ) :
    (Fᵀᴴ * Fᵀ).trace = (Fᴴ * F).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose, trace_mul_comm]
  rfl

/-- The product of the transpose of a matrix with its conjugate is a scalar exactly when the product
of the conjugate with the matrix is this scalar. -/
theorem transpose_mul_map_star (F : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    Fᵀ * Fᵀ.map star = c • 1 ↔ F.map star * F = c • 1 := by
  rw [transpose_map, ← transpose_mul, ← transpose_inj, transpose_transpose, transpose_smul,
    transpose_one]

/-- The parameter `F` of the free orthogonal quantum group of a solution of the conjugate equations:
the transpose of the matrix of coefficients. -/
noncomputable def param (D : CupData n) : GL (Fin n) ℂ where
  val := D.matᵀ
  inv := ((D.beta : ℂ)⁻¹ • D.mat.map (starRingEnd ℂ))ᵀ
  val_inv := by
    rw [← transpose_mul, Matrix.smul_mul, D.conj_mul,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.2 D.beta_ne), transpose_one]
  inv_val := by
    rw [← transpose_mul, Matrix.mul_smul, D.mul_conj,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.2 D.beta_ne), transpose_one]

/-- The constant of a normalised parameter is not zero. -/
theorem ne_zero_of_isNormalizedParameter {F : GL (Fin n) ℂ} {β : ℝ}
    (h : IsNormalizedParameter F β) : β ≠ 0 := by
  rintro rfl
  have h1 : (F : Matrix (Fin n) (Fin n) ℂ).map star = 0 := by
    have := h.1
    rw [IsAdmissibleParameter, Complex.ofReal_zero, zero_smul] at this
    exact F.mul_right_eq_zero.1 this
  have h2 := h.2
  rw [conjTranspose, transpose_map, h1, transpose_zero, zero_mul, trace_zero] at h2
  exact zero_ne_one h2

/-- **Normalised parameters of free orthogonal quantum groups.** The data `FreeOrth.CupData` are the
pairs of a matrix `F` and a constant `β` with `Published.FreeOrthogonal.IsNormalizedParameter F β`:
the matrix of the data is the transpose of `F`, and their constant is `β`. -/
noncomputable def cupDataEquiv (n : ℕ) :
    CupData n ≃ {p : GL (Fin n) ℂ × ℝ // IsNormalizedParameter p.1 p.2} where
  toFun D := ⟨(param D, D.beta), (transpose_mul_map_star D.mat _).2 D.conj_mul,
    (trace_conjTranspose_transpose D.mat).trans D.trace_eq_one⟩
  invFun p :=
    { mat := (p.1.1 : Matrix (Fin n) (Fin n) ℂ)ᵀ
      beta := p.1.2
      beta_ne := ne_zero_of_isNormalizedParameter p.2
      trace_eq_one := (trace_conjTranspose_transpose _).trans p.2.2
      conj_mul := (transpose_mul_map_star _ _).1 p.2.1 }
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext (Units.ext rfl) rfl)

@[simp]
theorem coe_cupDataEquiv_fst (D : CupData n) :
    ((cupDataEquiv n D).1.1 : Matrix (Fin n) (Fin n) ℂ) = D.matᵀ := rfl

@[simp]
theorem cupDataEquiv_snd (D : CupData n) : (cupDataEquiv n D).1.2 = D.beta := rfl

/-! ### The vector -/

/-- The basis of a tensor power of `ℂⁿ` by the pure tensors of standard basis vectors. -/
noncomputable abbrev tensorBasis (n k : ℕ) : Basis (Fin k → Fin n) ℂ (⨂[ℂ]^k (Fin n → ℂ)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun ℂ (Fin n)

/-- **The cup.** The coordinates of the vector `Published.FreeOrthogonal.cup F` are the entries of
`FreeOrth.CupData.cupVec`, a matrix with a single column. -/
theorem cup_repr (D : CupData n) (p : Fin 2 → Fin n) (q : Fin 0 → Fin n) :
    (tensorBasis n 2).repr (cup (param D).1) p = D.cupVec p q := by
  rw [cup, map_sum, Finsupp.finsetSum_apply]
  simp [Fin.prod_univ_two, Pi.single_apply, param, CupData.cupVec]

/-! ### The maps that insert the vector -/

/-- On a pure tensor `1_r ⊗ t_F ⊗ 1_s` inserts the factors `e_i` and `F e_i` and sums over `i`. -/
theorem cupAt_tprod (F : Matrix (Fin n) (Fin n) ℂ) {r s : ℕ} (v : Fin r → Fin n → ℂ)
    (w : Fin s → Fin n → ℂ) :
    cupAt F r s (tprod ℂ (Fin.append v w)) =
      ∑ i, tprod ℂ (Fin.append (Fin.append v ![Pi.single i 1, F *ᵥ Pi.single i 1]) w) := by
  have h1 : ∀ {a b : ℕ} (x : Fin a → Fin n → ℂ) (y : Fin b → Fin n → ℂ),
      TensorPower.mulEquiv (tprod ℂ x ⊗ₜ[ℂ] tprod ℂ y) = tprod ℂ (Fin.append x y) :=
    fun x y => TensorPower.tprod_mul_tprod ℂ x y
  rw [cupAt, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    ← h1, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, cup, TensorProduct.tmul_sum, map_sum,
    TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearEquiv.coe_coe, h1, h1]

/-- **The cup at a position.** The matrix of the linear map `Published.FreeOrthogonal.cupAt F r s`,
which inserts the vector after `r` of `r + s` factors, is `FreeOrth.CupData.cupAt` at the
position `r`. -/
theorem toMatrix_cupAt (D : CupData n) (r s : ℕ) :
    LinearMap.toMatrix (tensorBasis n (r + s)) (tensorBasis n (r + 2 + s)) (cupAt (param D).1 r s) =
      castM rfl (Nat.add_right_comm r s 2)
        (D.cupAt ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r s)⟩) := by
  have h2 : ∀ {k : ℕ} (x y : Fin k → Fin n),
      ∏ i, (Pi.single (x i) (1 : ℂ) : Fin n → ℂ) (y i) = if y = x then 1 else 0 := by
    intro k x y
    simp only [Pi.single_apply, funext_iff, Finset.prod_ite_zero, Finset.prod_const_one,
      Finset.mem_univ, true_imp_iff]
  ext I J
  obtain ⟨J₁, J₂, rfl⟩ : ∃ J₁ J₂, Fin.append J₁ J₂ = J := ⟨_, _, Fin.append_castAdd_natAdd⟩
  obtain ⟨I', I₂, rfl⟩ : ∃ I' I₂, Fin.append I' I₂ = I := ⟨_, _, Fin.append_castAdd_natAdd⟩
  obtain ⟨I₁, p, rfl⟩ : ∃ I₁ p, Fin.append I₁ p = I' := ⟨_, _, Fin.append_castAdd_natAdd⟩
  have h1 : tensorBasis n (r + s) (Fin.append J₁ J₂) =
      tprod ℂ (Fin.append (fun i => Pi.single (J₁ i) 1) fun i => Pi.single (J₂ i) 1) := by
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h3 : (fun j => Fin.append (Fin.append I₁ p) I₂ (Fin.cast (Nat.add_right_comm r s 2)
      (CupData.skip r j))) = Fin.append I₁ I₂ := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show Fin.cast (Nat.add_right_comm r s 2) (CupData.skip r (Fin.castAdd s i)) =
        Fin.castAdd s (Fin.castAdd 2 i) from Fin.ext (by simp [CupData.skip]), Fin.append_left,
        Fin.append_left, Fin.append_left]
    · rw [show Fin.cast (Nat.add_right_comm r s 2) (CupData.skip r (Fin.natAdd r i)) =
        Fin.natAdd (r + 2) i from Fin.ext (by simp [CupData.skip, Nat.add_right_comm]),
        Fin.append_right, Fin.append_right]
  have h4 : Fin.append I₁ I₂ = Fin.append J₁ J₂ ↔ I₁ = J₁ ∧ I₂ = J₂ := by
    refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
    simpa using (Fin.appendEquiv r s (α := Fin n)).injective (a₁ := (I₁, I₂)) (a₂ := (J₁, J₂)) h
  have h5 : ∀ (i : Fin 2) (h : r + i < r + s + 2), Fin.append (Fin.append I₁ p) I₂
      (Fin.cast (Nat.add_right_comm r s 2) ⟨r + i, h⟩) = p i := fun i h => by
    rw [show Fin.cast (Nat.add_right_comm r s 2) ⟨r + i, h⟩ = Fin.castAdd s (Fin.natAdd r i) from
      Fin.ext rfl, Fin.append_left, Fin.append_right]
  have h6 : castM rfl (Nat.add_right_comm r s 2)
      (D.cupAt ⟨r, Nat.lt_succ_of_le (Nat.le_add_right r s)⟩)
      (Fin.append (Fin.append I₁ p) I₂) (Fin.append J₁ J₂) =
        if I₁ = J₁ ∧ I₂ = J₂ then D.mat (p 0) (p 1) else 0 :=
    if_congr ((Eq.congr_left h3).trans h4) (congrArg₂ D.mat (h5 0 _) (h5 1 _)) rfl
  rw [LinearMap.toMatrix_apply, h1, cupAt_tprod, map_sum, Finsupp.finsetSum_apply, h6]
  simp only [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, Pi.basisFun_repr, h2, Fin.prod_univ_two]
  by_cases hp : I₁ = J₁ <;> by_cases hq : I₂ = J₂ <;> simp [hp, hq, Pi.single_apply, param]

end Published.Links.FreeOrthogonalCup
