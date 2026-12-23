/-
From a full-rank sublattice of equal discriminant to a changemaker lattice.
-/
import Canon.Lemmas.Greene.ChangemakerLattice
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sublattices of full rank and equal discriminant

The algebraic half of Greene's lattice obstruction.  If `σ` has an entry `±1`, then `n` vectors of
`ℤ^(n+1)` orthogonal to `σ` whose Gram determinant is the norm of `σ` span the whole orthogonal
complement.  If moreover their lattice has no vector of norm `1`, then `σ` has no zero entry, and
when the absolute values of its entries make change, sorting and changing signs carries `σ` to a
changemaker and its orthogonal complement isometrically to a changemaker lattice.

## Main results

* `Greene.span_eq_top_of_det_gram_eq`: equal discriminants force equality.
* `Greene.exists_isChangemaker_isometry`: the passage to a changemaker lattice.
-/

open Finset Matrix

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The square matrix with first row `σ` and further rows the given vectors. -/
def augmentedMatrix (σ : Fin (n + 1) → ℤ) (w : Fin n → Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of (Fin.cons σ w)

/-- The rows after the first are orthogonal to `σ`, so the matrix sends `σ` to a multiple of the
first unit vector. -/
theorem augmentedMatrix_mulVec {w : Fin n → Fin (n + 1) → ℤ} (hw : ∀ i, w i ⬝ᵥ σ = 0) :
    augmentedMatrix σ w *ᵥ σ = Pi.single 0 (σ ⬝ᵥ σ) := by
  funext l
  cases l using Fin.cases with
  | zero => simp [augmentedMatrix, mulVec]
  | succ i => simp [augmentedMatrix, mulVec, hw i, Fin.succ_ne_zero]

/-- If `σ` has an entry `±1`, the determinant of the augmented matrix is divisible by its
norm. -/
theorem dvd_det_augmentedMatrix {l : Fin (n + 1)} (hl : IsUnit (σ l))
    {w : Fin n → Fin (n + 1) → ℤ} (hw : ∀ i, w i ⬝ᵥ σ = 0) :
    σ ⬝ᵥ σ ∣ (augmentedMatrix σ w).det := by
  have e := congrFun (congrArg ((augmentedMatrix σ w).adjugate *ᵥ ·)
    (augmentedMatrix_mulVec hw)) l
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_single, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Matrix.col_apply] at e
  exact hl.dvd_mul_right.1 ⟨_, e.trans (mul_comm _ _)⟩

/-- The square of the determinant of the augmented matrix is the norm of `σ` times the Gram
determinant of the further rows. -/
theorem det_augmentedMatrix_sq {w : Fin n → Fin (n + 1) → ℤ} (hw : ∀ i, w i ⬝ᵥ σ = 0) :
    (augmentedMatrix σ w).det ^ 2 =
      (σ ⬝ᵥ σ) * (Matrix.of fun i j => w i ⬝ᵥ w j).det := by
  have hent : ∀ a b, (augmentedMatrix σ w * (augmentedMatrix σ w)ᵀ) a b =
      augmentedMatrix σ w a ⬝ᵥ augmentedMatrix σ w b := fun a b => by
    simp [mul_apply, dotProduct]
  calc (augmentedMatrix σ w).det ^ 2
      = (augmentedMatrix σ w * (augmentedMatrix σ w)ᵀ).det := by
        rw [det_mul, det_transpose, sq]
    _ = _ := by
        rw [det_succ_row_zero, Fin.sum_univ_succ, sum_eq_zero (fun i _ => ?_), add_zero]
        · have hsub : (augmentedMatrix σ w * (augmentedMatrix σ w)ᵀ).submatrix Fin.succ Fin.succ
              = Matrix.of fun i j => w i ⬝ᵥ w j := by
            ext i j
            rw [submatrix_apply, hent]
            simp [augmentedMatrix, Matrix.of_apply]
            rfl
          rw [hent, Fin.succAbove_zero, hsub]
          simp [augmentedMatrix]
          left
          rfl
        · have : (augmentedMatrix σ w * (augmentedMatrix σ w)ᵀ) 0 i.succ = 0 := by
            rw [hent]
            rw [dotProduct_comm]
            exact hw i
          simp [this]

/-- **Equal discriminants force equality.** If `σ` has an entry `±1` and the Gram determinant of
`n` vectors orthogonal to `σ` is the norm of `σ`, then these vectors span all vectors orthogonal
to `σ`. -/
theorem span_eq_top_of_det_gram_eq {l : Fin (n + 1)} (hl : IsUnit (σ l)) (w : Fin n → perp σ)
    (hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ) :
    Submodule.span ℤ (Set.range w) = ⊤ := by
  let v : Fin n → Fin (n + 1) → ℤ := fun i => w i
  have hv : ∀ i, v i ⬝ᵥ σ = 0 := fun i => (w i).2
  have hp : 0 < σ ⬝ᵥ σ := by
    refine sum_pos' (fun i _ => mul_self_nonneg _) ⟨l, mem_univ l, ?_⟩
    rcases Int.isUnit_iff.1 hl with e | e <;> simp [e]
  have hsq := det_augmentedMatrix_sq hv
  rw [show (Matrix.of fun i j => v i ⬝ᵥ v j).det = σ ⬝ᵥ σ from hdet] at hsq
  set D := (augmentedMatrix σ v).det with hD
  have hD' : D = σ ⬝ᵥ σ ∨ D = -(σ ⬝ᵥ σ) :=
    eq_or_eq_neg_of_sq_eq_sq D _ (by rw [hsq, sq])
  have hD0 : D ≠ 0 := by rcases hD' with e | e <;> omega
  refine eq_top_iff.2 fun z _ => ?_
  let c : Fin (n + 1) → ℤ := (z : Fin (n + 1) → ℤ) ᵥ* (augmentedMatrix σ v).adjugate
  have hc : c ᵥ* augmentedMatrix σ v = D • (z : Fin (n + 1) → ℤ) := by
    simp [c, D, vecMul_vecMul, adjugate_mul]
  have hc0 : c 0 = 0 := by
    have e := congrArg (· ⬝ᵥ σ) hc
    simp only [smul_dotProduct] at e
    rw [← dotProduct_mulVec, augmentedMatrix_mulVec hv, dotProduct_single,
      show (z : Fin (n + 1) → ℤ) ⬝ᵥ σ = 0 from z.2, smul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right hp.ne'
  have hdvd : ∀ i : Fin n, D ∣ c i.succ := fun i => by
    have e : c i.succ = (augmentedMatrix σ (Function.update v i z)).det := by
      have he : augmentedMatrix σ (Function.update v i z) =
          (augmentedMatrix σ v).updateRow i.succ z := by
        ext a b
        simp only [augmentedMatrix, Matrix.of_apply, Fin.cons_update, Matrix.updateRow_apply,
          Function.update_apply]
        split_ifs <;> rfl
      rw [he, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
        ← vecMul_transpose, ← adjugate_transpose, transpose_transpose]
    have hsig : σ ⬝ᵥ σ ∣ c i.succ := e ▸ dvd_det_augmentedMatrix hl fun a => by
      rw [Function.update_apply]
      split_ifs
      · exact z.2
      · exact hv a
    rcases hD' with e' | e' <;> rw [e']
    · exact hsig
    · exact neg_dvd.2 hsig
  choose a ha using hdvd
  have hz : z = ∑ i, a i • w i := by
    refine Subtype.ext (funext fun b => mul_left_cancel₀ hD0 ?_)
    have e := congrFun hc b
    simp only [vecMul, dotProduct, Fin.sum_univ_succ, hc0, zero_mul, zero_add, Pi.smul_apply,
      smul_eq_mul] at e
    simp only [← e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_sum, ha]
    exact sum_congr rfl fun i _ => by simp [augmentedMatrix, v]; ring
  rw [hz]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- If `σ` is orthogonal to no unit vector, none of its entries vanishes. -/
theorem ne_zero_of_forall_ne_one (hone : ∀ x : perp σ, perpForm σ x x ≠ 1) (i : Fin (n + 1)) :
    σ i ≠ 0 := fun hi => by
  have hmem : (Pi.single i 1 : Fin (n + 1) → ℤ) ∈ perp σ := by simp [mem_perp, hi]
  exact hone ⟨_, hmem⟩ (by simp [perpForm_apply])

/-- Integers with no zero whose absolute values make change become a changemaker after sorting
by absolute value and dropping the signs. -/
theorem isChangemaker_abs_sort (hne : ∀ i, σ i ≠ 0)
    (hchange : ∀ k : ℕ, k ≤ ∑ i, (σ i).natAbs →
      ∃ A : Finset (Fin (n + 1)), ∑ i ∈ A, (σ i).natAbs = k) :
    IsChangemaker fun i => |σ (Tuple.sort (fun j => |σ j|) i)| := by
  set π := Tuple.sort fun j => |σ j| with hπ
  have hmono : Monotone fun i => |σ (π i)| := Tuple.monotone_sort fun j => |σ j|
  have hpos : ∀ j, 1 ≤ (σ j).natAbs := fun j => Nat.one_le_iff_ne_zero.2 (by simpa using hne j)
  have h0 : |σ (π 0)| = 1 := by
    obtain ⟨A, hA⟩ := hchange 1 ((hpos 0).trans
      (single_le_sum (f := fun j => (σ j).natAbs) (fun j _ => Nat.zero_le _) (mem_univ 0)))
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (show A ≠ ∅ by rintro rfl; simp at hA)
    have h1 : (σ j).natAbs ≤ 1 :=
      hA ▸ single_le_sum (f := fun j => (σ j).natAbs) (fun j _ => Nat.zero_le _) hj
    have h2 : |σ (π 0)| ≤ |σ j| := by simpa using hmono (Fin.zero_le (π.symm j))
    have h3 := hpos (π 0)
    rw [Int.abs_eq_natAbs] at h2 ⊢
    rw [Int.abs_eq_natAbs] at h2
    omega
  refine (isChangemaker_iff_exists_subset_sum_eq h0 hmono).2 fun k hk hk' => ?_
  lift k to ℕ using hk
  have hsum : ∑ i, |σ (π i)| = ((∑ i, (σ i).natAbs : ℕ) : ℤ) := by
    rw [Equiv.sum_comp π fun i => |σ i|]
    simp
  obtain ⟨A, hA⟩ := hchange k (by omega)
  refine ⟨A.map π.symm.toEmbedding, ?_⟩
  simp [← hA]

/-- **Passage to a changemaker lattice.** Let the absolute values of the entries of `σ` make
change, and let `n` vectors orthogonal to `σ` have Gram determinant the norm of `σ` and span a
lattice without vectors of norm `1`.  Then they span all vectors orthogonal to `σ`, and this
lattice is isometric to the lattice of a changemaker with the same norm and the same absolute
sum. -/
theorem exists_isChangemaker_isometry
    (hchange : ∀ k : ℕ, k ≤ ∑ i, (σ i).natAbs →
      ∃ A : Finset (Fin (n + 1)), ∑ i ∈ A, (σ i).natAbs = k)
    (hσ : σ ≠ 0) (w : Fin n → perp σ)
    (hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ)
    (hone : ∀ x ∈ Submodule.span ℤ (Set.range w), perpForm σ x x ≠ 1) :
    Submodule.span ℤ (Set.range w) = ⊤ ∧
      ∃ τ : Fin (n + 1) → ℤ, IsChangemaker τ ∧ τ ⬝ᵥ τ = σ ⬝ᵥ σ ∧ ∑ i, τ i = ∑ i, |σ i| ∧
        ∃ e : perp σ ≃ₗ[ℤ] perp τ, ∀ x y, perpForm τ (e x) (e y) = perpForm σ x y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hσ
  have htot : 1 ≤ ∑ i, (σ i).natAbs :=
    (Nat.one_le_iff_ne_zero.2 (by simpa using hj)).trans
      (single_le_sum (f := fun i => (σ i).natAbs) (fun i _ => Nat.zero_le _) (mem_univ j))
  obtain ⟨A, hA⟩ := hchange 1 htot
  obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ A, (σ i).natAbs ≠ 0 by omega)
  have hl1 : (σ l).natAbs = 1 := by
    have := hA ▸ single_le_sum (f := fun i => (σ i).natAbs) (fun i _ => Nat.zero_le _) hl
    omega
  have htop := span_eq_top_of_det_gram_eq (Int.isUnit_iff_natAbs_eq.2 hl1) w hdet
  have hne := ne_zero_of_forall_ne_one (σ := σ) fun x => hone x (htop ▸ Submodule.mem_top)
  set π := Tuple.sort fun i => |σ i| with hπ
  let s : Fin (n + 1) → ℤ := fun i => Int.sign (σ (π i))
  have hs : ∀ i, s i * s i = 1 := fun i => by
    rcases lt_or_gt_of_ne (hne (π i)) with h | h <;>
      simp [s, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h]
  have habs : ∀ i, s i * σ (π i) = |σ (π i)| := fun i => Int.sign_mul_self_eq_abs _
  let f : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    { toFun := fun z i => s i * z (π i)
      map_add' := fun x y => funext fun i => mul_add _ _ _
      map_smul' := fun c x => funext fun i => by simp [mul_left_comm]
      invFun := fun z i => s (π.symm i) * z (π.symm i)
      left_inv := fun z => funext fun i => by simp [← mul_assoc, hs]
      right_inv := fun z => funext fun i => by simp [← mul_assoc, hs] }
  have hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y := fun x y => by
    rw [dotProduct, dotProduct, ← Equiv.sum_comp π fun i => x i * y i]
    exact sum_congr rfl fun i _ => by
      rw [show f x i * f y i = s i * s i * (x (π i) * y (π i)) by
        simp only [f, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring, hs, one_mul]
  have hτ : (fun i => |σ (π i)|) = f σ := funext fun i => (habs i).symm
  refine ⟨htop, fun i => |σ (π i)|, isChangemaker_abs_sort hne hchange, ?_,
    Equiv.sum_comp π fun i => |σ i|, ?_⟩
  · rw [hτ, hf]
  · have hmap : (perp σ).map (f : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ)) =
        perp fun i => |σ (π i)| := by
      ext z
      rw [Submodule.mem_map_equiv, mem_perp, mem_perp, hτ, ← hf (f.symm z), f.apply_symm_apply]
    refine ⟨LinearEquiv.ofSubmodules f _ _ hmap, fun x y => ?_⟩
    exact hf x y

end Greene
