/-
Frames of lattices in the opposite big cell.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Loops
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Frames of lattices in the opposite big cell

A lattice in `k((t))ⁿ` that meets `t⁻¹ k[t⁻¹]ⁿ` only in zero has at most one frame in
`1 + t⁻¹ Mₙ(k[t⁻¹])`; such a frame is invertible over `k[t⁻¹]` and is the standard frame of
the lattice up to a matrix invertible over `k⟦t⟧`.

## Main definitions

* `LanglandsSatake.polarSubalgebra`: the series without terms of positive degree, `k[t⁻¹]`.

## Main results

* `LanglandsSatake.exists_polar_inverse`: the frame is invertible over `k[t⁻¹]`, the change of
  frames over `k⟦t⟧`.
-/

noncomputable section

open Matrix LaurentSeries

universe u

namespace LanglandsSatake

variable (k : Type u) [Field k]

/-- The series without terms of positive degree: `k[t⁻¹]`. -/
def polarSubalgebra : Subalgebra k (LaurentSeries k) where
  carrier := {r | ∀ m : ℤ, 0 < m → r.coeff m = 0}
  mul_mem' {r s} hr hs m hm := by
    classical
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
    rcases lt_or_ge 0 p.1 with h | h
    · rw [hr _ h, zero_mul]
    · rw [hs _ (by omega), mul_zero]
  add_mem' {r s} hr hs m hm := by simp [hr m hm, hs m hm]
  algebraMap_mem' c m hm := by
    rw [HahnSeries.algebraMap_apply']
    simp [HahnSeries.coeff_single_of_ne hm.ne']

variable {k}

/-- Membership in `k[t⁻¹]`. -/
theorem mem_polarSubalgebra {r : LaurentSeries k} :
    r ∈ polarSubalgebra k ↔ ∀ m : ℤ, 0 < m → r.coeff m = 0 :=
  Iff.rfl

/-- A series of `k[t⁻¹]` in `k⟦t⟧` is a constant. -/
theorem eq_C_coeff_zero {r : LaurentSeries k} (hr : r ∈ polarSubalgebra k)
    (hr' : r ∈ LaurentSeries.degreeGE 0) : r = HahnSeries.C (r.coeff 0) := by
  refine HahnSeries.ext (funext fun m => ?_)
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [hr' m h, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h.ne]
  · simp
  · rw [hr m h, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h.ne']

/-- On `k[t⁻¹]` the constant term is multiplicative. -/
theorem coeff_zero_mul {r s : LaurentSeries k} (hr : r ∈ polarSubalgebra k)
    (hs : s ∈ polarSubalgebra k) : (r * s).coeff 0 = r.coeff 0 * s.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  refine (Finset.sum_eq_single (0, 0) (fun p hp hne => ?_) fun hp => ?_).trans rfl
  · obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
    rcases lt_trichotomy p.1 0 with h | h | h
    · rw [hs p.2 (by omega), mul_zero]
    · exact absurd (Prod.ext h (show p.2 = 0 by omega)) hne
    · rw [hr _ h, zero_mul]
  · rcases eq_or_ne (r.coeff 0) 0 with h | h
    · rw [h, zero_mul]
    · rcases eq_or_ne (s.coeff 0) 0 with h' | h'
      · rw [h', mul_zero]
      · exact absurd (Finset.mem_antidiagonal.2 ⟨h, h', rfl⟩) hp

/-- A square matrix of power series with injective constant term has an inverse. -/
theorem exists_inverse_of_constantCoeff {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n (PowerSeries k))
    (hC : ∀ a : n → k, C.map PowerSeries.constantCoeff *ᵥ a = 0 → a = 0) :
    ∃ D : Matrix n n (PowerSeries k), D * C = 1 ∧ C * D = 1 := by
  have h : (C.map PowerSeries.constantCoeff).det ≠ 0 := fun h0 => by
    obtain ⟨a, ha, hav⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact ha (hC a hav)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  have hu : IsUnit C.det := PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h)
  exact ⟨C⁻¹, Matrix.nonsing_inv_mul C hu, Matrix.mul_nonsing_inv C hu⟩

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A A' h : Matrix n n (LaurentSeries k)}

/-- Let the lattice `A k⟦t⟧ⁿ` meet `t⁻¹ k[t⁻¹]ⁿ` only in zero and let `h` be in
`1 + t⁻¹ Mₙ(k[t⁻¹])` with columns in the lattice. Then `h` is invertible over `k[t⁻¹]` and
`A⁻¹ h` over `k⟦t⟧`. -/
theorem exists_polar_inverse (hAA' : A * A' = 1)
    (hh : ∀ a b (m : ℤ), 0 ≤ m → (h a b).coeff m = ((1 : Matrix n n (LaurentSeries k)) a b).coeff m)
    (hint : ∀ a b, (A' * h) a b ∈ LaurentSeries.degreeGE 0)
    (htr : ∀ v : n → LaurentSeries k, (∀ a (m : ℤ), 0 ≤ m → (v a).coeff m = 0) →
      (∀ a, (A' *ᵥ v) a ∈ LaurentSeries.degreeGE 0) → v = 0) :
    ∃ h' : Matrix n n (LaurentSeries k), h * h' = 1 ∧ h' * h = 1 ∧
      (∀ a b, h' a b ∈ polarSubalgebra k) ∧
      ∃ D : Matrix n n (PowerSeries k),
        D.map (HahnSeries.ofPowerSeries ℤ k) = h' * A ∧
        D.map (HahnSeries.ofPowerSeries ℤ k) * (A' * h) = 1 := by
  choose C hC using fun a b => LaurentSeries.mem_degreeGE_zero_iff.1 (hint a b)
  replace hC : (Matrix.of C).map (HahnSeries.ofPowerSeries ℤ k) = A' * h := Matrix.ext hC
  have hpol : ∀ a b, h a b ∈ polarSubalgebra k := fun a b m hm => by
    rw [hh a b m hm.le, Matrix.one_apply]
    split_ifs
    · rw [HahnSeries.coeff_one, if_neg hm.ne']
    · simp
  -- the columns of `h` are independent modulo `t` times the lattice
  have hzero : ∀ w : n → LaurentSeries k, (∀ a, w a ∈ LaurentSeries.degreeGE 1) →
      (∀ a, (A *ᵥ w) a ∈ polarSubalgebra k) → w = 0 := fun w hw hAw => by
    let s : LaurentSeries k := HahnSeries.single (-1 : ℤ) 1
    have h0 : s • (A *ᵥ w) = 0 := by
      refine htr _ (fun a m hm => ?_) fun a => ?_
      · rw [Pi.smul_apply, smul_eq_mul]
        have := HahnSeries.coeff_single_mul_add (r := (1 : k)) (b := (-1 : ℤ))
          (x := (A *ᵥ w) a) (a := m + 1)
        rw [add_neg_cancel_right, one_mul] at this
        rw [this]
        exact hAw a _ (by omega)
      · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          (mul_eq_one_comm (a := A) (b := A')).1 hAA', Matrix.one_mulVec, Pi.smul_apply]
        simpa using LaurentSeries.mul_mem_degreeGE (LaurentSeries.single_mem_degreeGE (-1 : ℤ) (1 : k))
          (hw a)
    have hs : s ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have h1 : A *ᵥ w = 0 := (smul_eq_zero.1 h0).resolve_left hs
    have h2 : (A' * A) *ᵥ w = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    rwa [(mul_eq_one_comm (a := A) (b := A')).1 hAA', Matrix.one_mulVec] at h2
  have hAC : A * (A' * h) = h := by rw [← Matrix.mul_assoc, hAA', Matrix.one_mul]
  -- the change of frames
  obtain ⟨D, hDC, hCD⟩ := exists_inverse_of_constantCoeff (Matrix.of C) fun a ha => by
    have hw : (A' * h) *ᵥ (fun b => HahnSeries.C (a b)) = 0 := by
      refine hzero _ (fun i m hm => ?_) fun i => ?_
      · rcases lt_or_ge m 0 with hm' | hm'
        · exact (sum_mem fun b _ => by
            simpa using LaurentSeries.mul_mem_degreeGE (hint i b)
              (LaurentSeries.single_mem_degreeGE (0 : ℤ) (a b)) :
            ((A' * h) *ᵥ fun b => HahnSeries.C (a b)) i ∈ LaurentSeries.degreeGE 0) m hm'
        · obtain rfl : m = 0 := by omega
          rw [← hC]
          have := congrFun ha i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
          simp only [HahnSeries.coeff_sum, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
          simpa [PowerSeries.coeff_coe] using this
      · rw [Matrix.mulVec_mulVec, hAC]
        exact sum_mem fun b _ => mul_mem (hpol i b) ((polarSubalgebra k).algebraMap_mem (a b) |>
          fun h => by simpa [HahnSeries.algebraMap_apply'] using h)
    have h3 : h *ᵥ (fun b => HahnSeries.C (a b)) = 0 := by
      rw [← hAC, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    funext i
    have h4 := congrArg (fun r : LaurentSeries k => r.coeff 0) (congrFun h3 i)
    simp only [Matrix.mulVec, dotProduct, HahnSeries.coeff_sum, HahnSeries.C_apply,
      HahnSeries.coeff_mul_single_zero, hh i _ 0 le_rfl] at h4
    simpa [Matrix.one_apply, apply_ite (fun r : LaurentSeries k => r.coeff 0)] using h4
  have hDC' : D.map (HahnSeries.ofPowerSeries ℤ k) * (A' * h) = 1 := by
    rw [← hC, ← Matrix.map_mul, hDC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hh' : D.map (HahnSeries.ofPowerSeries ℤ k) * A' * h = 1 := by rw [Matrix.mul_assoc, hDC']
  refine ⟨D.map (HahnSeries.ofPowerSeries ℤ k) * A', mul_eq_one_comm.1 hh', hh',
    fun i b => ?_, D, ?_, hDC'⟩
  · -- the part of positive degree of a column of the inverse
    let w : n → LaurentSeries k := fun a => (D.map (HahnSeries.ofPowerSeries ℤ k) * A') a b
    let wp : n → LaurentSeries k := fun a => HahnSeries.truncLTLinearMap (Γ := ℤ) k 1 (w a)
    have hwm : ∀ a, wp a ∈ polarSubalgebra k := fun a m hm => by
      simp [wp, show ¬ m < 1 by omega]
    have hwd : ∀ a, w a - wp a ∈ LaurentSeries.degreeGE 1 := fun a m hm => by
      simp [wp, hm]
    have hd : (A' * h) *ᵥ (w - wp) = 0 := by
      refine hzero _ (fun a => sum_mem fun c _ => by
        simpa using LaurentSeries.mul_mem_degreeGE (hint a c) (hwd c)) fun a => ?_
      rw [Matrix.mulVec_mulVec, hAC, Matrix.mulVec_sub]
      have hcol : h *ᵥ w = fun c => (1 : Matrix n n (LaurentSeries k)) c b := funext fun c => by
        rw [← mul_eq_one_comm.1 hh']
        rfl
      rw [Pi.sub_apply, hcol]; dsimp only
      refine sub_mem ?_ (sum_mem fun c _ => mul_mem (hpol a c) (hwm c))
      rw [Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have h0 : w - wp = 0 := by
      have := congrArg (D.map (HahnSeries.ofPowerSeries ℤ k) *ᵥ ·) hd
      simpa [Matrix.mulVec_mulVec, hDC'] using this
    have : w i = wp i := sub_eq_zero.1 (congrFun h0 i)
    exact (show w i ∈ polarSubalgebra k by rw [this]; exact hwm i)
  · rw [Matrix.mul_assoc, (mul_eq_one_comm (a := A) (b := A')).1 hAA', Matrix.mul_one]

end LanglandsSatake
