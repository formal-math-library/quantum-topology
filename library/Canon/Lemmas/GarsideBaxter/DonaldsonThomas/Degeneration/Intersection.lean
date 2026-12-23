import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.Triangle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The line where two members of two flags meet

For `n + n' = m + 1` the span of the first `n` columns of `A` and that of the first `n'` columns
of `B` meet in a line, with coordinates given by determinants.  A determinant of a list of vectors
orthogonal to that line, completed by one more vector, is proportional to the product of that
vector with the line.  For frames of monomials the extreme coordinates of the line are led by one
permutation.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.meetVector`: the coordinates of the line.

## Main statements

* `GarsideBaxter.DonaldsonThomas.rowsDet_mul_meetVector`: the proportionality.
* `GarsideBaxter.DonaldsonThomas.leads_abs_meetVector_zero`: the first coordinate.
* `GarsideBaxter.DonaldsonThomas.abs_meetVector_last`: the last one, by reversing the coordinates.
-/

open Filter Topology Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {m : ℕ}

/-- The positions of `A` in the list of columns `A₀`, then the first `n'` columns of `B`
backwards, then `A₁, A₂, …`. -/
def IsLeftPos (n' j : ℕ) : Prop :=
  j = 0 ∨ n' < j

/-- Whether a position is on the left is decidable. -/
instance (n' j : ℕ) : Decidable (IsLeftPos n' j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The entries at the positions of the list of columns, for the vectors `u` of the coordinates
in `A` and `v` of those in `B`. -/
def meetRow (n' : ℕ) (u v : ℕ → ℝ) (j : ℕ) : ℝ :=
  if IsLeftPos n' j then u (j - n') else v (n' - j)

/-- A position of `A`. -/
theorem meetRow_left {n' j : ℕ} (h : IsLeftPos n' j) (u v : ℕ → ℝ) :
    meetRow n' u v j = u (j - n') :=
  if_pos h

/-- A position of `B`. -/
theorem meetRow_right {n' j : ℕ} (h : ¬IsLeftPos n' j) (u v : ℕ → ℝ) :
    meetRow n' u v j = v (n' - j) :=
  if_neg h

/-- The matrix whose first row is given and whose others are the rows of the two lists of
columns. -/
def meetMatrix (A B : Matrix (Fin m) (Fin m) ℝ) (n' : ℕ) (u v : ℕ → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun R j => Fin.cons (α := fun _ => ℝ) (meetRow n' u v j)
    (fun r : Fin m => meetRow n' (fun l => colVec A l r) (fun l => colVec B l r) j) R

/-- **The meeting line** of the first `m + 1 - n'` columns of `A` and the first `n'` of `B`. -/
def meetVector (A B : Matrix (Fin m) (Fin m) ℝ) (n' : ℕ) (k : Fin m) : ℝ :=
  (meetMatrix A B n' (fun l => colVec A l k) 0).det

variable {A B : Matrix (Fin m) (Fin m) ℝ} {n' : ℕ}

/-- The determinant is linear in the first row. -/
theorem exists_det_meetMatrix (A B : Matrix (Fin m) (Fin m) ℝ) (n' : ℕ) :
    ∃ C : Fin (m + 1) → ℝ, ∀ u v, (meetMatrix A B n' u v).det =
      ∑ j : Fin (m + 1), meetRow n' u v j * C j := by
  refine ⟨fun j => (-1) ^ (j : ℕ) * (Matrix.det
    ((meetMatrix A B n' 0 0).submatrix Fin.succ j.succAbove)), fun u v => ?_⟩
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (meetMatrix A B n' u v).submatrix Fin.succ j.succAbove =
      (meetMatrix A B n' 0 0).submatrix Fin.succ j.succAbove := by
    ext r c
    simp [meetMatrix]
  rw [h]
  simp [meetMatrix]
  ring

/-- The coordinates with the two lists exchanged are opposite. -/
theorem det_meetMatrix_right (A B : Matrix (Fin m) (Fin m) ℝ) (n' : ℕ) (k : Fin m) :
    (meetMatrix A B n' 0 fun l => colVec B l k).det = -meetVector A B n' k := by
  obtain ⟨C, hC⟩ := exists_det_meetMatrix A B n'
  have h0 : (meetMatrix A B n' (fun l => colVec A l k) fun l => colVec B l k).det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm <| by
      funext j
      simp [meetMatrix]
  rw [meetVector, eq_neg_iff_add_eq_zero, hC, hC, ← Finset.sum_add_distrib, ← h0, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold meetRow
  split <;> simp

/-- A vector orthogonal to the first `m + 1 - n'` columns of `A` is orthogonal to the line. -/
theorem meetVector_dotProduct_left (hn' : n' ≤ m) (h : Fin m → ℝ)
    (hh : ∀ l, l + n' ≤ m → h ⬝ᵥ colVec A l = 0) :
    h ⬝ᵥ meetVector A B n' = 0 := by
  obtain ⟨C, hC⟩ := exists_det_meetMatrix A B n'
  simp only [dotProduct, meetVector, hC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := j.isLt
  by_cases hj : IsLeftPos n' (j : ℕ)
  · simp only [meetRow_left hj, ← mul_assoc, ← Finset.sum_mul]
    have := hh (j - n') (by unfold IsLeftPos at hj; omega)
    rw [dotProduct] at this
    rw [this, zero_mul]
  · simp [meetRow_right hj]

/-- A vector orthogonal to the first `n'` columns of `B` is orthogonal to the line. -/
theorem meetVector_dotProduct_right (h : Fin m → ℝ)
    (hh : ∀ l, l < n' → h ⬝ᵥ colVec B l = 0) :
    h ⬝ᵥ meetVector A B n' = 0 := by
  obtain ⟨C, hC⟩ := exists_det_meetMatrix A B n'
  have he : ∀ k, meetVector A B n' k = -(meetMatrix A B n' 0 fun l => colVec B l k).det := fun k =>
    by rw [det_meetMatrix_right, neg_neg]
  simp only [dotProduct, he, hC, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : IsLeftPos n' (j : ℕ)
  · simp [meetRow_left hj]
  · simp only [meetRow_right hj, ← mul_assoc, ← Finset.sum_mul]
    have := hh (n' - j) (by unfold IsLeftPos at hj; omega)
    rw [dotProduct] at this
    rw [this, zero_mul]

/-- **Proportionality.**  For a list of vectors orthogonal to the line, completed by one vector,
the determinant is proportional to the product of that vector with the line. -/
theorem rowsDet_mul_meetVector {l : List (Fin m → ℝ)} (hl : l.length + 1 = m)
    (horth : ∀ h ∈ l, h ⬝ᵥ meetVector A B n' = 0) (hne : meetVector A B n' ≠ 0) (p q : Fin m) :
    meetVector A B n' q * rowsDet (l ++ [Pi.single p 1]) =
      meetVector A B n' p * rowsDet (l ++ [Pi.single q 1]) := by
  set η := meetVector A B n'
  set v : Fin m → ℝ := η q • Pi.single p 1 - η p • Pi.single q 1 with hv
  have hvη : v ⬝ᵥ η = 0 := by
    simp [hv, sub_dotProduct, mul_comm]
  have hz : rowsDet (l ++ [v]) = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨η, hne, funext fun i => ?_⟩
    have hi := i.isLt
    simp only [Pi.zero_apply, Matrix.mulVec, rowsMatrix, Matrix.of_apply]
    rcases Nat.lt_or_ge i l.length with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getElem?_eq_getElem h]
      exact horth _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h,
        show (i : ℕ) - l.length = 0 by omega]
      simpa using hvη
  rw [← rowsDetLinear_apply l [] (by omega), hv, map_sub, map_smul, map_smul,
    rowsDetLinear_apply, rowsDetLinear_apply, sub_eq_zero, smul_eq_mul, smul_eq_mul] at hz
  exact hz

/-- The sum over the positions of the list. -/
theorem sum_meetRow (hn' : n' ≤ m) (u v : ℕ → ℝ) :
    ∑ j : Fin (m + 1), meetRow n' u v j =
      ∑ l ∈ Finset.range (m + 1 - n'), u l + ∑ l ∈ Finset.range n', v l := by
  rw [Fin.sum_univ_eq_sum_range (fun j => meetRow n' u v j), Finset.sum_range_succ',
    show m + 1 - n' = (m - n') + 1 by omega, Finset.sum_range_succ' _ (m - n')]
  conv_lhs => rw [show Finset.range m = Finset.range (n' + (m - n')) by
    rw [show n' + (m - n') = m by omega]]
  rw [Finset.sum_range_add, ← Finset.sum_range_reflect v n']
  have h0 : meetRow n' u v 0 = u 0 := by simp [meetRow, IsLeftPos]
  have h1 : ∀ j ∈ Finset.range n', meetRow n' u v (j + 1) = v (n' - 1 - j) := fun j hj => by
    have := Finset.mem_range.1 hj
    simp [meetRow, IsLeftPos, show ¬n' < j + 1 by omega, show n' - (j + 1) = n' - 1 - j by omega]
  have h2 : ∀ j ∈ Finset.range (m - n'), meetRow n' u v (n' + j + 1) = u (j + 1) := fun j _ => by
    simp [meetRow, IsLeftPos, show n' < n' + j + 1 by omega,
      show n' + j + 1 - n' = j + 1 by omega]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, h0]
  ring

/-- If the first coordinate of the line is not zero, no vector other than zero with first
coordinate zero lies in both spans. -/
theorem eq_zero_of_meetVector_ne_zero (hm : 0 < m) (hn' : n' ≤ m)
    (hne : meetVector A B n' ⟨0, hm⟩ ≠ 0) {z : Fin m → ℝ} (hz0 : z ⟨0, hm⟩ = 0) {α β : ℕ → ℝ}
    (hA : ∀ r, z r = ∑ l ∈ Finset.range (m + 1 - n'), colVec A l r * α l)
    (hB : ∀ r, z r = ∑ l ∈ Finset.range n', colVec B l r * β l) : z = 0 := by
  by_contra hz
  set w : Fin (m + 1) → ℝ := fun j => meetRow n' α (fun l => -β l) j with hw
  refine hne (Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, fun h0 => hz (funext fun r => ?_), ?_⟩)
  · rw [hA, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    have := congrFun h0 ⟨if l = 0 then 0 else n' + l, by split <;> omega⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp only [hw, if_true, Pi.zero_apply] at this
      rw [meetRow_left (Or.inl rfl), Nat.zero_sub] at this
      rw [this, mul_zero]
    · simp only [hw, if_neg hpos.ne', Pi.zero_apply] at this
      rw [meetRow_left (Or.inr (by omega)), Nat.add_sub_cancel_left] at this
      rw [this, mul_zero]
  · funext R
    have hmul : ∀ (u v : ℕ → ℝ), ∑ j : Fin (m + 1), meetRow n' u v j * w j =
        ∑ l ∈ Finset.range (m + 1 - n'), u l * α l - ∑ l ∈ Finset.range n', v l * β l := by
      intro u v
      have h := sum_meetRow hn' (fun l => u l * α l) (fun l => -(v l * β l))
      rw [Finset.sum_neg_distrib] at h
      rw [sub_eq_add_neg, ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hw, meetRow]
      split <;> simp
    simp only [Matrix.mulVec, dotProduct, meetMatrix, Matrix.of_apply, Pi.zero_apply]
    refine Fin.cases ?_ (fun r => ?_) R
    · simp only [Fin.cons_zero]
      rw [hmul, ← hA ⟨0, hm⟩, hz0]
      simp
    · simp only [Fin.cons_succ]
      rw [hmul, ← hA r, ← hB r, sub_self]

/-- The exponents and the leading permutation of the first coordinate: rows of two frames of
monomials, the first frame with the Monge inequality, the second with the opposite one. -/
theorem leads_abs_meetVector_zero {φ ψ : ℕ → ℕ → ℤ} {sA sB : ℕ → ℝ} (hsA : ∀ r, |sA r| = 1)
    (hsB : ∀ r, |sB r| = 1) (hm : 0 < m) {p q : ℕ} (h : p + q + 1 = m) (hφ : IsMonge m (p + 1) φ)
    (hψ : IsMonge m (q + 1) fun r l => -ψ r l)
    (hcross : ∀ r r' l l', r < r' → r' < m → l < p + 1 → l' < q + 1 →
      φ r' l + ψ r l' < φ r l + ψ r' l') :
    Leads (fun t => |meetVector (monomialMatrix φ sA t) (monomialMatrix ψ sB t) (q + 1)
        ⟨0, hm⟩|)
      (φ 0 0 + ∑ l ∈ Finset.range p, φ (q + 1 + l) (l + 1) +
        ∑ l ∈ Finset.range (q + 1), ψ (q - l) l) 1 := by
  set pr : Fin (m + 1) → Fin (m + 1) → Prop := fun R j =>
    if IsLeftPos (q + 1) (j : ℕ) then (R : ℕ) ≠ 1 else (R : ℕ) ≠ 0 with hpr
  set e : Fin (m + 1) → Fin (m + 1) → ℤ := fun R j =>
    if IsLeftPos (q + 1) (j : ℕ) then φ ((R : ℕ) - 1) (j - (q + 1))
      else ψ ((R : ℕ) - 1) (q + 1 - j) with he
  set κ : Fin (m + 1) → Fin (m + 1) → ℝ := fun R j =>
    if IsLeftPos (q + 1) (j : ℕ) then sA ((R : ℕ) - 1) else sB ((R : ℕ) - 1) with hκ
  set M : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun t =>
    (meetMatrix (monomialMatrix φ sA t) (monomialMatrix ψ sB t) (q + 1)
      (fun l => colVec (monomialMatrix φ sA t) l ⟨0, hm⟩) 0).updateRow (⟨0, hm⟩ : Fin m).succ
      (fun j => meetRow (q + 1) 0 (fun l => colVec (monomialMatrix ψ sB t) l ⟨0, hm⟩) j) with hM
  have hentry : ∀ t (R j : Fin (m + 1)),
      M t R j = if pr R j then κ R j * t ^ e R j else 0 := by
    intro t R j
    have hj := j.isLt
    have hval : ∀ (c : ℕ → ℕ → ℤ) (s : ℕ → ℝ) (l : ℕ) (r : Fin m), l < m →
        colVec (monomialMatrix c s t) l r = s r * t ^ c r l := fun c s l r hl => by
      rw [colVec, dif_pos hl]
      rfl
    simp only [hM, Matrix.updateRow_apply, hpr, hκ, he]
    refine Fin.cases ?_ (fun r => ?_) R
    · rw [if_neg (Fin.succ_ne_zero _).symm]
      simp only [meetMatrix, Matrix.of_apply, Fin.cons_zero, Fin.val_zero, Nat.zero_sub]
      by_cases hjA : IsLeftPos (q + 1) (j : ℕ)
      · rw [meetRow_left hjA, hval _ _ _ _ (by unfold IsLeftPos at hjA; omega)]
        simp [hjA]
      · rw [meetRow_right hjA]
        simp [hjA]
    · simp only [meetMatrix, Matrix.of_apply, Fin.cons_succ, Fin.val_succ, Fin.succ_inj,
        Nat.add_sub_cancel]
      have hr0 : (r : ℕ) + 1 ≠ 1 ↔ r ≠ ⟨0, hm⟩ := by simp [Fin.ext_iff]
      by_cases hr : r = ⟨0, hm⟩ <;> by_cases hjA : IsLeftPos (q + 1) (j : ℕ)
      · rw [if_pos hr, meetRow_left hjA]
        simp [hjA, hr]
      · rw [if_pos hr, meetRow_right hjA, hval _ _ _ _ (by unfold IsLeftPos at hjA; omega)]
        simp [hjA, hr]
      · rw [if_neg hr, meetRow_left hjA, hval _ _ _ _ (by unfold IsLeftPos at hjA; omega)]
        simp [hjA, hr0, hr]
      · rw [if_neg hr, meetRow_right hjA, hval _ _ _ _ (by unfold IsLeftPos at hjA; omega)]
        simp [hjA]
  have hl := leads_det pr e κ 1 ?_ ?_ M ?_ ?_
  · have hdet : ∀ t, |(M t).det| = |meetVector (monomialMatrix φ sA t) (monomialMatrix ψ sB t)
        (q + 1) ⟨0, hm⟩| := by
      intro t
      rw [meetVector, ← Matrix.det_updateRow_add_smul_self
        (meetMatrix (monomialMatrix φ sA t) (monomialMatrix ψ sB t) (q + 1)
          (fun l => colVec (monomialMatrix φ sA t) l ⟨0, hm⟩) 0)
        (Fin.succ_ne_zero (⟨0, hm⟩ : Fin m)) (-1 : ℝ), hM]
      refine congrArg (fun b => |(Matrix.updateRow _ _ b).det|) (funext fun j => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, meetMatrix, Matrix.of_apply, Fin.cons_succ,
        Fin.cons_zero, meetRow]
      split <;> simp
    refine Eq.mp (congrArg₂ (fun e k => Leads _ e k) ?_ ?_)
      (hl.abs.congr' (Eventually.of_forall hdet))
    · simp only [Equiv.Perm.one_apply]
      have := Fin.sum_univ_eq_sum_range (fun j : ℕ => if IsLeftPos (q + 1) j then
        φ (j - 1) (j - (q + 1)) else ψ (j - 1) (q + 1 - j)) (m + 1)
      simp only [he]
      rw [this, Finset.sum_range_succ', if_pos (show IsLeftPos (q + 1) 0 from Or.inl rfl),
        ← Finset.sum_range_reflect (fun l => ψ (q - l) l) (q + 1)]
      conv_lhs => rw [show Finset.range m = Finset.range ((q + 1) + p) by
        rw [show q + 1 + p = m by omega]]
      rw [Finset.sum_range_add,
        Finset.sum_congr (s₁ := Finset.range (q + 1)) rfl
          (g := fun j => ψ (q - (q + 1 - 1 - j)) (q + 1 - 1 - j)) fun j hj => by
          have := Finset.mem_range.1 hj
          rw [if_neg (by unfold IsLeftPos; omega), show j + 1 - 1 = q - (q + 1 - 1 - j) by omega,
            show q + 1 - (j + 1) = q + 1 - 1 - j by omega],
        Finset.sum_congr (s₁ := Finset.range p) rfl
          (g := fun l => φ (q + 1 + l) (l + 1)) fun j _ => by
          rw [if_pos (by unfold IsLeftPos; omega), show q + 1 + j + 1 - 1 = q + 1 + j by omega,
            show q + 1 + j + 1 - (q + 1) = j + 1 by omega]]
      simp only [Nat.zero_sub]
      ring
    · rw [abs_mul, Finset.abs_prod]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, abs_one, one_mul]
      exact Finset.prod_eq_one fun i _ => by simp only [hκ]; split <;> simp [hsA, hsB]
  · intro j
    have := j.isLt
    simp only [hpr, Equiv.Perm.one_apply]
    split_ifs with hjA <;> unfold IsLeftPos at hjA <;> omega
  · intro σ hσ i j _ hj hlt hlt' _
    simp only [Equiv.Perm.one_apply] at hj hlt hlt'
    rw [Fin.lt_def] at hlt hlt'
    have hi' := hσ i
    have hj' := hσ j
    have := j.isLt
    have := (σ i).isLt
    simp only [hpr, hj] at hi' hj' ⊢
    simp only [he]
    by_cases hiA : IsLeftPos (q + 1) (i : ℕ) <;> by_cases hjA : IsLeftPos (q + 1) (j : ℕ) <;>
      simp only [hiA, hjA, if_true, if_false] at hi' hj' ⊢ <;> unfold IsLeftPos at hiA hjA
    · refine ⟨hi', ?_⟩
      linarith [hφ ((i : ℕ) - 1) ((σ i : ℕ) - 1) (i - (q + 1)) (j - (q + 1)) (by omega) (by omega)
        (by omega) (by omega)]
    · omega
    · refine ⟨by omega, ?_⟩
      linarith [hcross ((i : ℕ) - 1) ((σ i : ℕ) - 1) (j - (q + 1)) (q + 1 - i) (by omega)
        (by omega) (by omega) (by omega)]
    · refine ⟨hi', ?_⟩
      linarith [hψ ((i : ℕ) - 1) ((σ i : ℕ) - 1) (q + 1 - j) (q + 1 - i) (by omega) (by omega)
        (by omega) (by omega)]
  · intro t _ R j hp
    rw [hentry, if_pos hp]
  · intro t _ R j hp
    rw [hentry, if_neg hp]

/-- **The last coordinate** is, up to sign, the first one of the two frames with reversed rows and
exchanged. -/
theorem abs_meetVector_last (hm : 0 < m) {p q : ℕ} (h : p + q + 1 = m) :
    |meetVector A B (q + 1) ⟨m - 1, by omega⟩| =
      |meetVector (B.submatrix Fin.rev id) (A.submatrix Fin.rev id) (p + 1) ⟨0, hm⟩| := by
  set ρ : Fin (m + 1) → Fin (m + 1) := fun R =>
    Fin.cons (α := fun _ => Fin (m + 1)) 0 (fun r : Fin m => r.rev.succ) R with hρ
  set π : Fin (m + 1) → Fin (m + 1) := fun j =>
    ⟨if (j : ℕ) = 0 then q + 1 else if (j : ℕ) = p + 1 then 0
      else if (j : ℕ) < p + 1 then q + 1 + (p + 1 - j) else q + 1 - (j - (p + 1)), by
      split_ifs <;> omega⟩ with hπ
  have hρb : Function.Bijective ρ := Finite.injective_iff_bijective.1 fun a b => by
    refine Fin.cases ?_ (fun r => ?_) a <;> refine Fin.cases ?_ (fun r' => ?_) b <;>
      simp [hρ, (Fin.succ_ne_zero _).symm]
  have hπb : Function.Bijective π := Finite.injective_iff_bijective.1 fun a b hab => by
    have := a.isLt
    have := b.isLt
    simp only [hπ, Fin.ext_iff] at hab ⊢
    split_ifs at hab <;> omega
  have hsub : meetMatrix (B.submatrix Fin.rev id) (A.submatrix Fin.rev id) (p + 1)
      (fun l => colVec (B.submatrix Fin.rev id) l ⟨0, hm⟩) 0 =
      (meetMatrix A B (q + 1) 0 (fun l => colVec B l ⟨m - 1, by omega⟩)).submatrix
        (Equiv.ofBijective ρ hρb) (Equiv.ofBijective π hπb) := by
    have hcol : ∀ (C : Matrix (Fin m) (Fin m) ℝ) l r,
        colVec (C.submatrix Fin.rev id) l r = colVec C l r.rev := by
      intro C l r
      simp only [colVec]
      split_ifs <;> simp
    ext R j
    have := j.isLt
    have hrow : ∀ u v u' v' : ℕ → ℝ, (∀ l, l ≤ q → u' l = v l) → (∀ l, l ≤ p → v' l = u l) →
        meetRow (p + 1) u' v' j = meetRow (q + 1) u v (π j) := by
      intro u v u' v' hu hv
      simp only [hπ]
      rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = p + 1 ∨ (0 < (j : ℕ) ∧ (j : ℕ) < p + 1) ∨
        p + 1 < (j : ℕ) by omega) with h0 | h0 | h0 | h0
      · rw [if_pos h0, meetRow_left (Or.inl h0), meetRow_right (by unfold IsLeftPos; omega),
          hu _ (by omega)]
        congr 1
        omega
      · rw [if_neg (by omega), if_pos h0, meetRow_right (by unfold IsLeftPos; omega),
          meetRow_left (Or.inl rfl), hv _ (by omega)]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos h0.2,
          meetRow_right (by unfold IsLeftPos; omega), meetRow_left (Or.inr (by omega)),
          hv _ (by omega)]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), meetRow_left (Or.inr h0),
          meetRow_right (by unfold IsLeftPos; omega), hu _ (by omega)]
        congr 1
        omega
    simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply, meetMatrix, Matrix.of_apply]
    refine Fin.cases ?_ (fun r => ?_) R
    · simp only [hρ, Fin.cons_zero]
      refine hrow _ _ _ _ (fun l _ => ?_) fun l _ => rfl
      rw [hcol]
      congr 1
    · simp only [hρ, Fin.cons_succ]
      exact hrow _ _ _ _ (fun l _ => hcol B l r) fun l _ => hcol A l r
  rw [meetVector, meetVector, hsub,
    show ∀ (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (e f : Equiv.Perm (Fin (m + 1))),
      |(N.submatrix e f).det| = |N.det| from fun N e f => by
        rw [show N.submatrix e f = (N.submatrix e id).submatrix id f from rfl, Matrix.det_permute',
          Matrix.det_permute, abs_mul, abs_mul]
        simp [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (Units.isUnit _)],
    det_meetMatrix_right, abs_neg]
  rfl

end

end GarsideBaxter.DonaldsonThomas
