import Canon.Lemmas.FockGoncharov.Atlas.FlagFrame
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.LayerValues
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Reversal

/-!
# Frames of the dual flags

The inverse transpose with the columns reversed and signed is a frame of the dual flag. Three
generic frames are, up to coordinates and upper triangular changes, three frames of determinant
one in normal form; the minors of their dual frames are layer minors.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Involution.dualFrame`: the frame of the dual flag.
* `GarsideBaxter.DonaldsonThomas.Involution.normalFrames`: the normal form, as units.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.exists_dualFrame_mul`: the change of a dual frame.
* `GarsideBaxter.DonaldsonThomas.Involution.exists_eq_normalFrames`: the normal form exists.
* `GarsideBaxter.DonaldsonThomas.Involution.layerMinor_dual_normalFrames`: the minors of its
  dual frames.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups
open GarsideBaxter.HigherTeichmuller (revFrame_mul_apply mul_revFrame_apply)

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {K : Type*} [Field K] {m : ℕ}

/-- The diagonal matrix of alternating signs. -/
def signDiag : GL (Fin m) K where
  val := diagonal fun j => (-1) ^ (j : ℕ)
  inv := diagonal fun j => (-1) ^ (j : ℕ)
  val_inv := by simp [← mul_pow]
  inv_val := by simp [← mul_pow]

/-- The frame of the dual flag: the inverse transpose with the columns reversed and signed. -/
def dualFrame (g : GL (Fin m) K) : GL (Fin m) K :=
  contragredientGL g * revFrame * signDiag

/-- The diagonal matrix with `c` in the last place and one elsewhere. -/
def lastScale (c : Kˣ) : GL (Fin m) K where
  val := diagonal fun j => if (j : ℕ) + 1 = m then (c : K) else 1
  inv := diagonal fun j => if (j : ℕ) + 1 = m then ((c⁻¹ : Kˣ) : K) else 1
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun j => ?_)
    split_ifs <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun j => ?_)
    split_ifs <;> simp

/-- The normal form of three frames, as units. -/
def normalFrames (M : GL (Fin m) K) : Fin 3 → GL (Fin m) K :=
  ![1, revFrame * lastScale ((-1) ^ m.choose 2), M]

/-! ### Triangular changes of frames -/

/-- The signs are upper triangular. -/
theorem signDiag_mem_borelUpper : (signDiag : GL (Fin m) K) ∈ borelUpper m K :=
  blockTriangular_diagonal _

/-- The scaling of the last place is upper triangular. -/
theorem lastScale_mem_borelUpper (c : Kˣ) : (lastScale c : GL (Fin m) K) ∈ borelUpper m K :=
  blockTriangular_diagonal _

/-- The frame of the dual flag. -/
theorem isDualFlag_dualFrame (g : GL (Fin m) K) :
    IsDualFlag (g : Flag K m) (dualFrame g : Flag K m) := by
  rw [dualFrame, QuotientGroup.mk_mul_of_mem _ signDiag_mem_borelUpper]
  exact (isDualFlag_normalForm g).2.2

/-- The diagonal products of upper triangular matrices multiply. -/
theorem diagProd_mul_borel {b b' : GL (Fin m) K} (hb : b ∈ borelUpper m K)
    (hb' : b' ∈ borelUpper m K) (n : ℕ) :
    diagProd (b * b').val n = diagProd b.val n * diagProd b'.val n := by
  simp only [diagProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  split_ifs
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single r]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hb (show id l < id r from h), zero_mul]
      · rw [hb' (show id r < id l from h), mul_zero]
    · simp
  · rw [one_mul]

/-- The diagonal products of the signs. -/
theorem diagProd_signDiag {n : ℕ} (hn : n ≤ m) :
    diagProd (signDiag : GL (Fin m) K).val n = (-1) ^ n.choose 2 := by
  rw [diagProd_eq_prod _ hn]
  simp only [signDiag, diagonal_apply_eq, Fin.val_castLE, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

/-- The diagonal products of the scaling of the last place. -/
theorem diagProd_lastScale (c : Kˣ) {n : ℕ} (hn : n ≤ m) :
    diagProd (lastScale c : GL (Fin m) K).val n = if 0 < m ∧ n = m then (c : K) else 1 := by
  rw [diagProd_eq_prod _ hn]
  simp only [lastScale, diagonal_apply_eq, Fin.val_castLE]
  split_ifs with h
  · obtain ⟨hm, rfl⟩ := h
    rw [Finset.prod_eq_single ⟨n - 1, by omega⟩, if_pos (show n - 1 + 1 = n by omega)]
    · exact fun r _ hr => if_neg fun e =>
        hr (Fin.ext (show (r : ℕ) = n - 1 by omega))
    · simp
  · exact Finset.prod_eq_one fun r _ => if_neg (by omega)

/-- The determinant of the scaling of the last vector. -/
private theorem det_lastScale (c : Kˣ) :
    (lastScale c : GL (Fin m) K).val.det = if 0 < m then (c : K) else 1 := by
  have e := diagProd_lastScale (m := m) c le_rfl
  rw [diagProd_eq_prod _ le_rfl] at e
  simp only [Fin.castLE_refl, and_true] at e
  rw [← e, det_of_isUpperTriangular (lastScale_mem_borelUpper c)]

/-- Alternating the signs twice is the identity. -/
private theorem signDiag_mul_signDiag : (signDiag : GL (Fin m) K) * signDiag = 1 :=
  Units.ext (signDiag : GL (Fin m) K).val_inv

/-- A reversed and signed inverse transpose of an upper triangular matrix. -/
private theorem signed_conj_apply (b : GL (Fin m) K) (i j : Fin m) :
    (signDiag * (revFrame * contragredientGL b * revFrame) * signDiag : GL (Fin m) K).val i j =
      (-1) ^ (i : ℕ) * (b⁻¹).val j.rev i.rev * (-1) ^ (j : ℕ) := by
  show ((diagonal fun l : Fin m => (-1 : K) ^ (l : ℕ)) *
    (revFrame * contragredientGL b * revFrame : GL (Fin m) K).val *
      diagonal fun l : Fin m => (-1 : K) ^ (l : ℕ)) i j = _
  rw [mul_diagonal, diagonal_mul, mul_revFrame_apply, revFrame_mul_apply]
  rfl

/-- **The dual frame after a change of coordinates and frame.** -/
theorem exists_dualFrame_mul (A g : GL (Fin m) K) {b : GL (Fin m) K} (hb : b ∈ borelUpper m K) :
    ∃ b' ∈ borelUpper m K, dualFrame (A * g * b) = contragredientGL A * dualFrame g * b' ∧
      ∀ n, diagProd b'.val n = diagProd b.val (m - n) / diagProd b.val m := by
  refine ⟨signDiag * (revFrame * contragredientGL b * revFrame) * signDiag, fun i j hji => ?_, ?_,
    fun n => ?_⟩
  · have h0 : (b⁻¹).val j.rev i.rev = 0 := (borelUpper m K).inv_mem hb (Fin.rev_lt_rev.2 hji)
    rw [signed_conj_apply, h0, mul_zero, zero_mul]
  · simp only [dualFrame, map_mul, mul_assoc]
    rw [← mul_assoc signDiag signDiag, signDiag_mul_signDiag, one_mul,
      ← mul_assoc revFrame revFrame, revFrame_mul_self, one_mul]
  have hdiag : ∀ r : Fin m, (b⁻¹).val r r * b.val r r = 1 := fun r => by
    have e := congrArg (fun A : Matrix (Fin m) (Fin m) K => A r r) b.inv_mul
    rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_single r] at e
    · exact e
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [(borelUpper m K).inv_mem hb (show id l < id r from h), zero_mul]
      · rw [hb (show id r < id l from h), mul_zero]
    · simp
  rw [eq_div_iff (diagProd_ne_zero hb m)]
  simp only [diagProd, signed_conj_apply]
  rw [← Equiv.prod_comp Fin.revPerm fun r : Fin m => if (r : ℕ) < m then b.val r r else 1,
    ← Finset.prod_mul_distrib,
    ← Equiv.prod_comp Fin.revPerm fun r : Fin m => if (r : ℕ) < m - n then b.val r r else 1]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hr : ((r.rev : Fin m) : ℕ) = m - (r + 1) := Fin.val_rev r
  simp only [Fin.revPerm_apply, r.rev.isLt, if_true]
  by_cases h : (r : ℕ) < n
  · rw [if_pos h, if_neg (by omega)]
    have hs : (-1 : K) ^ (r : ℕ) * (-1) ^ (r : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination hdiag r.rev + (b⁻¹).val r.rev r.rev * b.val r.rev r.rev * hs
  · rw [if_neg h, if_pos (by omega), one_mul]

/-- The minor of three frames as a wedge of their columns. -/
private theorem frameMinor_eq_wedgeMinor (g : Fin 3 → GL (Fin m) K) {a b c : ℕ}
    (h : a + b + c = m) :
    frameMinor (fun i => (g i).val) a b c = wedgeMinor (colFrames g) ![a, b, c] := by
  rw [wedgeMinor_three g _ (by simpa using h)]
  rfl

/-- The minors after a change of coordinates and frames. -/
theorem frameMinor_change (A : GL (Fin m) K) (g u : Fin 3 → GL (Fin m) K)
    (hu : ∀ i, u i ∈ borelUpper m K) {a b c : ℕ} (h : a + b + c = m) :
    frameMinor (fun i => (A * g i * u i).val) a b c =
      A.val.det * (diagProd (u 0).val a * diagProd (u 1).val b * diagProd (u 2).val c) *
        frameMinor (fun i => (g i).val) a b c := by
  rw [frameMinor_eq_wedgeMinor _ h, frameMinor_eq_wedgeMinor g h,
    wedgeMinor_mul_borel (fun i => A * g i) u hu, wedgeMinor_mul_left, Fin.prod_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  ring

/-! ### The normal form -/

/-- The matrices of the normal form. -/
theorem coe_normalFrames (M : GL (Fin m) K) :
    (fun i => (normalFrames M i).val) = unitFrames M.val := by
  funext i
  fin_cases i
  · rfl
  · show (revFrame * lastScale ((-1) ^ m.choose 2) : GL (Fin m) K).val = _
    rw [Units.val_mul]
    simp [lastScale, unitFrames]
  · rfl

/-- **Generic frames are, up to coordinates and triangular changes, a normal form.** -/
theorem exists_eq_normalFrames (g : Fin 3 → GL (Fin m) K)
    (hg : IsGenericFrames fun i => (g i).val) :
    ∃ (A M : GL (Fin m) K) (b : Fin 3 → GL (Fin m) K), M.val.IsLowerTriangular ∧ M.val.det = 1 ∧
      (∀ i, b i ∈ borelUpper m K) ∧ g = fun i => A * normalFrames M i * b i := by
  obtain ⟨U, M, hM, e0, e1, e2⟩ :=
    exists_lowerTriangular_normalForm _ ((isGenericFrames_iff g).1 hg)
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective U
  set d : Kˣ := Units.mk0 M.val.det ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero with hd
  have e : ∀ i, ((normalFrames (M * lastScale d⁻¹) i : GL (Fin m) K) : Flag K m) =
      (A * g i : GL (Fin m) K) := fun i => by
    fin_cases i
    · exact e0.symm
    · exact (QuotientGroup.mk_mul_of_mem _ (lastScale_mem_borelUpper _)).trans e1.symm
    · exact (QuotientGroup.mk_mul_of_mem _ (lastScale_mem_borelUpper _)).trans e2.symm
  refine ⟨A⁻¹, M * lastScale d⁻¹, fun i => (normalFrames (M * lastScale d⁻¹) i)⁻¹ * (A * g i),
    ?_, ?_, fun i => QuotientGroup.eq.1 (e i), funext fun i => by group⟩
  · rw [Units.val_mul]
    exact hM.mul (blockTriangular_diagonal _)
  · rw [Units.val_mul, det_mul, det_lastScale]
    split_ifs with h
    · rw [← Units.val_mk0 ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero, ← hd,
        Units.mul_inv]
    · rw [mul_one, det_of_isLowerTriangular _ hM]
      exact Finset.prod_eq_one fun r _ => absurd r.pos h

/-- **The side `b = 0` of the tetrahedron consists of the minors of the dual frames.** -/
theorem layerMinor_dual_normalFrames (M : GL (Fin m) K) (hM : M.val.IsLowerTriangular)
    (hdet : M.val.det = 1) {a b c : ℕ} (h : a + b + c = m) :
    layerMinor M.val b c a =
      (if b = 0 then (-1) ^ m.choose 2 else 1) *
        frameMinor (fun i => (dualFrame (normalFrames M i)).val) a b c := by
  set L : GL (Fin m) K := lastScale ((-1) ^ m.choose 2) with hL
  obtain ⟨b', hb', hmul, hdiag⟩ := exists_dualFrame_mul (1 : GL (Fin m) K) revFrame
    (lastScale_mem_borelUpper ((-1 : Kˣ) ^ m.choose 2))
  have hrev : dualFrame (revFrame : GL (Fin m) K) = signDiag := by
    have e : contragredientGL (revFrame : GL (Fin m) K) = revFrame := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      show ((revFrame : GL (Fin m) K)⁻¹).val j i = _
      rw [inv_eq_of_mul_eq_one_right revFrame_mul_self]
      change (if i = j.rev then (1 : K) else 0) = if j = i.rev then 1 else 0
      exact if_congr (by rw [← Fin.rev_eq_iff, eq_comm]) rfl rfl
    rw [dualFrame, e, revFrame_mul_self, one_mul]
  rw [map_one, one_mul, one_mul, hrev, ← hL] at hmul
  let u : Fin 3 → GL (Fin m) K := ![signDiag, signDiag * b', signDiag]
  have hu : ∀ i, u i ∈ borelUpper m K := fun i => by
    fin_cases i
    · exact signDiag_mem_borelUpper
    · exact mul_mem signDiag_mem_borelUpper hb'
    · exact signDiag_mem_borelUpper
  have e : (fun i => (dualFrame (normalFrames M i)).val) = fun i => ((1 : GL (Fin m) K) *
      ![revFrame, 1, contragredientGL M * revFrame] i * u i).val := by
    funext i
    fin_cases i
    · show (dualFrame 1).val = (1 * revFrame * signDiag : GL (Fin m) K).val
      rw [dualFrame, map_one]
    · show (dualFrame (revFrame * L)).val = (1 * 1 * (signDiag * b') : GL (Fin m) K).val
      rw [hmul, one_mul, one_mul]
    · show (dualFrame M).val = (1 * (contragredientGL M * revFrame) * signDiag : GL (Fin m) K).val
      rw [dualFrame, one_mul]
  have e' : (fun i => ((![revFrame, 1, contragredientGL M * revFrame] :
      Fin 3 → GL (Fin m) K) i).val) = ![(revFrame : GL (Fin m) K).val, 1,
        (contragredientGL M * revFrame).val] := by
    funext i
    fin_cases i <;> rfl
  have hsq : ((-1 : K) ^ m.choose 2) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hne : ((-1 : K) ^ m.choose 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [e, frameMinor_change _ _ _ hu h, e', layerMinor_dual M hM h]
  simp only [u, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  rw [diagProd_mul_borel signDiag_mem_borelUpper hb', diagProd_signDiag (by omega),
    diagProd_signDiag (by omega), diagProd_signDiag (by omega), hdiag,
    diagProd_lastScale _ (Nat.sub_le m b), diagProd_lastScale _ le_rfl, hdet, Units.val_one,
    det_one, pow_add, pow_add]
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl, Nat.sub_zero]
    split_ifs with hm <;> simp <;> ring
  · rw [if_neg hb, if_neg (by omega), if_pos ⟨by omega, rfl⟩, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    field_simp
    simp only [hsq, one_mul]

end GarsideBaxter.DonaldsonThomas.Involution
