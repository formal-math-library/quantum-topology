/-
The coordinates of positive configurations of three and four flags.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TriangleMinors
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Coordinates of positive configurations

For the triple `E⁺, E⁻, u E⁻` the minor `Δ_{a,b,c}` is a sign, which depends on `a` alone, times a
positive minor of `u`.  So a positive triple of flags is generic and its vertex functions are
positive.  For a positive quadruple the edge functions of the diagonal from the first to the third
flag are positive: the last column of the inverse of a totally positive unitriangular matrix
alternates in sign.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isGenericTriple_of_isPositiveTuple`
* `GarsideBaxter.HigherTeichmuller.vertexCoordinate_pos`, `edgeCoordinate_pos`
-/

open Matrix FockGoncharov
open scoped MatrixGroups
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_pos)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The sign of the reversal of `c` indices. -/
theorem sign_revPerm (c : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : ℝ) = (-1) ^ c.choose 2 := by
  have hs : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) = (-1) ^ ∑ r : Fin c, (r : ℕ) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_pow_card (b := -1) fun i hi => if_neg ?_, Fin.card_Iio]
    simpa [Fin.rev_lt_rev] using (Finset.mem_Iio.1 hi).le
  rw [hs, Fin.sum_univ_eq_sum_range (fun r => r), Finset.sum_range_id, ← Nat.choose_two_right]
  simp

/-- The last column of the inverse of a totally positive unitriangular matrix alternates. -/
theorem exists_inv_apply_last {n : ℕ} {u : GL (Fin (n + 1)) ℝ} (hu : IsTotallyPositiveUnipotent u)
    (i : Fin (n + 1)) : ∃ r : ℝ, 0 < r ∧
      ((u⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i (Fin.last n) =
        (-1) ^ (n + (i : ℕ)) * r := by
  have hdet : (u : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1 := by
    rw [det_of_isUpperTriangular hu.2.1]
    exact Finset.prod_eq_one fun i _ => hu.1 i
  refine ⟨_, minor_pos hu.2 (r := (Fin.last n).succAbove) (c := i.succAbove)
    (Fin.strictMono_succAbove _) (Fin.strictMono_succAbove _) fun p => ?_, ?_⟩
  · rw [Fin.succAbove_last]
    simp only [Fin.succAbove]
    split_ifs <;> simp [Fin.le_def]
  · rw [Matrix.coe_units_inv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul,
      Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_last]

/-- The window of `u` that is the minor `Δ_{a,b,c}(E⁺, E⁻, u E⁻)`. -/
theorem exists_frameMinor_eq {u : GL (Fin m) ℝ} (hu : IsTotallyPositiveUnipotent u) {a b c : ℕ}
    (h : a + b + c = m) : ∃ r : ℝ, 0 < r ∧
      frameMinor ![1, ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ),
        ((u * revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)] a b c =
      (-1) ^ (m - a).choose 2 * r := by
  rw [frameMinor_normalForm _ h]
  set N : Matrix (Fin c) (Fin c) ℝ := (u : Matrix (Fin m) (Fin m) ℝ).submatrix
    (fun p => ⟨a + p, by omega⟩) fun q => ⟨m - c + q, by omega⟩ with hN
  have hpos : 0 < N.det := minor_pos hu.2
    (fun p q hpq => Fin.mk_lt_mk.2 (Nat.add_lt_add_left hpq _))
    (fun p q hpq => Fin.mk_lt_mk.2 (Nat.add_lt_add_left hpq _))
    fun p => Fin.mk_le_mk.2 (by omega)
  refine ⟨N.det, hpos, ?_⟩
  have hM : (Matrix.of fun p q : Fin c => entryArray
      ((u * revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) (a + p) (0 + q)) =
      N.submatrix id Fin.revPerm := by
    ext p q
    simp only [of_apply, entryArray, submatrix_apply, id_eq, hN, Fin.revPerm_apply]
    rw [dif_pos ⟨by omega, by omega⟩, mul_revFrame_apply]
    refine congrArg _ (Fin.ext ?_)
    simp only [Fin.val_rev]
    have := q.2
    omega
  rw [blockMinor, hM, det_permute', windowSign, sign_revPerm, ← mul_assoc,
    ← pow_add]
  congr 2
  rw [show m - a = b + c by omega, choose_two_add b c]
  ring

/-- Three positive flags in their normal form. -/
theorem exists_normalForm_of_isPositiveTuple {F : Fin 3 → RealFlag m} (hF : IsPositiveTuple F) :
    ∃ g u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧
      F = fun i => ((g * ![1, revFrame, u * revFrame] i : GL (Fin m) ℝ) : RealFlag m) := by
  obtain ⟨g, u, hu, h⟩ := hF
  refine ⟨g⁻¹, u 0, hu 0, funext fun i => ?_⟩
  have hi := h i
  rw [← inv_smul_smul g (F i), hi]
  fin_cases i <;> simp [minusFlag_eq, plusFlag]

/-- Four positive flags, moved so that the first and the third are `E⁺` and `E⁻`. -/
theorem exists_normalForm_four {F : Fin 4 → RealFlag m} (hF : IsPositiveTuple F) :
    ∃ g u v : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ IsTotallyPositiveUnipotent v ∧
      F = fun i => ((g * ![1, u⁻¹ * revFrame, revFrame, v * revFrame] i : GL (Fin m) ℝ) :
        RealFlag m) := by
  obtain ⟨g, u, hu, h⟩ := hF
  refine ⟨g⁻¹ * u 0, u 0, u 1, hu 0, hu 1, funext fun i => ?_⟩
  have hi := h i
  rw [← inv_smul_smul g (F i), hi]
  fin_cases i
  · have h0 : u 0 • plusFlag m = plusFlag m := (smul_plusFlag_eq_self_iff _).2 (hu 0).2.1
    simp only [Fin.zero_eta, if_true, Matrix.cons_val_zero, mul_one]
    rw [← h0, smul_smul]
    exact (coe_eq_smul_plusFlag _).symm
  all_goals simp [minusFlag_eq, List.range_succ, mul_assoc]

/-- **A positive triple is generic.** -/
theorem isGenericTriple_of_isPositiveTuple {F : Fin 3 → RealFlag m} (hF : IsPositiveTuple F) :
    IsGenericTriple F := by
  obtain ⟨g, u, hu, rfl⟩ := exists_normalForm_of_isPositiveTuple hF
  rw [isGenericTriple_mk_iff]
  intro a ha
  rw [Fin.sum_univ_three] at ha
  rw [HigherTeichmuller.wedgeMinor_mul_left, wedgeMinor_three _ a ha]
  refine mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero ?_
  obtain ⟨r, hr, hr'⟩ := exists_frameMinor_eq hu ha
  simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_one]
  rw [hr']
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hr.ne'

/-- **The vertex functions of a positive triple are positive.** -/
theorem vertexCoordinate_pos {F : Fin 3 → RealFlag m} (hF : IsPositiveTuple F) (a : TripleIndex m) :
    0 < vertexCoordinate F a.1 := by
  obtain ⟨g, u, hu, rfl⟩ := exists_normalForm_of_isPositiveTuple hF
  obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
  have e : (fun i => ((g * ![1, revFrame, u * revFrame] i : GL (Fin m) ℝ) : RealFlag m)) =
      fun i => Matrix.ProjGenLinGroup.mk g •
        ((![1, revFrame, u * revFrame] i : GL (Fin m) ℝ) : RealFlag m) := rfl
  rw [e, vertexCoordinate_smul, vertexCoordinate_eq_frameVertexRatio _ _ hs hpos,
    show (fun i => ((![1, revFrame, u * revFrame] i : GL (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ)) = ![1, ((revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ),
        ((u * revFrame : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)] from
      funext fun i => by fin_cases i <;> rfl, frameVertexRatio]
  have h0 := Nat.pos_of_ne_zero (hpos 0)
  have h1 := Nat.pos_of_ne_zero (hpos 1)
  have h2 := Nat.pos_of_ne_zero (hpos 2)
  obtain ⟨r₁, p₁, e₁⟩ := exists_frameMinor_eq hu (a := a.1 0 - 1) (b := a.1 1 + 1) (c := a.1 2)
    (by omega)
  obtain ⟨r₂, p₂, e₂⟩ := exists_frameMinor_eq hu (a := a.1 0) (b := a.1 1 - 1) (c := a.1 2 + 1)
    (by omega)
  obtain ⟨r₃, p₃, e₃⟩ := exists_frameMinor_eq hu (a := a.1 0 + 1) (b := a.1 1) (c := a.1 2 - 1)
    (by omega)
  obtain ⟨r₄, p₄, e₄⟩ := exists_frameMinor_eq hu (a := a.1 0 + 1) (b := a.1 1 - 1) (c := a.1 2)
    (by omega)
  obtain ⟨r₅, p₅, e₅⟩ := exists_frameMinor_eq hu (a := a.1 0) (b := a.1 1 + 1) (c := a.1 2 - 1)
    (by omega)
  obtain ⟨r₆, p₆, e₆⟩ := exists_frameMinor_eq hu (a := a.1 0 - 1) (b := a.1 1) (c := a.1 2 + 1)
    (by omega)
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  have hone : ∀ n : ℕ, ((-1 : ℝ)) ^ n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  rw [show ∀ x y z : ℝ, x * r₁ * (y * r₂) * (z * r₃) / (z * r₄ * (y * r₅) * (x * r₆)) =
    x * y * z / (x * y * z) * (r₁ * r₂ * r₃ / (r₄ * r₅ * r₆)) from fun x y z => by ring,
    div_self (mul_ne_zero (mul_ne_zero (hone _) (hone _)) (hone _)), one_mul]
  positivity

/-- The minor with the first vector of `u⁻¹ E⁻` between standard vectors and opposite ones. -/
theorem exists_rowsDet_inv_eq {n : ℕ} {u : GL (Fin (n + 1)) ℝ} (hu : IsTotallyPositiveUnipotent u)
    {i b : ℕ} (hib : i + b = n) : ∃ s : ℝ, 0 < s ∧
      rowsDet (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i ++
        ([colVec ((u⁻¹ * revFrame : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0] ++
          prefixCols ((revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) b)) =
        (-1) ^ (n + i + b.choose 2) * s := by
  set t := ((u⁻¹ * revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with ht
  set R := ((revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with hR
  obtain ⟨s, hs, hs'⟩ := exists_inv_apply_last hu ⟨i, by omega⟩
  refine ⟨s, hs, ?_⟩
  have h1 := rowsDet_move (prefixCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i)
    (prefixCols R b) [] (colVec t 0) (by simp; omega)
  have h2 := rowsDet_window (K := ℝ) (m := n + 1) (a := i) (b := b) (c := 1) (by omega)
    fun _ => colVec t 0
  simp only [List.range_one, List.map_singleton, det_fin_one, of_apply, Fin.val_zero,
    add_zero] at h2
  simp only [List.append_nil, length_prefixCols, List.singleton_append] at h1 ⊢
  rw [h1, hR, h2, windowSign, show (colVec t 0) ⟨i, by omega⟩ = (-1) ^ (n + i) * s from ?_]
  · rw [mul_one, pow_add (-1 : ℝ) (n + i), pow_add]
    have sq : ((-1 : ℝ) ^ b) * (-1) ^ b = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination ((-1 : ℝ) ^ b.choose 2 * (-1) ^ (n + i) * s) * sq
  · rw [← hs', colVec, dif_pos (by omega : 0 < n + 1), transpose_apply, ht, mul_revFrame_apply]
    rfl

/-- The two signs of an edge function agree. -/
theorem edge_sign_eq {n a : ℕ} (ha : 0 < a) (ham : a < n + 1) :
    (-1 : ℝ) ^ (n + 1 - a).choose 2 * (-1) ^ (n + (a - 1) + (n + 1 - a).choose 2) =
      (-1) ^ (n + 1 - (a - 1)).choose 2 * (-1) ^ (n + a + (n - a).choose 2) := by
  rw [← pow_add, ← pow_add, show n + 1 - (a - 1) = n - a + 1 + 1 by omega,
    show n + 1 - a = n - a + 1 by omega, Nat.choose_succ_succ' (n - a + 1) 1,
    Nat.choose_succ_succ' (n - a) 1, Nat.choose_one_right, Nat.choose_one_right,
    show n + a = n + (a - 1) + 1 by omega]
  generalize n + (a - 1) = y
  generalize n - a = x
  generalize x.choose 2 = z
  ring

/-- **The edge functions of a positive quadruple are positive**, on the diagonal from the first
to the third flag. -/
theorem edgeCoordinate_pos {F : Fin 4 → RealFlag m} (hF : IsPositiveTuple F) {a : ℕ} (ha : 0 < a)
    (ham : a < m) : 0 < edgeCoordinate F a := by
  obtain ⟨g, u, v, hu, hv, rfl⟩ := exists_normalForm_four hF
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have e : (fun i => ((g * ![1, u⁻¹ * revFrame, revFrame, v * revFrame] i : GL (Fin (n + 1)) ℝ) :
      RealFlag (n + 1))) = fun i => Matrix.ProjGenLinGroup.mk g •
        ((![(![1, revFrame, v * revFrame] : Fin 3 → GL (Fin (n + 1)) ℝ) 0, u⁻¹ * revFrame,
          (![1, revFrame, v * revFrame] : Fin 3 → GL (Fin (n + 1)) ℝ) 1,
          (![1, revFrame, v * revFrame] : Fin 3 → GL (Fin (n + 1)) ℝ) 2] i :
            GL (Fin (n + 1)) ℝ) : RealFlag (n + 1)) := rfl
  rw [e, edgeCoordinate_smul, edgeCoordinate_eq_frameEdgeRatio _ _ ha ham, frameEdgeRatio,
    show (fun i => ((![1, revFrame, v * revFrame] i : GL (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      ![1, ((revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
        ((v * revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)] from
      funext fun i => by fin_cases i <;> rfl]
  set t := ((u⁻¹ * revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with ht
  set R := ((revFrame : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with hR
  obtain ⟨r₁, p₁, e₁⟩ := exists_frameMinor_eq hv (a := a) (b := n + 1 - a - 1) (c := 1) (by omega)
  obtain ⟨r₂, p₂, e₂⟩ := exists_frameMinor_eq hv (a := a - 1) (b := n + 1 - a) (c := 1) (by omega)
  obtain ⟨s₁, q₁, f₁⟩ := exists_rowsDet_inv_eq hu (i := a - 1) (b := n + 1 - a) (by omega)
  obtain ⟨s₂, q₂, f₂⟩ := exists_rowsDet_inv_eq hu (i := a) (b := n + 1 - a - 1) (by omega)
  rw [← ht, ← hR] at f₁ f₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, ← hR] at *
  rw [show ∀ (x : ℕ), n + 1 - x - 1 = n - x from fun x => by omega] at *
  rw [e₁, e₂, f₁, f₂, show ∀ x y z w : ℝ, x * r₁ * (y * s₁) / (z * r₂ * (w * s₂)) =
    x * y / (z * w) * (r₁ * s₁ / (r₂ * s₂)) from fun x y z w => by ring, edge_sign_eq ha ham,
    div_self (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))), one_mul]
  positivity

end GarsideBaxter.HigherTeichmuller
