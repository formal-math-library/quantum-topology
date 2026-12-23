/-
Flattenings of decorated triangulations with positive shapes.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CycleRow
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Existence of flattenings

The arguments of positive complete shapes, divided by `π`, solve the equations of a flattening in
real numbers, up to even numbers along the loops.  The squared areas of a decoration move them to
integers: their shift is a difference of edge rows, orthogonal to edges and loops.  A cycle that
meets a loop once then corrects its even number.

## Main results

* `TuraevViro.GluedTetrahedra.sum_arg_edge`: the angles around each edge add up to `2π`.
* `TuraevViro.GluedTetrahedra.Decoration.exists_flattening`: a flattening along given loops.
-/

noncomputable section

open Finset Real
open UpperHalfSpace (edgeParameters)

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

theorem arg_mem_Ioo {w : ℂ} (hw : 0 < w.im) : Complex.arg w ∈ Set.Ioo 0 π :=
  ⟨(Complex.arg_nonneg_iff.2 hw.le).lt_of_ne fun h => hw.ne' (Complex.arg_eq_zero_iff.1 h.symm).2,
    (Complex.arg_le_pi w).lt_of_ne fun h => hw.ne' (Complex.arg_eq_pi_iff.1 h).2⟩

/-- The angles of a positive tetrahedron add up to `π`. -/
theorem sum_arg_edgeParameters {w : ℂ} (hw : 0 < w.im) :
    ∑ j, Complex.arg (edgeParameters w j) = π := by
  have h0 : w ≠ 0 := fun h => by simp [h] at hw
  have h1 : 1 - w ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    exact hw.ne' this
  have hne : ∀ j, edgeParameters w j ≠ 0 :=
    Decoration.edgeParameters_ne_zero h0 fun h => h1 (by rw [h, sub_self])
  have hprod : edgeParameters w 0 * edgeParameters w 1 * edgeParameters w 2 = -1 := by
    simp only [edgeParameters, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  have hang : ((∑ j, Complex.arg (edgeParameters w j) : ℝ) : Real.Angle) =
      ((π : ℝ) : Real.Angle) := by
    rw [Fin.sum_univ_three, Real.Angle.coe_add, Real.Angle.coe_add,
      ← Complex.arg_mul_coe_angle (hne 0) (hne 1),
      ← Complex.arg_mul_coe_angle (mul_ne_zero (hne 0) (hne 1)) (hne 2), hprod, Complex.arg_neg_one]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have h := fun j => arg_mem_Ioo (Decoration.im_edgeParameters_pos hw j)
  rw [Fin.sum_univ_three] at hk ⊢
  have hk0 : k = 0 := by
    have e1 : (-1 : ℝ) < k := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * π), (h 0).1, (h 1).1,
        (h 2).1, pi_pos]
    have e2 : (k : ℝ) < 1 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * π), (h 0).2, (h 1).2,
        (h 2).2, pi_pos]
    have : -1 < k := by exact_mod_cast e1
    have : k < 1 := by exact_mod_cast e2
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

/-- **The angles around each edge add up to `2π`.** -/
theorem sum_arg_edge (hT : T.IsTorusCusped) {z : T.Tet → ℂ} (him : ∀ t, 0 < (z t).im)
    (hprod : ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * Complex.arg (edgeParameters (z t) j) = 2 * π := by
  classical
  have hne : ∀ t j, edgeParameters (z t) j ≠ 0 := fun t j h => by
    have := Decoration.im_edgeParameters_pos (him t) j
    simp [h] at this
  have hang := fun t j => arg_mem_Ioo (Decoration.im_edgeParameters_pos (him t) j)
  have hk : ∀ x, ∃ k : ℤ, ∑ t, ∑ j, (T.edgeCount x t j : ℝ) *
      Complex.arg (edgeParameters (z t) j) = k * (2 * π) := by
    intro x
    have he : Complex.exp (∑ t, ∑ j, (T.edgeCount x t j : ℂ) *
        Complex.log (edgeParameters (z t) j)) = 1 := by
      simp only [Complex.exp_sum, Complex.exp_nat_mul, Complex.exp_log (hne _ _), hprod]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 he
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simpa [Complex.im_sum, Complex.log_im] using this
  choose k hk using hk
  have hk1 : ∀ x, 1 ≤ k x := by
    intro x
    obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge x
    have hpos : 0 < ∑ t', ∑ j, (T.edgeCount (T.joinEdge t a b) t' j : ℝ) *
        Complex.arg (edgeParameters (z t') j) := by
      have hnn : ∀ t' j, 0 ≤ (T.edgeCount (T.joinEdge t a b) t' j : ℝ) *
          Complex.arg (edgeParameters (z t') j) := fun t' j =>
        mul_nonneg (Nat.cast_nonneg _) (hang t' j).1.le
      refine sum_pos' (fun t' _ => sum_nonneg fun j _ => hnn t' j) ⟨t, mem_univ _, ?_⟩
      refine sum_pos' (fun j _ => hnn t j) ⟨(TetEdge.join a b).parameterIndex, mem_univ _,
        mul_pos ?_ (hang t _).1⟩
      rw [Nat.cast_pos, edgeCount, card_pos]
      exact ⟨TetEdge.join a b, mem_filter.2 ⟨mem_univ _, rfl, rfl⟩⟩
    rw [hk] at hpos
    have : (0 : ℝ) < k (T.joinEdge t a b) := pos_of_mul_pos_left hpos (by positivity)
    exact_mod_cast this
  have htot : ∑ x, (k x : ℝ) * (2 * π) = Fintype.card T.Edge * (2 * π) := by
    simp only [← hk]
    rw [sum_comm, sum_congr rfl fun t _ => sum_comm]
    have : ∀ t j, ∑ x, (T.edgeCount x t j : ℝ) * Complex.arg (edgeParameters (z t) j) =
        2 * Complex.arg (edgeParameters (z t) j) := fun t j => by
      rw [← sum_mul]
      have := T.sum_mul_edgeCount (fun _ => (1 : ℝ)) t j
      simp only [one_mul, pairWeight] at this
      rw [this]
      norm_num
    simp only [this, ← mul_sum, sum_arg_edgeParameters (him _), sum_const, card_univ, nsmul_eq_mul,
      hT.card_edge_eq_card_tet]
    ring
  have hsum : ∑ x, k x = ∑ _x : T.Edge, (1 : ℤ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← sum_mul] at htot
    exact_mod_cast mul_right_cancel₀ (by positivity) htot
  rw [hk, ← (sum_eq_sum_iff_of_le fun x _ => hk1 x).1 hsum.symm e (mem_univ e)]
  simp

namespace Decoration

variable (D : T.Decoration)

open Classical in
/-- Integers with the sums of a flattening on tetrahedra and edges and even sums along the loops
of trivial holonomy. -/
theorem exists_evenFlattening (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (him : ∀ t, 0 < (z t).im)
    (hprod : ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) :
    ∃ f : T.Tet → Fin 3 → ℤ, (∀ t, ∑ j, f t j = 1) ∧
      (∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) ∧
      ∀ L : T.CuspLoop, L.holonomy z = 1 → ∃ m, ∑ t, ∑ j, L.cornerCount t j * f t j = 2 * m := by
  let u : T.Edge → ℝ := fun x => Complex.arg (D.edgeAreaSq x) / 2
  let P : T.Tet → Fin 3 → ℝ := T.pairWeight u
  have hint : ∀ t j, ∃ n : ℤ,
      Complex.arg (edgeParameters (z t) j) - (P t (j + 1) - P t (j + 2)) = π * n := by
    intro t j
    have hsq : ∀ j, ((Complex.arg (D.pairProd t j * D.pairProd t j) : ℝ) : Real.Angle) =
        ((2 * P t j : ℝ) : Real.Angle) := fun j => by
      rw [← sq, D.pairProd_sq, Complex.arg_mul_coe_angle (D.edgeAreaSq_ne_zero _)
        (D.edgeAreaSq_ne_zero _), ← Real.Angle.coe_add]
      simp only [P, pairWeight, u]
      congr 1
      ring
    have hp : edgeParameters (z t) j * edgeParameters (z t) j =
        D.pairProd t (j + 1) * D.pairProd t (j + 1) /
          (D.pairProd t (j + 2) * D.pairProd t (j + 2)) := by
      rw [D.edgeParameters_eq hz, neg_mul_neg, div_mul_div_comm]
    have hne := D.pairProd_ne_zero t
    have he : edgeParameters (z t) j ≠ 0 := by
      rw [D.edgeParameters_eq hz]
      exact neg_ne_zero.2 (div_ne_zero (hne _) (hne _))
    have h : ((2 * Complex.arg (edgeParameters (z t) j) : ℝ) : Real.Angle) =
        ((2 * P t (j + 1) - 2 * P t (j + 2) : ℝ) : Real.Angle) := by
      rw [two_mul, Real.Angle.coe_add, ← Complex.arg_mul_coe_angle he he, hp,
        Complex.arg_div_coe_angle (mul_ne_zero (hne _) (hne _)) (mul_ne_zero (hne _) (hne _)),
        hsq, hsq, ← Real.Angle.coe_sub]
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    exact ⟨n, by linarith⟩
  choose f hf using hint
  refine ⟨f, fun t => ?_, fun e => ?_, fun L hL => ?_⟩
  · have h : ∑ j, π * (f t j : ℝ) = π := by
      simp only [← hf, sum_sub_distrib, sum_arg_edgeParameters (him t), Fin.sum_univ_three,
        show (0 : Fin 3) + 1 = 1 by rfl, show (1 : Fin 3) + 1 = 2 by rfl,
        show (2 : Fin 3) + 1 = 0 by rfl, show (0 : Fin 3) + 2 = 2 by rfl,
        show (1 : Fin 3) + 2 = 0 by rfl, show (2 : Fin 3) + 2 = 1 by rfl]
      ring
    rw [← mul_sum] at h
    exact_mod_cast mul_left_cancel₀ pi_ne_zero (h.trans (mul_one π).symm)
  · have hzero : ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (P t (j + 1) - P t (j + 2)) = 0 := by
      have h := sum_pairWeight_wedge hT.1 (fun x => (u x : ℂ)) (Pi.single e 1)
      have hs : ∀ t j, T.pairWeight (Pi.single e (1 : ℂ)) t j = (T.edgeCount e t j : ℂ) :=
        fun t j => by rw [← T.sum_mul_edgeCount]; simp [Pi.single_apply]
      have hu : ∀ t j, T.pairWeight (fun x => (u x : ℂ)) t j = (P t j : ℂ) := fun t j => by
        simp [P, pairWeight]
      have : ((∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (P t (j + 1) - P t (j + 2)) : ℝ) : ℂ) = 0 := by
        rw [← h, Complex.ofReal_sum]
        refine sum_congr rfl fun t _ => ?_
        simp only [hs, hu, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 by rfl,
          show (1 : Fin 3) + 1 = 2 by rfl, show (2 : Fin 3) + 1 = 0 by rfl,
          show (0 : Fin 3) + 2 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl,
          show (2 : Fin 3) + 2 = 1 by rfl]
        push_cast
        ring
      exact_mod_cast this
    have h : ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (π * f t j) = 2 * π := by
      simp only [← hf, mul_sub (T.edgeCount e _ _ : ℝ) (Complex.arg _), sum_sub_distrib, hzero,
        sum_arg_edge hT him hprod e, sub_zero]
    simp only [mul_left_comm _ π, ← mul_sum] at h
    exact_mod_cast mul_left_cancel₀ pi_ne_zero (h.trans (mul_comm 2 π))
  · have he : Complex.exp (∑ t, ∑ j, (L.cornerCount t j : ℂ) *
        Complex.log (edgeParameters (z t) j)) = 1 := by
      have hne : ∀ t j, edgeParameters (z t) j ≠ 0 := fun t j h => by
        have := im_edgeParameters_pos (him t) j
        simp [h] at this
      simp only [Complex.exp_sum, Complex.exp_int_mul, Complex.exp_log (hne _ _)]
      exact hL
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 he
    have hm' := congrArg Complex.im hm
    simp [Complex.im_sum, Complex.log_im] at hm'
    refine ⟨m, ?_⟩
    have h : ∑ t, ∑ j, (L.cornerCount t j : ℝ) * (π * f t j) = π * (2 * m) := by
      simp only [← hf, mul_sub (L.cornerCount _ _ : ℝ) (Complex.arg _), sum_sub_distrib, hm', P,
        sum_cornerCount_mul_sub, sub_zero]
      ring
    simp only [mul_left_comm _ π, ← mul_sum] at h
    exact_mod_cast mul_left_cancel₀ pi_ne_zero h

open Classical in
/-- **Existence of flattenings** along loops, one on each cusp, each met once by some cycle. -/
theorem exists_flattening (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (hz : ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2)) (him : ∀ t, 0 < (z t).im)
    (hcs : T.IsCompleteShape z) {ι : Type*} [Fintype ι] (L : ι → T.CuspLoop) (c : ι ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (hdual : ∀ k, ∃ φ ∈ T.cuspCycles (c k),
      T.cuspPairing (T.complexFlux (loopFlux (L k))) (T.complexFlux φ) = 1) :
    ∃ f, ∀ k, T.IsCombinatorialFlattening (L k) f := by
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := D.exists_evenFlattening hT hz him hcs.2.2.1
  choose m hm using fun k => hf₃ (L k) (hcs.2.2.2 (L k))
  choose φ hφ hpair using hdual
  refine ⟨fun t j => f t j - ∑ i, m i * cycleRow (φ i) t j, fun k => ⟨hT.1, fun t => ?_,
    fun e => ?_, ?_⟩⟩
  · rw [sum_sub_distrib, hf₁, sum_comm]
    simp only [← mul_sum, sum_cycleRow (isCuspCycle_of_mem (hφ _)).sum_eq_zero, mul_zero,
      sum_const_zero, sub_zero]
  · have h0 : ∀ i, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * cycleRow (φ i) t j = 0 := fun i => by
      have h := sum_pairWeight_mul_cycleRow (Pi.single e (1 : ℂ))
        (isCuspCycle_of_mem (hφ i)).map
      simp only [cycleRow_complexFlux] at h
      have hs : ∀ t j, T.pairWeight (Pi.single e (1 : ℂ)) t j = (T.edgeCount e t j : ℂ) :=
        fun t j => by rw [← T.sum_mul_edgeCount]; simp [Pi.single_apply]
      simp only [hs] at h
      exact_mod_cast h
    simp only [mul_sub, sum_sub_distrib, hf₂, mul_sum]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    simp only [mul_left_comm _ (m _), ← mul_sum, h0, mul_zero, sum_const_zero, sub_zero]
  · have h2 : ∀ i, ∑ t, ∑ j, (L k).cornerCount t j * cycleRow (φ i) t j =
        if i = k then 2 else 0 := fun i => by
      have h := sum_cornerCount_mul_cycleRow hT.1 (L k) (isCuspCycle_of_mem (hφ i)).map
      simp only [cycleRow_complexFlux] at h
      by_cases hik : i = k
      · subst hik
        rw [hpair i, mul_one] at h
        rw [if_pos rfl]
        exact_mod_cast h
      · have hz : T.cuspPairing (T.complexFlux (loopFlux (L k))) (T.complexFlux (φ i)) = 0 := by
          refine cuspPairing_eq_zero_of_disjoint fun t a => ?_
          by_cases ha : T.cuspAt t a = c k
          · refine Or.inr fun b => ?_
            show ((φ i t a b : ℤ) : ℂ) = 0
            rw [eq_zero_of_mem_cuspCycles (hφ i) (fun h => hik (c.injective (h.symm.trans ha))) b,
              Int.cast_zero]
          · refine Or.inl fun b => ?_
            show ((loopFlux (L k) t a b : ℤ) : ℂ) = 0
            rw [eq_zero_of_mem_cuspCycles (loopFlux_mem_cuspCycles (L k))
              (by rw [hc k]; exact ha) b, Int.cast_zero]
        rw [hz, mul_zero] at h
        rw [if_neg hik]
        exact_mod_cast h
    simp only [mul_sub, sum_sub_distrib, hm, mul_sum]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
    simp only [mul_left_comm _ (m _), ← mul_sum, h2, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      if_true]
    ring

end Decoration

end TuraevViro.GluedTetrahedra

end
