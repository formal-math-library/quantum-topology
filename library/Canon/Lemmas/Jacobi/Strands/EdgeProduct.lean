/-
Products of direction forms in slope coordinates.
-/
import Canon.Lemmas.Jacobi.Invariance.Closed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products of direction forms in slope coordinates

A direction off the horizontal plane is given by its hemisphere and its two slopes `a`, `b`; the
normalised area form is there `± ρ(a, b) da ∧ db`.  An antisymmetrised product over edges of two by
two minors, one for the two rows of each edge, is a multiple of the determinant of all rows.

## Main definitions

* `Jacobi.Strands.hemisphereDensity`: the function `ρ`.

## Main results

* `Jacobi.Strands.solidAngleForm_eq_slopes`
* `Jacobi.Strands.sum_perm_prod_minors`
* `Jacobi.Strands.integrable_prod_hemisphereDensity`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold MeasureTheory

noncomputable section

namespace Jacobi.Strands

/-- The area form of total mass one in the two slopes of a direction. -/
def hemisphereDensity (a b : ℝ) : ℝ := (4 * Real.pi * Real.sqrt (1 + a ^ 2 + b ^ 2) ^ 3)⁻¹

theorem hemisphereDensity_nonneg (a b : ℝ) : 0 ≤ hemisphereDensity a b := by
  unfold hemisphereDensity
  positivity

theorem continuous_hemisphereDensity :
    Continuous fun q : ℝ × ℝ => hemisphereDensity q.1 q.2 := by
  unfold hemisphereDensity
  refine Continuous.inv₀ (by fun_prop) fun q => ?_
  positivity

/-- The solid angle form in the slopes. -/
theorem solidAngleForm_eq_slopes (G A B : EuclideanSpace ℝ (Fin 3)) (hG : G 2 ≠ 0) :
    solidAngleForm G ![A, B] =
      Real.sign (G 2) * hemisphereDensity (G 0 / G 2) (G 1 / G 2) *
        ((G 2)⁻¹ * (A 0 - G 0 / G 2 * A 2) * ((G 2)⁻¹ * (B 1 - G 1 / G 2 * B 2)) -
          (G 2)⁻¹ * (A 1 - G 1 / G 2 * A 2) * ((G 2)⁻¹ * (B 0 - G 0 / G 2 * B 2))) := by
  have hn : ‖G‖ = |G 2| * Real.sqrt (1 + (G 0 / G 2) ^ 2 + (G 1 / G 2) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, ← Real.sqrt_sq_eq_abs (G 2),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hs : Real.sign (G 2) = |G 2| / G 2 := by
    rcases lt_or_gt_of_ne hG with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, neg_div, div_self hG]
    · rw [Real.sign_of_pos h, abs_of_pos h, div_self hG]
  have h0 : |G 2| ≠ 0 := abs_ne_zero.2 hG
  have hq : Real.sqrt (1 + (G 0 / G 2) ^ 2 + (G 1 / G 2) ^ 2) ≠ 0 := by positivity
  have hsq : |G 2| ^ 4 = G 2 ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [Convergence.solidAngleForm_eq, hn, hs, hemisphereDensity, Convergence.tripleDet]
  generalize Real.sqrt (1 + (G 0 / G 2) ^ 2 + (G 1 / G 2) ^ 2) = q at hq ⊢
  generalize hr : |G 2| = r at h0 hsq ⊢
  field_simp
  rw [hsq]
  ring

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}

/-- A product of the values of a function at the half-edges, edge by edge. -/
theorem prod_eq_prod_tails (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (f : H → ℝ) : ∏ a, f a = ∏ h ∈ T, f h * f (p h) := by
  rw [← Finset.prod_mul_prod_compl T f, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_bij' (fun a _ => p a) (fun a _ => p a) ?_ ?_ (fun a _ => hp a)
    (fun a _ => hp a) (fun a _ => by rw [hp a])
  · intro a ha
    rw [Finset.mem_compl] at ha
    rw [hT, hp a]
    exact ha
  · intro a ha
    rw [Finset.mem_compl]
    exact fun h => (hT a).1 ha h

omit [Fintype H] [DecidableEq H] in
/-- Two half-edges chosen as tails belong to different edges. -/
theorem pair_ne_of_mem (hT : ∀ h, h ∈ T ↔ p h ∉ T) {a b : H} (ha : a ∈ T) (hb : b ∈ T) :
    p a ≠ b :=
  fun e => (hT a).1 ha (e ▸ hb)

/-- The exchange of the two halves of each edge with tail in a set. -/
theorem exists_flip (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) :
    ∀ K ⊆ T, ∃ π : Equiv.Perm H, ((Equiv.Perm.sign π : ℤ) : ℝ) = (-1) ^ K.card ∧
      ∀ h ∈ T, π h = (if h ∈ K then p h else h) ∧ π (p h) = if h ∈ K then h else p h := by
  intro K
  induction K using Finset.induction with
  | empty => exact fun _ => ⟨1, by simp, fun h _ => by simp⟩
  | @insert a K ha ih =>
    intro hK
    obtain ⟨haT, hKT⟩ := Finset.insert_subset_iff.1 hK
    obtain ⟨π, hπ, hv⟩ := ih hKT
    have hne : a ≠ p a := fun e => pair_ne_of_mem hT haT haT e.symm
    refine ⟨Equiv.swap a (p a) * π, ?_, fun h hh => ?_⟩
    · simp only [map_mul, Equiv.Perm.sign_swap hne, Finset.card_insert_of_notMem ha,
        Units.val_mul, Int.cast_mul, hπ, pow_succ]
      push_cast
      ring
    · obtain ⟨h1, h2⟩ := hv h hh
      simp only [Equiv.Perm.mul_apply, h1, h2, Finset.mem_insert]
      rcases eq_or_ne h a with rfl | hha
      · simp [ha]
      · have e1 : Equiv.swap a (p a) h = h :=
          Equiv.swap_apply_of_ne_of_ne hha (fun e => pair_ne_of_mem hT haT hh e.symm)
        have e2 : Equiv.swap a (p a) (p h) = p h :=
          Equiv.swap_apply_of_ne_of_ne (pair_ne_of_mem hT hh haT) fun e => hha (hp.injective e)
        simp only [hha, false_or]
        constructor <;> split_ifs <;> assumption

/-- The antisymmetrised product of the minors of the rows of the edges is a multiple of the
determinant. -/
theorem sum_perm_prod_minors (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (M : Matrix H H ℝ) :
    ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ h ∈ T, (M h (σ h) * M (p h) (σ (p h)) - M (p h) (σ h) * M h (σ (p h))) =
      2 ^ T.card * M.det := by
  simp_rw [Finset.prod_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ K ∈ T.powerset, ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((-1) ^ K.card * (∏ h ∈ T \ K, M h (σ h) * M (p h) (σ (p h))) *
        ∏ h ∈ K, M (p h) (σ h) * M h (σ (p h))) = M.det := by
    intro K hK
    rw [Finset.mem_powerset] at hK
    obtain ⟨π, hsgn, hπ⟩ := exists_flip hp hT K hK
    have hprod : ∀ σ : Equiv.Perm H, (∏ h ∈ K, M (p h) (σ h) * M h (σ (p h))) *
        ∏ h ∈ T \ K, M h (σ h) * M (p h) (σ (p h)) = ∏ a, M (π a) (σ a) := fun σ => by
      rw [prod_eq_prod_tails hp hT, ← Finset.prod_sdiff hK, mul_comm]
      congr 1 <;> refine Finset.prod_congr rfl fun h hh => ?_
      · obtain ⟨h1, h2⟩ := hπ h (Finset.mem_sdiff.1 hh).1
        rw [h1, h2, if_neg (Finset.mem_sdiff.1 hh).2, if_neg (Finset.mem_sdiff.1 hh).2]
      · obtain ⟨h1, h2⟩ := hπ h (hK hh)
        rw [h1, h2, if_pos hh, if_pos hh]
    have hdet : ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, M (π a) (σ a) =
        (-1) ^ K.card * M.det := by
      rw [← hsgn, ← Matrix.det_permute π M, ← Matrix.det_transpose, Matrix.det_apply']
      rfl
    calc _ = (-1) ^ K.card *
          ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a, M (π a) (σ a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by rw [← hprod σ]; ring
      _ = M.det := by
          rw [hdet, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
  rw [Finset.sum_congr rfl key, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  simp

/-- The product of the densities of all edges is integrable. -/
theorem integrable_prod_hemisphereDensity (hp : Function.Involutive p)
    (hT : ∀ h, h ∈ T ↔ p h ∉ T) :
    Integrable fun u : H → ℝ => ∏ h ∈ T, hemisphereDensity (u h) (u (p h)) := by
  obtain ⟨g, hg, hgi⟩ : ∃ g : ℝ → ℝ,
      g = (fun x => (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) ∧ Integrable g :=
    ⟨_, rfl, integrable_rpow_neg_one_add_norm_sq (by norm_num)⟩
  have hprod : Integrable (fun u : H → ℝ => ∏ a, g (u a)) :=
    Integrable.fintype_prod (f := fun _ : H => g) fun _ => hgi
  refine (hprod.const_mul ((4 * Real.pi)⁻¹ ^ T.card)).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
  · exact continuous_finsetProd _ fun h _ =>
      Continuous.comp (g := fun q : ℝ × ℝ => hemisphereDensity q.1 q.2)
        (f := fun u : H → ℝ => (u h, u (p h))) continuous_hemisphereDensity
        ((continuous_apply (A := fun _ => ℝ) h).prodMk (continuous_apply (A := fun _ => ℝ) (p h)))
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun h _ => hemisphereDensity_nonneg _ _),
    prod_eq_prod_tails hp hT (fun a => g (u a)), ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun h _ => hemisphereDensity_nonneg _ _) fun h _ => ?_
  rw [hemisphereDensity, mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [hg, Real.norm_eq_abs, sq_abs]
  set a := u h ^ 2
  set b := u (p h) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  rw [← Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
    show -((1 / 2 : ℝ) * ((3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ) / 2) by push_cast; ring,
    Real.rpow_mul (by positivity), Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)

end Jacobi.Strands

end
