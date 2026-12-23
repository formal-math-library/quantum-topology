/-
Weak solutions of an equation with a small term of the order of the operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Parametrix
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Weak solutions with a small unbounded term

For an operator `T` and its formal adjoint `T'` every weak solution is a solution.  If both satisfy
the elliptic estimate, the same is true for `T + b` and `T' + b'`, where `b` and `b'` are adjoint
to each other and small on the domains; they need not be bounded on the Hilbert spaces.  The proof
solves `T x + b x + y = k`, `T' y + b' y - x = -h` and compares `x` with the weak solution `h`.

## Main results

* `FurtherProofs.PropertyP.IsAdjointPair.exists_add_eq`: the system without small terms.
* `FurtherProofs.PropertyP.IsAdjointPair.exists_eq_of_small`: weak solutions are solutions.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {j : X →L[ℝ] F} {T : X →L[ℝ] G} {j' : Y →L[ℝ] G} {T' : Y →L[ℝ] F}

namespace IsAdjointPair

variable (hT : IsAdjointPair j T j' T')
include hT

/-- **The system of the operator and its formal adjoint** has a solution. -/
theorem exists_add_eq {c : ℝ} (hc : ∀ x, ‖x‖ ≤ c * (‖T x‖ + ‖j x‖)) (k : G) (h : F) :
    ∃ x y, T x + j' y = k ∧ T' y - j x = h := by
  set L : X →L[ℝ] WithLp 2 (G × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ G F).symm.toContinuousLinearMap ∘L T.prod j
  have hL : ∀ x, ‖x‖ ≤ (2 * |c|).toNNReal * ‖L x‖ := fun x => by
    have h1 : ‖T x‖ ≤ ‖L x‖ := WithLp.norm_fst_le G (L x)
    have h2 : ‖j x‖ ≤ ‖L x‖ := WithLp.norm_snd_le G (L x)
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (hc x).trans ((mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans ?_)
    nlinarith [abs_nonneg c]
  have hcl : IsClosed (L.range : Set (WithLp 2 (G × F))) :=
    (AddMonoidHomClass.antilipschitz_of_bound L hL).isClosed_range L.uniformContinuous
  have : CompleteSpace L.range := hcl.completeSpace_coe
  set v : WithLp 2 (G × F) := WithLp.toLp 2 (k, -h)
  obtain ⟨x, hx⟩ := L.range.starProjection_apply_mem v
  have hort : ∀ x', ⟪v - L x, L x'⟫ = 0 := fun x' => by
    rw [show L x = L.range.starProjection v from hx]
    exact (Submodule.mem_orthogonal' _ _).1 (L.range.sub_starProjection_mem_orthogonal v) _
      ⟨x', rfl⟩
  obtain ⟨y, hy, hy'⟩ := hT.exists_eq (k - T x) (h + j x) fun x' => by
    have h1 := hort x'
    rw [WithLp.prod_inner_apply] at h1
    have h2 : ⟪k - T x, T x'⟫ + ⟪-h - j x, j x'⟫ = 0 := h1
    rw [inner_sub_left, inner_sub_left, inner_neg_left] at h2
    rw [inner_sub_left, inner_add_left]
    linarith
  exact ⟨x, y, by rw [hy, add_sub_cancel], by rw [hy', add_sub_cancel_right]⟩

omit [CompleteSpace X] [CompleteSpace F] [CompleteSpace G] in
/-- The norm of a solution. -/
theorem norm_add_sq (x : X) (y : Y) : ‖T x + j' y‖ ^ 2 + ‖T' y - j x‖ ^ 2 =
    (‖T x‖ ^ 2 + ‖j x‖ ^ 2) + (‖T' y‖ ^ 2 + ‖j' y‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real, hT.inner_eq, real_inner_comm (T' y)]
  ring

/-- **Weak solutions of an equation with a small term are solutions.** -/
theorem exists_eq_of_small [CompleteSpace Y] {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, ‖x‖ ≤ c * (‖T x‖ + ‖j x‖))
    (hc' : ∀ y, ‖y‖ ≤ c * (‖T' y‖ + ‖j' y‖)) {b : X →L[ℝ] G} {b' : Y →L[ℝ] F}
    (hbb' : ∀ x y, ⟪b x, j' y⟫ = ⟪j x, b' y⟫) {ε : ℝ} (hε0 : 0 ≤ ε) (hb : ∀ x, ‖b x‖ ≤ ε * ‖x‖)
    (hb' : ∀ y, ‖b' y‖ ≤ ε * ‖y‖) (hε : 4 * (c * ε) ≤ 1) {h : F} {k : G}
    (hk : ∀ y, ⟪h, T' y + b' y⟫ = ⟪k, j' y⟫) : ∃ x, j x = h ∧ T x + b x = k := by
  -- the system without the small terms
  set S : X × Y →L[ℝ] G × F := (T ∘L ContinuousLinearMap.fst ℝ X Y +
    j' ∘L ContinuousLinearMap.snd ℝ X Y).prod (T' ∘L ContinuousLinearMap.snd ℝ X Y -
      j ∘L ContinuousLinearMap.fst ℝ X Y)
  set B : X × Y →L[ℝ] G × F := b.prodMap b'
  have hS : ∀ p, ‖p‖ ≤ 2 * c * ‖S p‖ := fun p => by
    have h1 := hT.norm_add_sq p.1 p.2
    have h2 : ‖T p.1 + j' p.2‖ ≤ ‖S p‖ := norm_fst_le (S p)
    have h3 : ‖T' p.2 - j p.1‖ ≤ ‖S p‖ := norm_snd_le (S p)
    have h4 : ‖T p.1‖ + ‖j p.1‖ ≤ 2 * ‖S p‖ := abs_le_of_sq_le_sq' (by
      nlinarith [norm_nonneg (T p.1 + j' p.2), norm_nonneg (T' p.2 - j p.1), norm_nonneg (S p),
        sq_nonneg (‖T p.1‖ - ‖j p.1‖), sq_nonneg ‖T' p.2‖, sq_nonneg ‖j' p.2‖]) (by positivity) |>.2
    have h5 : ‖T' p.2‖ + ‖j' p.2‖ ≤ 2 * ‖S p‖ := abs_le_of_sq_le_sq' (by
      nlinarith [norm_nonneg (T p.1 + j' p.2), norm_nonneg (T' p.2 - j p.1), norm_nonneg (S p),
        sq_nonneg (‖T' p.2‖ - ‖j' p.2‖), sq_nonneg ‖T p.1‖, sq_nonneg ‖j p.1‖]) (by positivity) |>.2
    refine max_le ((hc _).trans ?_) ((hc' _).trans ?_)
    · rw [mul_comm 2 c, mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 hc0
    · rw [mul_comm 2 c, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 hc0
  have hSs : Function.Surjective S := fun w => by
    obtain ⟨x, y, h1, h2⟩ := hT.exists_add_eq hc w.1 w.2
    exact ⟨(x, y), Prod.ext h1 h2⟩
  have hSi : Function.Injective S := (injective_iff_map_eq_zero S).2 fun p hp => by
    have h1 := hS p
    rw [hp, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hB : ∀ p, ‖B p‖ ≤ ε * ‖p‖ := fun p =>
    max_le ((hb _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) hε0))
      ((hb' _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) hε0))
  -- the system with the small terms
  have hsurj : Function.Surjective (S + B) := by
    set S' := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.2 hSi)
      (LinearMap.range_eq_top.2 hSs)
    have h1 : ∀ w, S (S'.symm w) = w := S'.apply_symm_apply
    have h2 : ∀ w, ‖S'.symm w‖ ≤ 2 * c * ‖w‖ := fun w => by
      have h := hS (S'.symm w)
      rwa [h1] at h
    have hr : ∀ w, ‖(S + B) (S'.symm w) - w‖ ≤ 1 / 2 * ‖w‖ := fun w => by
      have h3 : (S + B) (S'.symm w) - w = B (S'.symm w) := by
        rw [add_apply, h1, add_sub_cancel_left]
      rw [h3]
      refine (hB _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left (h2 w) hε0, norm_nonneg w]
    have hl : ∀ u, ‖S'.symm ((S + B) u) - u‖ ≤ 1 / 2 * ‖u‖ := fun u => by
      have h3 : S'.symm ((S + B) u) - u = S'.symm (B u) := by
        have h4 : S'.symm (S u) = u := S'.symm_apply_apply u
        rw [add_apply, map_add, h4, add_sub_cancel_left]
      rw [h3]
      refine (h2 _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left (hB u) hc0, norm_nonneg u]
    obtain ⟨U, hU, -⟩ := exists_equiv_of_parametrix (S + B) (S'.symm : G × F →L[ℝ] X × Y) hr hl
    rw [← hU]
    exact U.surjective
  obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (k, -h)
  have h1 : T x + j' y + b x = k := congrArg Prod.fst hxy
  have h2 : T' y - j x + b' y = -h := congrArg Prod.snd hxy
  -- comparison with the weak solution
  have h3 : ⟪h - j x, T' y + b' y⟫ = ‖j' y‖ ^ 2 := by
    rw [inner_sub_left, hk, inner_add_right, ← hT.inner_eq, ← hbb', ← inner_add_left,
      ← inner_sub_left, ← h1, ← real_inner_self_eq_norm_sq]
    congr 2
    abel
  have h4 : T' y + b' y = -(h - j x) := by
    rw [neg_sub, ← sub_eq_zero, ← sub_eq_zero.2 h2]
    abel
  rw [h4, inner_neg_right, real_inner_self_eq_norm_sq] at h3
  have h5 : ‖h - j x‖ = 0 := by nlinarith [sq_nonneg ‖h - j x‖, sq_nonneg ‖j' y‖]
  have h6 : j' y = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg ‖h - j x‖, sq_nonneg ‖j' y‖])
  exact ⟨x, (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm, by rw [← h1, h6, add_zero]⟩

end IsAdjointPair

end FurtherProofs.PropertyP
