/-
Fingers of links in a horizontal direction.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Cobordism.PathTrack

/-!
# Fingers

A function on space that changes slowly in the direction of a vector pushes the points along this
vector, without ever identifying two of them.  So it pushes fingers out of a link.

## Main definitions

* `FloerLinks.ClearThird.IsSlow`: the functions that push.
* `FloerLinks.ClearThird.finger`, `FloerLinks.ClearThird.fingerLink`: the map and the image
  of a link.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Knot (Link)

namespace FloerLinks.ClearThird

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W : EuclideanSpace ℝ (Fin 3)}

/-- The function is smooth, nonnegative and changes slowly in the direction `W`. -/
structure IsSlow (g : EuclideanSpace ℝ (Fin 3) → ℝ) (W : EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ g
  nonneg : ∀ p, 0 ≤ g p
  abs_sub_le : ∀ p t, |g (p + t • W) - g p| ≤ |t| / 2

/-- The point `p` pushed along `W` by the amount `a` times `g p`. -/
def finger (g : EuclideanSpace ℝ (Fin 3) → ℝ) (W : EuclideanSpace ℝ (Fin 3)) (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (a * g p) • W

/-- Pushing by nothing. -/
theorem finger_zero (p : EuclideanSpace ℝ (Fin 3)) : finger g W 0 p = p := by
  rw [finger, zero_mul, zero_smul, add_zero]

/-- Points at which the function vanishes stay. -/
theorem finger_of_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (h : g p = 0) (a : ℝ) :
    finger g W a p = p := by
  rw [finger, h, mul_zero, zero_smul, add_zero]

/-- The pushed point depends smoothly on the amount and the point. -/
theorem IsSlow.contDiff_finger (h : IsSlow g W) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => finger g W q.1 q.2 :=
  contDiff_snd.add ((contDiff_fst.mul (h.contDiff.comp contDiff_snd)).smul contDiff_const)

/-- No two points are identified. -/
theorem IsSlow.injective_finger (h : IsSlow g W) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    Function.Injective (finger g W a) := fun p q hpq => by
  obtain ⟨t, ht, hq⟩ : ∃ t, t = a * (g p - g q) ∧ q = p + t • W := ⟨_, rfl, by
    rw [mul_sub, sub_smul, ← add_sub_assoc, ← finger, hpq, finger, add_sub_cancel_right]⟩
  have h1 := h.abs_sub_le p t
  rw [← hq, abs_sub_comm] at h1
  have h2 : |t| ≤ |t| / 2 := by
    nth_rw 1 [ht]
    rw [abs_mul, abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans h1
  have h3 : t = 0 := abs_nonpos_iff.1 (by linarith)
  rw [hq, h3, zero_smul, add_zero]

/-- The differential of the push is injective. -/
theorem IsSlow.injective_fderiv_finger (h : IsSlow g W) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin 3)) : Function.Injective (fderiv ℝ (finger g W a) p) := by
  have hg : HasFDerivAt g (fderiv ℝ g p) p := (h.contDiff.differentiable (by simp) p).hasFDerivAt
  have hW : ‖fderiv ℝ g p W‖ ≤ 1 / 2 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • W) W 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add p
    have h2 : HasDerivAt (fun t : ℝ => g (p + t • W)) (fderiv ℝ g p W) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => p + t • W) (by simpa using hg)
        h1
    refine h2.le_of_lip' (by norm_num) (Eventually.of_forall fun t => ?_)
    have := h.abs_sub_le p t
    simpa [Real.norm_eq_abs, div_eq_inv_mul] using this
  have hf : HasFDerivAt (finger g W a)
      (ContinuousLinearMap.id ℝ _ + (a • fderiv ℝ g p).smulRight W) p :=
    (hasFDerivAt_id p).add ((hg.const_mul a).smul_const W)
  rw [hf.fderiv, injective_iff_map_eq_zero]
  intro z hz
  replace hz : z + (a * fderiv ℝ g p z) • W = 0 := hz
  obtain ⟨t, ht, hzt⟩ : ∃ t, t = -(a * fderiv ℝ g p z) ∧ z = t • W :=
    ⟨_, rfl, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz⟩
  rw [hzt, map_smul, smul_eq_mul] at ht
  have h2 : |t| ≤ |t| / 2 := by
    nth_rw 1 [ht]
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha.1]
    rw [Real.norm_eq_abs] at hW
    calc a * (|t| * |fderiv ℝ g p W|) ≤ 1 * (|t| * |fderiv ℝ g p W|) :=
          mul_le_mul_of_nonneg_right ha.2 (by positivity)
      _ ≤ |t| / 2 := by nlinarith [abs_nonneg t]
  have h3 : t = 0 := abs_nonpos_iff.1 (by linarith)
  rw [hzt, h3, zero_smul]

/-- The image of a link under a push. -/
def fingerLink (h : IsSlow g W) (a : Icc (0 : ℝ) 1)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map (finger g W a)
    (h.contDiff_finger.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    (h.injective_finger a.2) fun x => by
      rw [mfderiv_eq_fderiv]
      exact h.injective_fderiv_finger a.2 x

/-- The points of the pushed link. -/
theorem fingerLink_apply (h : IsSlow g W) (a : Icc (0 : ℝ) 1)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    fingerLink h a L i t = finger g W a (L i t) :=
  rfl

end FloerLinks.ClearThird

end
