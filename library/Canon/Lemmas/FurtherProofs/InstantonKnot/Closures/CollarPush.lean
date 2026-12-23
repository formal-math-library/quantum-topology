/-
Pushing a surface along a collar.
-/
import Canon.Lemmas.Port.Topology.Shrinking

/-!
# Pushing along a collar

A homeomorphism of a space moves the levels of a collar and rests outside a compact part of it.

## Main result

* `FurtherProofs.InstantonKnot.exists_homeomorph_push`: every level is carried to every other one.
-/

open Set Topology Filter

namespace FurtherProofs.InstantonKnot

/-- A homeomorphism of the line with compact support which carries `a` to `b`. -/
private theorem exists_homeomorph_real_push (a b : ℝ) : ∃ (κ : ℝ ≃ₜ ℝ) (L : ℝ), StrictMono κ ∧
    κ a = b ∧ ∀ t ∉ Icc (a - L) (a + L), κ t = t := by
  set L := |b - a| + 1
  have hL : 0 < L := by positivity
  let u (t : ℝ) : ℝ := max (1 - |t - a| / L) 0
  have hu (t : ℝ) (ht : t ∉ Icc (a - L) (a + L)) : t + (b - a) * u t = t := by
    have h : L < |t - a| := by
      by_contra h
      rw [not_lt, abs_le] at h
      exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
    have h1 : u t = 0 := max_eq_right (by rw [sub_nonpos, one_le_div hL]; exact h.le)
    rw [h1, mul_zero, add_zero]
  have hκ : StrictMono fun t => t + (b - a) * u t := fun s t hst => by
    have h1 : |u s - u t| ≤ (t - s) / L := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hL]
      refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans_eq ?_) hL.le
      rw [sub_sub_sub_cancel_right, abs_of_pos (sub_pos.2 hst)]
    have h2 : (b - a) * (u s - u t) < t - s := by
      refine (le_abs_self _).trans_lt ?_
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ hL, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_add_one _) (sub_pos.2 hst)
    show s + (b - a) * u s < t + (b - a) * u t
    linarith
  have hc : Continuous fun t => t + (b - a) * u t := by fun_prop
  have hs : Function.Surjective fun t => t + (b - a) * u t := hc.surjective
    (tendsto_id.congr' ((eventually_gt_atTop (a + L)).mono fun t ht =>
      (hu t fun h => ht.not_ge h.2).symm))
    (tendsto_id.congr' ((eventually_lt_atBot (a - L)).mono fun t ht =>
      (hu t fun h => ht.not_ge h.1).symm))
  exact ⟨(hκ.orderIsoOfSurjective _ hs).toHomeomorph, L, hκ, by simp [u], hu⟩

/-- **Pushing along a collar.**  A homeomorphism moves the levels of a collar, is increasing on
them, carries the level `a` to `b`, and rests outside the collar. -/
theorem exists_homeomorph_push {S Z : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Z] [T2Space Z] {v : S × ℝ → Z} (hv : IsOpenEmbedding v) (a b : ℝ) :
    ∃ (δ : Z ≃ₜ Z) (κ : ℝ → ℝ), StrictMono κ ∧ κ a = b ∧ (∀ p t, δ (v (p, t)) = v (p, κ t)) ∧
      ∀ z ∉ range v, δ z = z := by
  obtain ⟨κ, L, hκ, hab, hK⟩ := exists_homeomorph_real_push a b
  obtain ⟨δ, hδ, hδ'⟩ := Port.exists_homeomorph_extend hv ((Homeomorph.refl S).prodCongr κ)
    (isCompact_univ.prod isCompact_Icc) fun x hx => Prod.ext rfl (hK x.2 fun h => hx ⟨⟨⟩, h⟩)
  exact ⟨δ, κ, hκ, hab, fun p t => hδ (p, t), fun z hz =>
    hδ' z fun h => hz (image_subset_range _ _ h)⟩

end FurtherProofs.InstantonKnot
