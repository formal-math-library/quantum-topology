/-
Parallel frames on the ring where the sheets are glued.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.GlobalFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Ring

/-!
# Parallel frames on the ring

The ring about the hole is the union of four convex parts, one for each side of the hole.  If a flat
connection on a sheet has a parallel frame on the ring, its two holonomies commute.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_gluingRing`.
* `FurtherProofs.PropertyP.mul_comm_of_ringFrame`: the holonomies.
-/

open scoped ContDiff Quaternion Topology
open Set Complex

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- The part of the ring in the direction of the unit vector `c`. -/
def ringPart (c : ℂ) : Set ℂ :=
  {z | 1 / 8 < z.re * c.re + z.im * c.im ∧ normSq z < (z.re * c.re + z.im * c.im) / 2}

theorem mem_ringPart_iff (z c : ℂ) : z ∈ ringPart c ↔
    1 / 8 < z.re * c.re + z.im * c.im ∧ normSq z < (z.re * c.re + z.im * c.im) / 2 := Iff.rfl

theorem convex_ringPart {c : ℂ} (hc : normSq c = 1) : Convex ℝ (ringPart c) := by
  let L : ℂ →ₗ[ℝ] ℝ := c.re • reLm + c.im • imLm
  have hL : ∀ z, L z = z.re * c.re + z.im * c.im := fun z => by
    show c.re * z.re + c.im * z.im = _
    ring
  have h : ringPart c = L ⁻¹' Ioi (1 / 8) ∩ Metric.ball ((1 / 4 : ℝ) • c) (1 / 4) := by
    ext z
    have h1 : normSq (z - (1 / 4 : ℝ) • c) = normSq z - L z / 2 + 1 / 16 := by
      rw [normSq_apply] at hc
      simp only [hL, normSq_apply, sub_re, sub_im, smul_re, smul_im, smul_eq_mul]
      linear_combination hc / 16
    have h2 : dist z ((1 / 4 : ℝ) • c) < 1 / 4 ↔ normSq (z - (1 / 4 : ℝ) • c) < 1 / 16 := by
      rw [dist_eq_norm, normSq_eq_norm_sq, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
      norm_num
    rw [mem_inter_iff, Metric.mem_ball, h2, h1, mem_ringPart_iff, ← hL]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h]
  exact ((convex_Ioi _).linear_preimage L).inter (convex_ball _ _)

theorem isOpen_ringPart (c : ℂ) : IsOpen (ringPart c) := by
  have h : Continuous fun z : ℂ => z.re * c.re + z.im * c.im :=
    (continuous_re.mul continuous_const).add (continuous_im.mul continuous_const)
  exact (isOpen_lt continuous_const h).inter (isOpen_lt continuous_normSq (h.div_const 2))

theorem gluingRing_eq :
    gluingRing = ringPart 1 ∪ ringPart I ∪ ringPart (-1) ∪ ringPart (-I) := by
  ext z
  have h : ∀ {a b c : ℝ}, 1 / 8 < max a b ∧ c < max a b / 2 ↔
      (1 / 8 < a ∧ c < a / 2) ∨ 1 / 8 < b ∧ c < b / 2 := fun {a b c} => by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact ⟨Or.inr, Or.rec (fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩) id⟩
    · rw [max_eq_left h]
      exact ⟨Or.inl, Or.rec id fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩
  simp only [gluingRing, ringPart, abs_eq_max_neg, mem_union, mem_ofPred_eq, h]
  simp
  tauto

theorem isPreconnected_gluingRing : IsPreconnected gluingRing := by
  have h : ∀ {c : ℂ}, normSq c = 1 → IsPreconnected (ringPart c) := fun hc =>
    (convex_ringPart hc).isPreconnected
  rw [gluingRing_eq]
  refine IsPreconnected.union ⟨-1 / 5, -1 / 5⟩ (Or.inr ?_) ?_ (IsPreconnected.union
    ⟨-1 / 5, 1 / 5⟩ (Or.inr ?_) ?_ (IsPreconnected.union ⟨1 / 5, 1 / 5⟩ ?_ ?_ (h ?_) (h ?_))
      (h ?_)) (h ?_) <;> norm_num [mem_ringPart_iff, normSq_apply]

/-- The quotient of two parallel frames on a connected set is constant. -/
theorem IsFrameAlong.star_mul_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : F → F →L[ℝ] ℍ[ℝ]} {g g' : F → ℍ[ℝ]} {W : Set F} (hα : IsConnectionOn α W)
    (hW : IsOpen W) (hc : IsPreconnected W) (hg : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g)
    (hg' : IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g') {x y : F} (hx : x ∈ W) (hy : y ∈ W) :
    star (g x) * g' x = star (g y) * g' y := by
  have h1 := hg.eq_mul_of_isPreconnected hα hW hg' hW hc (x := 0) (fun s hs => by simpa using hs)
    hx hy
  simp only [ContinuousLinearMap.id_apply, zero_add] at h1
  rw [h1, ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    hg.norm_eq_one y hy]
  simp

/-- The equations between the frames on the four parts. -/
private theorem mul_comm_of_eq {U V X Y K P : ℍ[ℝ]} (hP : ‖P‖ = 1) (hK : K ≠ 0)
    (h2 : star U * K = star X * P) (h3 : star V * K = star Y * P) (h4 : X * V = Y * U) :
    U * V = V * U := by
  have hP1 : P * star P = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hP]
    simp
  have hP0 : P ≠ 0 := norm_ne_zero_iff.1 (by simp [hP])
  have key : ∀ {U X : ℍ[ℝ]}, star U * K = star X * P → X = P * star K * U := fun {U X} h => by
    have h1 := congrArg star h
    rw [star_mul, star_star, star_mul, star_star] at h1
    rw [mul_assoc, h1, ← mul_assoc, hP1, one_mul]
  rw [key h2, key h3, mul_assoc, mul_assoc _ V] at h4
  exact mul_left_cancel₀ (mul_ne_zero hP0 (star_ne_zero.2 hK)) h4

/-- **The holonomies commute** if there is a parallel frame on the ring. -/
theorem mul_comm_of_ringFrame {q : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}
    {g G : ℝ × ℂ → ℍ[ℝ]} {U V : ℍ[ℝ]} (hα : IsSheetConnection q α)
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α cross g)
    (h1 : ∀ x ∈ horizontal, g (x + (0, 1)) = q 1 * g x * U)
    (h2 : ∀ x ∈ vertical, g (x + (0, I)) = q 2 * g x * V)
    (hG : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α {x | x.2 ∈ gluingRing} G)
    (hq : q 1 * q 2 = q 2 * q 1) : U * V = V * U := by
  have hq0 : ∀ i, q i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [hα.norm_eq_one i])
  have hr : ∀ {c : ℂ}, c = 1 ∨ c = I ∨ c = -1 ∨ c = -I →
      normSq c = 1 ∧ ringPart c ⊆ gluingRing := by
    rw [gluingRing_eq]
    rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨by simp, fun z hz => Or.inl (Or.inl (Or.inl hz))⟩
    · exact ⟨by simp, fun z hz => Or.inl (Or.inl (Or.inr hz))⟩
    · exact ⟨by simp, fun z hz => Or.inl (Or.inr hz)⟩
    · exact ⟨by simp, fun z hz => Or.inr hz⟩
  -- the frames on the four parts
  have key : ∀ (c : ℂ) (g' : ℝ × ℂ → ℍ[ℝ]), c = 1 ∨ c = I ∨ c = -1 ∨ c = -I →
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α {x | x.2 ∈ ringPart c} g' →
      ∀ z ∈ ringPart c, ∀ w ∈ ringPart c,
        star (g' (0, z)) * G (0, z) = star (g' (0, w)) * G (0, w) := fun c g' hc hg' z hz w hw =>
    hg'.star_mul_eq (hα.isConnectionOn.mono fun x hx =>
        mem_sheet_of_mem_gluingRing ((hr hc).2 hx) x.1)
      ((isOpen_ringPart c).preimage continuous_snd)
      ((convex_ringPart (hr hc).1).linear_preimage (LinearMap.snd ℝ ℝ ℂ)).isPreconnected
      (hG.mono fun x hx => (hr hc).2 hx) hz hw
  have hbound : ∀ {r s : ℝ}, 1 / 8 < r → r * r + s * s < r / 2 → r < 1 / 2 := fun {r s} h h' => by
    nlinarith [mul_self_nonneg s]
  have k0 := key 1 g (by simp) (hg.mono fun x hx => Or.inr (by
    have h : 1 / 8 < x.2.re ∧ normSq x.2 < x.2.re / 2 := by simpa [mem_ringPart_iff] using hx
    exact ⟨h.1, by linarith [hbound h.1 h.2]⟩))
  have k1 := key I g (by simp) (hg.mono fun x hx => Or.inl (by
    have h : 1 / 8 < x.2.im ∧ normSq x.2 < x.2.im / 2 := by simpa [mem_ringPart_iff] using hx
    exact ⟨h.1, by linarith [hbound h.1 (by rw [add_comm]; exact h.2)]⟩))
  have k2 := key (-1) (fun x => (q 1)⁻¹ * g (x + (0, 1))) (by simp) (hg.translate isOpen_cross
    (fun x hx => Or.inr (by
      have h : 1 / 8 < -x.2.re ∧ normSq x.2 < -x.2.re / 2 := by simpa [mem_ringPart_iff] using hx
      have h' := hbound h.1 (s := x.2.im) (by rw [neg_mul_neg]; exact h.2)
      constructor <;> simp <;> linarith)) (hα.norm_eq_one 1) fun x hx v =>
        hα.add_one x v (mem_sheet_of_mem_gluingRing ((hr (by simp)).2 hx) x.1))
  have k3 := key (-I) (fun x => (q 2)⁻¹ * g (x + (0, I))) (by simp) (hg.translate isOpen_cross
    (fun x hx => Or.inl (by
      have h : 1 / 8 < -x.2.im ∧ normSq x.2 < -x.2.im / 2 := by simpa [mem_ringPart_iff] using hx
      have h' := hbound h.1 (s := x.2.re) (by rw [neg_mul_neg, add_comm]; exact h.2)
      constructor <;> simp <;> linarith)) (hα.norm_eq_one 2) fun x hx v =>
        hα.add_I x v (mem_sheet_of_mem_gluingRing ((hr (by simp)).2 hx) x.1))
  have e0 := k0 ⟨1 / 5, 1 / 5⟩ (by norm_num [mem_ringPart_iff, normSq_apply]) ⟨1 / 5, -1 / 5⟩
    (by norm_num [mem_ringPart_iff, normSq_apply])
  have e1 := k1 ⟨1 / 5, 1 / 5⟩ (by norm_num [mem_ringPart_iff, normSq_apply]) ⟨-1 / 5, 1 / 5⟩
    (by norm_num [mem_ringPart_iff, normSq_apply])
  have e2 := k2 ⟨-1 / 5, 1 / 5⟩ (by norm_num [mem_ringPart_iff, normSq_apply]) ⟨-1 / 5, -1 / 5⟩
    (by norm_num [mem_ringPart_iff, normSq_apply])
  have e3 := k3 ⟨1 / 5, -1 / 5⟩ (by norm_num [mem_ringPart_iff, normSq_apply]) ⟨-1 / 5, -1 / 5⟩
    (by norm_num [mem_ringPart_iff, normSq_apply])
  have f1 := h1 (0, ⟨-1 / 5, 1 / 5⟩) (by norm_num [horizontal])
  have f2 := h2 (0, ⟨1 / 5, -1 / 5⟩) (by norm_num [vertical])
  have f3 := h2 ((0, ⟨-1 / 5, -1 / 5⟩) + (0, 1)) (by norm_num [vertical])
  have f4 := h1 ((0, ⟨-1 / 5, -1 / 5⟩) + (0, I)) (by norm_num [horizontal])
  have hG1 := hG.norm_eq_one (0, ⟨-1 / 5, -1 / 5⟩)
    ((hr (c := -1) (by simp)).2 (by norm_num [mem_ringPart_iff, normSq_apply]))
  have hG2 := hG.norm_eq_one (0, ⟨-1 / 5, 1 / 5⟩)
    ((hr (c := -1) (by simp)).2 (by norm_num [mem_ringPart_iff, normSq_apply]))
  have hg2 := hg.norm_eq_one (0, ⟨-1 / 5, 1 / 5⟩) (Or.inl (by norm_num [horizontal]))
  have h3 : ∀ {p r U : ℍ[ℝ]}, p ≠ 0 → star (p⁻¹ * (p * r * U)) = star U * star r :=
    fun {p r U} hp => by rw [mul_assoc p, inv_mul_cancel_left₀ hp, star_mul]
  simp only [f1, f2, h3 (hq0 _), mul_assoc (star _)] at e2 e3
  rw [← e0, e1] at e3
  refine mul_comm_of_eq hG1 (norm_ne_zero_iff.1 ?_) e2 e3 ?_
  · rw [norm_mul, Quaternion.norm_star, hg2, hG2, one_mul]
    exact one_ne_zero
  · have h4 : (0, ⟨-1 / 5, -1 / 5⟩) + ((0 : ℝ), (1 : ℂ)) + (0, I) =
        (0, ⟨-1 / 5, -1 / 5⟩) + (0, I) + (0, 1) := add_right_comm _ _ _
    rw [← h4, f3] at f4
    have h5 : q 1 * q 2 ≠ 0 := mul_ne_zero (hq0 1) (hq0 2)
    refine mul_left_cancel₀ h5 ?_
    calc q 1 * q 2 * ((q 1)⁻¹ * g ((0, ⟨-1 / 5, -1 / 5⟩) + (0, 1)) * V)
        = q 2 * g ((0, ⟨-1 / 5, -1 / 5⟩) + (0, 1)) * V := by
          rw [hq, mul_assoc (q 2), ← mul_assoc (q 1), mul_inv_cancel_left₀ (hq0 1), mul_assoc]
      _ = _ := by rw [f4, ← mul_assoc (q 1 * q 2), mul_assoc (q 1) (q 2),
          mul_inv_cancel_left₀ (hq0 2), mul_assoc]

end FurtherProofs.PropertyP
