/-
The part of the lower sheet off the loops of the perturbation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Holonomy

/-!
# The quiet part of the lower sheet

The loops of the perturbation fill the upper sheet off the strips of width `1/2` about the holes.
The gluing map turns the remaining part of the ring into four discs.  The part of the lower sheet
off the discs contains a torus of the circle and one direction of the sheet.  If the bundle is
twisted there, a connection which is flat off the loops has a square root of `-1` as holonomy of the
circle.

## Main definitions

* `FurtherProofs.PropertyP.quietPart`: the part of the lower sheet off the loops.

## Main results

* `FurtherProofs.PropertyP.IsSheetConnection.time_transport_mul_self`: the holonomy of the circle.
-/

open scoped ContDiff Quaternion Topology
open Set Complex FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two anticommuting unit quaternions are imaginary, so the first one is a square root of `-1`. -/
theorem mul_self_eq_neg_one_of_anticommute {T V : ℍ[ℝ]} (hT : ‖T‖ = 1) (hV : V ≠ 0)
    (h : T * V = -(V * T)) : T * T = -1 := by
  have h1 : T.re = 0 := by
    have h2 : V⁻¹ * (T * V) = -T := by rw [h, mul_neg, inv_mul_cancel_left₀ hV]
    have h3 := congrArg QuaternionAlgebra.re h2
    rw [re_mul_comm, mul_assoc, mul_inv_cancel₀ hV, mul_one] at h3
    have h4 : T.re = -T.re := h3
    linarith
  have h5 : star T = -T := Quaternion.star_eq_neg.2 h1
  have h6 := Quaternion.self_mul_star T
  rw [h5, Quaternion.normSq_eq_norm_mul_self, hT] at h6
  rw [← neg_neg (T * T), ← mul_neg, h6]
  simp

/-- The part of the lower sheet off the loops. -/
def quietPart : Set (ℝ × ℂ) :=
  {x | x ∈ sheet ∧ ∀ m n : ℤ,
    max |x.2.re - m| |x.2.im - n| ≤ 4 * ((x.2.re - m) ^ 2 + (x.2.im - n) ^ 2)}

/-- A square between the holes. -/
def quietSquare : Set (ℝ × ℂ) :=
  {x | x.2.re ∈ Ioo (1 / 8 : ℝ) (7 / 8) ∧ x.2.im ∈ Ioo (1 / 8 : ℝ) (7 / 8)}

/-- A strip between the holes. -/
def quietStrip : Set (ℝ × ℂ) := {x | x.2.re ∈ Ioo (1 / 4 : ℝ) (3 / 4)}

theorem isOpen_quietSquare : IsOpen quietSquare :=
  (isOpen_Ioo.preimage (continuous_re.comp continuous_snd)).inter
    (isOpen_Ioo.preimage (continuous_im.comp continuous_snd))

theorem isOpen_quietStrip : IsOpen quietStrip :=
  isOpen_Ioo.preimage (continuous_re.comp continuous_snd)

theorem convex_quietSquare : Convex ℝ quietSquare :=
  ((convex_Ioo (1 / 8 : ℝ) (7 / 8)).linear_preimage (reLm ∘ₗ LinearMap.snd ℝ ℝ ℂ)).inter
    ((convex_Ioo (1 / 8 : ℝ) (7 / 8)).linear_preimage (imLm ∘ₗ LinearMap.snd ℝ ℝ ℂ))

theorem convex_quietStrip : Convex ℝ quietStrip :=
  (convex_Ioo (1 / 4 : ℝ) (3 / 4)).linear_preimage (reLm ∘ₗ LinearMap.snd ℝ ℝ ℂ)

/-- The strip and the square are quiet. -/
theorem quiet_subset : quietStrip ∪ quietSquare ⊆ quietPart := by
  rintro x (hx | hx)
  · refine ⟨fun m n => Or.inl ((by norm_num : (1 / 8 : ℝ) < 1 / 4).trans
      (lt_abs_sub_intCast_of_lt hx.1 (by linarith [hx.2]) m)), fun m n => ?_⟩
    have h1 := lt_abs_sub_intCast_of_lt hx.1 (by linarith [hx.2]) m
    rw [← sq_abs (x.2.re - m), ← sq_abs (x.2.im - n)]
    exact max_le (by nlinarith) (by nlinarith [sq_nonneg (8 * |x.2.im - n| - 1)])
  · refine ⟨fun m n => Or.inl (lt_abs_sub_intCast hx.1 m), fun m n => ?_⟩
    have h1 := lt_abs_sub_intCast hx.1 m
    have h2 := lt_abs_sub_intCast hx.2 n
    rw [← sq_abs (x.2.re - m), ← sq_abs (x.2.im - n)]
    exact max_le (by nlinarith [sq_nonneg (8 * |x.2.re - m| - 1)])
      (by nlinarith [sq_nonneg (8 * |x.2.im - n| - 1)])

/-- **The holonomy of the circle** of a twisted connection which is flat off the loops is a square
root of `-1`. -/
theorem IsSheetConnection.time_transport_mul_self {q : Fin 3 → ℍ[ℝ]}
    {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} (hα : IsSheetConnection q α)
    (hflat : ∀ x ∈ quietPart, ∀ v w, formCurvature α x v w = 0) (hq : q 0 * q 2 = -(q 2 * q 0))
    {x : ℝ × ℂ} (hx : x ∈ quietSquare) :
    (q 0)⁻¹ * loopTransport α (1, 0) x * ((q 0)⁻¹ * loopTransport α (1, 0) x) = -1 := by
  set W := quietStrip ∪ quietSquare with hW
  have hWo : IsOpen W := isOpen_quietStrip.union isOpen_quietSquare
  have hWs : W ⊆ sheet := quiet_subset.trans fun x hx => hx.1
  let c : ℝ × ℂ := (0, ⟨1 / 2, 1 / 2⟩)
  have hc1 : c ∈ quietStrip := by norm_num [quietStrip, c]
  have hc2 : c ∈ quietSquare := by norm_num [quietSquare, c]
  have hα' := hα.isConnectionOn.mono hWs
  have hq0 : ∀ i, q i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [hα.norm_eq_one i])
  obtain ⟨g, hg, -⟩ := exists_isFrameAlong (j := ContinuousLinearMap.id ℝ (ℝ × ℂ))
    (σ := fun x => x - c) (h := fun _ => 1) hα' hWo
    (fun x hx s s' => hflat x (quiet_subset hx) s s') (fun x s => add_sub_right_comm x s c)
    (contDiff_id.sub contDiff_const) (fun x hx τ hτ => by
      have h1 : x - (1 - τ) • ContinuousLinearMap.id ℝ (ℝ × ℂ) (x - c) = c + τ • (x - c) := by
        rw [ContinuousLinearMap.id_apply]
        module
      rw [h1]
      exact hx.imp (fun h => convex_quietStrip.add_smul_sub_mem hc1 h hτ)
        fun h => convex_quietSquare.add_smul_sub_mem hc2 h hτ) contDiffOn_const
    fun _ _ => norm_one
  have key : ∀ (V : Set (ℝ × ℂ)) (τ : ℝ × ℂ) (k : Fin 3), IsOpen V → IsPreconnected V → V ⊆ W →
      c ∈ V → (∀ x ∈ V, x + τ ∈ W) →
      (∀ x v, x ∈ sheet → α (x + τ) v = q k * α x v * (q k)⁻¹) →
      ∃ T : ℍ[ℝ], ‖T‖ = 1 ∧ ∀ x ∈ V, g (x + τ) = q k * g x * T := by
    intro V τ k hV hVc hVW hcV hτ hατ
    have h1 := hg.translate hWo hτ (hα.norm_eq_one k) fun x hx v => hατ x v (hWs (hVW hx))
    refine ⟨star (g c) * ((q k)⁻¹ * g (c + τ)), ?_, fun x hx => ?_⟩
    · rw [norm_mul, Quaternion.norm_star, hg.norm_eq_one c (hVW hcV), h1.norm_eq_one c hcV, one_mul]
    · have h2 := (hg.mono hVW).eq_mul_of_isPreconnected (hα'.mono hVW) hV h1 hV hVc (x := 0)
        (fun s hs => by simpa using hs) hcV hx
      simp only [ContinuousLinearMap.id_apply, zero_add] at h2
      rw [mul_assoc, ← h2, mul_inv_cancel_left₀ (hq0 k)]
  obtain ⟨T, hT, hgT⟩ := key W (1, 0) 0 hWo (IsPreconnected.union c hc1 hc2
    convex_quietStrip.isPreconnected convex_quietSquare.isPreconnected) subset_rfl (Or.inl hc1)
    (fun x hx => by simpa [hW, quietStrip, quietSquare] using hx) hα.add_time
  obtain ⟨V, hV, hgV⟩ := key quietStrip (0, I) 2 isOpen_quietStrip convex_quietStrip.isPreconnected
    subset_union_left hc1 (fun x hx => Or.inl (by simpa [quietStrip] using hx)) hα.add_I
  have hV0 : V ≠ 0 := norm_ne_zero_iff.1 (by simp [hV])
  have hTV : T * V = -(V * T) := by
    have h1 := hgT (c + (0, I)) (Or.inl (by norm_num [quietStrip, c]))
    have h2 := hgV (c + (1, 0)) (by norm_num [quietStrip, c])
    rw [hgV c hc1] at h1
    rw [hgT c (Or.inl hc1), add_right_comm, h1] at h2
    have h3 : q 2 * q 0 * g c * (T * V) = q 2 * q 0 * g c * -(V * T) := by
      calc q 2 * q 0 * g c * (T * V) = q 2 * (q 0 * g c * T) * V := by simp only [mul_assoc]
        _ = q 0 * q 2 * g c * (V * T) := by rw [← h2]; simp only [mul_assoc]
        _ = _ := by rw [hq, neg_mul, neg_mul, mul_neg]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hq0 2) (hq0 0))
      (norm_ne_zero_iff.1 (by simp [hg.norm_eq_one c (Or.inl hc1)]))) h3
  have hTT := mul_self_eq_neg_one_of_anticommute hT hV0 hTV
  have hx' : x ∈ W := Or.inr hx
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq_one x hx'])
  have h1 := loopTransport_mul (j := ContinuousLinearMap.id ℝ (ℝ × ℂ)) hα' hWo hg (x := x)
    (v := (1, 0)) fun s => by simpa [hW, quietStrip, quietSquare] using hx'
  rw [ContinuousLinearMap.id_apply, hgT x hx', ← eq_mul_inv_iff_mul_eq₀ hg0] at h1
  rw [h1]
  simp only [mul_assoc, inv_mul_cancel_left₀ (hq0 0), inv_mul_cancel_left₀ hg0]
  rw [← mul_assoc T, hTT, neg_one_mul, mul_neg, mul_inv_cancel₀ hg0]

end FurtherProofs.PropertyP
