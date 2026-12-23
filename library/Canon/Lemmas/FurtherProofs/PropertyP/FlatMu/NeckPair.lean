/-
Transports on two sheets in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NearlyCommuting
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckTransport

/-!
# Transports in the strips of the sheets

A connection on the product of a circle and a surface of genus two is in the coordinates of the two
sheets a pair of forms which are periodic up to conjugation.  If the curvature is small, then the
transports in convex strips off the holes are nearly periodic.

## Main definitions

* `FurtherProofs.PropertyP.IsNeckPair`: the pairs of forms.
* `FurtherProofs.PropertyP.IsCoreStrip`: the strips.

## Main results

* `FurtherProofs.PropertyP.dist_baseTransport_add_le`: translations of the transports.
* `FurtherProofs.PropertyP.IsNeckPair.norm_T_J`: the holonomy round the circle nearly anticommutes
  with one of the others.
-/

open scoped Quaternion
open FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two sheets in coordinates with a connection with curvature at most `η`: twisted by `m` round the
circle and by `p` in one direction of the lower sheet. -/
structure IsNeckPair (m p : ℍ[ℝ]) (η : ℝ) (α α' : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) : Prop where
  nonneg : 0 ≤ η
  norm_m : ‖m‖ = 1
  norm_p : ‖p‖ = 1
  anticommute : m * p = -(p * m)
  up : IsConnectionOn α sheet
  low : IsConnectionOn α' sheet
  curvature_up (x v w : ℝ × ℂ) : x ∈ coreSheet → ‖formCurvature α x v w‖ ≤ η * ‖v‖ * ‖w‖
  curvature_low (x v w : ℝ × ℂ) : x ∈ coreSheet → ‖formCurvature α' x v w‖ ≤ η * ‖v‖ * ‖w‖
  up_time (x v : ℝ × ℂ) : x ∈ sheet → α (x + (1, 0)) v = m * α x v * m⁻¹
  up_one (x v : ℝ × ℂ) : x ∈ sheet → α (x + (0, 1)) v = α x v
  up_I (x v : ℝ × ℂ) : x ∈ sheet → α (x + (0, Complex.I)) v = α x v
  low_time (x v : ℝ × ℂ) : x ∈ sheet → α' (x + (1, 0)) v = m * α' x v * m⁻¹
  low_one (x v : ℝ × ℂ) : x ∈ sheet → α' (x + (0, 1)) v = α' x v
  low_I (x v : ℝ × ℂ) : x ∈ sheet → α' (x + (0, Complex.I)) v = p * α' x v * p⁻¹
  time (t : ℝ) : α (t, ringPoint) (1, 0) = α' (t, ringPoint) (1, 0)
  ring {u : ℂ} {x y : ℝ × ℂ} : IsUnitDirection u → x ∈ ringLens u → y ∈ ringLens u →
    ‖segmentTransport α x y - segmentTransport α' (ringMap x) (ringMap y)‖ ≤
      η * (4 * ‖y - x‖) ^ 2

/-- A convex strip off the holes which contains the base point at all times. -/
structure IsCoreStrip (W : Set (ℝ × ℂ)) : Prop where
  isOpen : IsOpen W
  convex : Convex ℝ W
  subset : W ⊆ coreSheet
  mem (t : ℝ) : (t, ringPoint) ∈ W
  add_time {x : ℝ × ℂ} : x ∈ W → x + (1, 0) ∈ W

theorem isCoreStrip_coreHorizontal : IsCoreStrip coreHorizontal :=
  ⟨isOpen_coreHorizontal, convex_coreHorizontal, coreHorizontal_subset,
    ringPoint_mem_coreHorizontal, fun hx => by simpa [coreHorizontal] using hx⟩

theorem isCoreStrip_coreVertical : IsCoreStrip coreVertical :=
  ⟨isOpen_coreVertical, convex_coreVertical, coreVertical_subset,
    ringPoint_mem_coreVertical, fun hx => by simpa [coreVertical] using hx⟩

section Sheet

variable {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {η : ℝ} {W : Set (ℝ × ℂ)} {q : ℍ[ℝ]} {τ x : ℝ × ℂ}
  (hα : IsConnectionOn α sheet) (hη0 : 0 ≤ η)
  (hη : ∀ x v w, x ∈ coreSheet → ‖formCurvature α x v w‖ ≤ η * ‖v‖ * ‖w‖) (hW : IsCoreStrip W)
include hα hW

theorem norm_baseTransport (hx : x ∈ W) : ‖baseTransport α x‖ = 1 :=
  norm_segmentTransport hα
    ((hW.convex.segment_subset (hW.mem 0) hx).trans (hW.subset.trans coreSheet_subset))

include hη0 hη

/-- Translations of the transports in a strip. -/
theorem dist_baseTransport_add_le (hq : ‖q‖ = 1)
    (hτ : ∀ x v, x ∈ sheet → α (x + τ) v = q * α x v * q⁻¹) (hc' : (0, ringPoint) + τ ∈ W)
    (hx : x ∈ W) (hx' : x + τ ∈ W) (hx4 : ‖x‖ ≤ 4) (hτ1 : ‖τ‖ ≤ 1) :
    dist (baseTransport α (x + τ))
      (q * baseTransport α x * (q⁻¹ * baseTransport α ((0, ringPoint) + τ))) ≤ 36 * η := by
  rw [dist_eq_norm]
  have h1 : ‖x - (0, ringPoint)‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    have : ‖((0 : ℝ), ringPoint)‖ ≤ 1 := by
      rw [Prod.norm_def, norm_ringPoint, norm_zero]
      norm_num
    linarith
  refine (norm_segmentTransport_add_sub_le (hα.mono (hW.subset.trans coreSheet_subset)) hW.isOpen
    hW.convex hη0 (fun x hx v w => hη x v w (hW.subset hx)) hq (hW.mem 0) hx hc' hx'
    (fun z hz v => hτ z v (coreSheet_subset (hW.subset hz))) (R := 6) (by linarith)).trans_eq
      (by ring)

/-- Translations of the transports in a direction without twist. -/
theorem dist_baseTransport_mul_le (hτs : ∀ {x : ℝ × ℂ}, x + τ ∈ sheet ↔ x ∈ sheet)
    (hτ : ∀ x v, x ∈ sheet → α (x + τ) v = α x v) (hc' : (0, ringPoint) - τ ∈ W) (hx : x ∈ W)
    (hx' : x + τ ∈ W) (hx3 : ‖x‖ ≤ 3) (hτ1 : ‖τ‖ ≤ 1) :
    dist (baseTransport α (x + τ) * baseTransport α ((0, ringPoint) - τ)) (baseTransport α x) ≤
      36 * η := by
  have h1 := dist_baseTransport_add_le hα hη0 hη hW (q := 1)
    (τ := -τ) (x := x + τ) norm_one (fun x v hx => by
      have h2 := hτ (x + -τ) v (hτs.1 (by rwa [neg_add_cancel_right]))
      rw [neg_add_cancel_right] at h2
      rw [h2, one_mul, inv_one, mul_one]) (by rwa [← sub_eq_add_neg]) hx'
    (by rwa [add_neg_cancel_right]) ((norm_add_le _ _).trans (by linarith)) (by rwa [norm_neg])
  rw [add_neg_cancel_right, one_mul, inv_one, one_mul, ← sub_eq_add_neg, dist_comm] at h1
  exact h1

/-- The holonomies in the direction of the time and in one without twist nearly commute. -/
theorem norm_time_mul_sub_le {m : ℍ[ℝ]} (hm : ‖m‖ = 1)
    (hmτ : ∀ x v, x ∈ sheet → α (x + (1, 0)) v = m * α x v * m⁻¹)
    (hτs : ∀ {x : ℝ × ℂ}, x + τ ∈ sheet ↔ x ∈ sheet)
    (hτ : ∀ x v, x ∈ sheet → α (x + τ) v = α x v) (hc' : (0, ringPoint) - τ ∈ W) (hτ1 : ‖τ‖ ≤ 1) :
    ‖m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)) * baseTransport α ((0, ringPoint) - τ) -
      baseTransport α ((0, ringPoint) - τ) *
        (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)))‖ ≤ 72 * η := by
  have hm0 : m ≠ 0 := norm_ne_zero_iff.1 (by simp [hm])
  have hc : ‖((0 : ℝ), ringPoint)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_ringPoint, norm_zero]
    norm_num
  have he : ‖((1 : ℝ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have h1 := dist_baseTransport_add_le hα hη0 hη hW (τ := (1, 0)) hm hmτ (hW.add_time (hW.mem 0))
    hc' (hW.add_time hc') ((norm_sub_le _ _).trans (by linarith)) he.le
  have h2 : (0, ringPoint) - τ + (1, 0) + τ = (0, ringPoint) + (1, 0) := by abel
  have h3 := dist_baseTransport_mul_le hα hη0 hη hW hτs hτ hc' (hW.add_time hc')
    (by rw [h2]; exact hW.add_time (hW.mem 0))
    ((norm_add_le _ _).trans (by linarith [norm_sub_le ((0 : ℝ), ringPoint) τ])) hτ1
  rw [h2] at h3
  have h4 := (dist_triangle _ _ _).trans (add_le_add h3 h1)
  rw [← dist_mul_left_of_norm (a := m⁻¹) (by rw [norm_inv, hm, inv_one]), dist_eq_norm] at h4
  simp only [mul_assoc, inv_mul_cancel_left₀ hm0] at h4 ⊢
  exact h4.trans_eq (by ring)

/-- The transport to a translate, by the translate of a segment. -/
theorem dist_baseTransport_translate_le {K : Set (ℝ × ℂ)} (hK : Convex ℝ K) (hKs : K ⊆ sheet)
    (hq : ‖q‖ = 1) (hτ : ∀ x v, x ∈ sheet → α (x + τ) v = q * α x v * q⁻¹) {y : ℝ × ℂ} (hy : y ∈ K)
    (hx : x ∈ K) (hy' : y + τ ∈ W) (hx' : x + τ ∈ W) (hy1 : ‖y‖ ≤ 1) (hx1 : ‖x‖ ≤ 1)
    (hτ1 : ‖τ‖ ≤ 1) : dist (baseTransport α (x + τ))
      (q * segmentTransport α y x * q⁻¹ * baseTransport α (y + τ)) ≤ 6 * η := by
  have hc : ‖((0 : ℝ), ringPoint)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_ringPoint, norm_zero]
    norm_num
  have hb : ∀ {z : ℝ × ℂ}, ‖z‖ ≤ 1 → ‖z + τ - (0, ringPoint)‖ ≤ 3 := fun {z} hz =>
    (norm_sub_le _ _).trans (by linarith [norm_add_le z τ])
  have h1 := norm_segmentTransport_mul_sub_le (hα.mono (hW.subset.trans coreSheet_subset))
    hW.isOpen hW.convex hη0 (fun x hx v w => hη x v w (hW.subset hx)) (hW.mem 0) hy' hx' (hb hy1)
    (hb hx1)
  rw [segmentTransport_add (norm_ne_zero_iff.1 (by simp [hq])) hα
    ((hK.segment_subset hy hx).trans hKs) fun z hz v => hτ z v
      (hKs (hK.segment_subset hy hx hz))] at h1
  rw [dist_comm, dist_eq_norm]
  refine h1.trans ?_
  have h2 : ‖x + τ - (y + τ)‖ ≤ 2 := by
    rw [add_sub_add_right_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  nlinarith

end Sheet

namespace IsNeckPair

variable {m p : ℍ[ℝ]} {η : ℝ} {α α' : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {W : Set (ℝ × ℂ)} {x : ℝ × ℂ}
  (h : IsNeckPair m p η α α')
include h

/-- The transport round the circle is the same on both sheets. -/
theorem baseTransport_time :
    baseTransport α ((0, ringPoint) + (1, 0)) = baseTransport α' ((0, ringPoint) + (1, 0)) := by
  refine congrArg (fun b => transport b 1) (funext fun s => ?_)
  have h1 : ∀ r : ℝ, r • (((0 : ℝ), ringPoint) + (1, 0) - (0, ringPoint)) =
      r • ((1 : ℝ), (0 : ℂ)) := fun r => by simp
  have h2 : ((0 : ℝ), ringPoint) + Real.smoothTransition s • ((1 : ℝ), (0 : ℂ)) =
      (Real.smoothTransition s, ringPoint) := by simp
  rw [h1, h1, h2, map_smul, map_smul, h.time]

theorem dist_up_one (hx : x ∈ coreHorizontal) (hx3 : ‖x‖ ≤ 3) :
    dist (baseTransport α (x + (0, 1)) * baseTransport α ((0, ringPoint) - (0, 1)))
      (baseTransport α x) ≤ 36 * η :=
  dist_baseTransport_mul_le h.up h.nonneg h.curvature_up isCoreStrip_coreHorizontal
    add_one_mem_sheet h.up_one (by simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0) hx
    (by simpa [coreHorizontal] using hx) hx3 (by simp [Prod.norm_def])

theorem dist_up_I (hx : x ∈ coreVertical) (hx3 : ‖x‖ ≤ 3) :
    dist (baseTransport α (x + (0, Complex.I)) *
      baseTransport α ((0, ringPoint) - (0, Complex.I))) (baseTransport α x) ≤ 36 * η :=
  dist_baseTransport_mul_le h.up h.nonneg h.curvature_up isCoreStrip_coreVertical
    add_I_mem_sheet h.up_I (by simpa [coreVertical] using ringPoint_mem_coreVertical 0) hx
    (by simpa [coreVertical] using hx) hx3 (by simp [Prod.norm_def])

theorem dist_low_one (hx : x ∈ coreHorizontal) (hx3 : ‖x‖ ≤ 3) :
    dist (baseTransport α' (x + (0, 1)) * baseTransport α' ((0, ringPoint) - (0, 1)))
      (baseTransport α' x) ≤ 36 * η :=
  dist_baseTransport_mul_le h.low h.nonneg h.curvature_low isCoreStrip_coreHorizontal
    add_one_mem_sheet h.low_one (by simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0) hx
    (by simpa [coreHorizontal] using hx) hx3 (by simp [Prod.norm_def])

theorem dist_low_I (hx : x ∈ coreVertical) (hx3 : ‖x‖ ≤ 3) :
    dist (baseTransport α' (x + (0, Complex.I))) (p * baseTransport α' x *
      (p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I)))) ≤ 36 * η :=
  dist_baseTransport_add_le h.low h.nonneg h.curvature_low isCoreStrip_coreVertical h.norm_p
    h.low_I (by simpa [coreVertical] using ringPoint_mem_coreVertical 0) hx
    (by simpa [coreVertical] using hx) (by linarith) (by simp [Prod.norm_def])

/-- The relation round the circle on the lower sheet. -/
theorem dist_low_time (hW : IsCoreStrip W) (hx : x ∈ W) (hx3 : ‖x‖ ≤ 3) :
    dist (baseTransport α' (x + (1, 0))) (m * baseTransport α' x *
      (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)))) ≤ 36 * η :=
  h.baseTransport_time ▸ dist_baseTransport_add_le h.low h.nonneg h.curvature_low hW h.norm_m
    h.low_time (hW.add_time (hW.mem 0)) hx (hW.add_time hx) (by linarith) (by simp [Prod.norm_def])

theorem norm_T_U : ‖m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)) *
    baseTransport α ((0, ringPoint) - (0, 1)) - baseTransport α ((0, ringPoint) - (0, 1)) *
      (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)))‖ ≤ 72 * η :=
  norm_time_mul_sub_le h.up h.nonneg h.curvature_up isCoreStrip_coreHorizontal h.norm_m h.up_time
    add_one_mem_sheet h.up_one (by simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0)
    (by simp [Prod.norm_def])

theorem norm_T_V : ‖m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)) *
    baseTransport α ((0, ringPoint) - (0, Complex.I)) -
      baseTransport α ((0, ringPoint) - (0, Complex.I)) *
        (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)))‖ ≤ 72 * η :=
  norm_time_mul_sub_le h.up h.nonneg h.curvature_up isCoreStrip_coreVertical h.norm_m h.up_time
    add_I_mem_sheet h.up_I (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)
    (by simp [Prod.norm_def])

theorem norm_T_A : ‖m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)) *
    baseTransport α' ((0, ringPoint) - (0, 1)) - baseTransport α' ((0, ringPoint) - (0, 1)) *
      (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)))‖ ≤ 72 * η :=
  h.baseTransport_time ▸ norm_time_mul_sub_le h.low h.nonneg h.curvature_low
    isCoreStrip_coreHorizontal h.norm_m h.low_time add_one_mem_sheet h.low_one
      (by simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0) (by simp [Prod.norm_def])

theorem norm_T_J : ‖m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)) *
    (p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))) +
      p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I)) *
        (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)))‖ ≤ 72 * η := by
  have hm0 : m ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_m])
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_p])
  have hc : ‖((0 : ℝ), ringPoint)‖ ≤ 1 := by
    rw [Prod.norm_def, norm_ringPoint, norm_zero]
    norm_num
  have he : ‖((1 : ℝ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have he' : ‖((0 : ℝ), Complex.I)‖ = 1 := by simp [Prod.norm_def]
  have h1 := h.dist_low_time isCoreStrip_coreVertical (x := (0, ringPoint) + (0, Complex.I))
    (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)
    ((norm_add_le _ _).trans (by linarith))
  have h2 := h.dist_low_I (x := (0, ringPoint) + (1, 0))
    (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)
    ((norm_add_le _ _).trans (by linarith))
  rw [add_right_comm, ← h.baseTransport_time] at h2
  set T := m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0)) with hT
  set J := p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I)) with hJ
  have hT' : baseTransport α ((0, ringPoint) + (1, 0)) = m * T := by
    rw [hT, mul_inv_cancel_left₀ hm0]
  have hJ' : baseTransport α' ((0, ringPoint) + (0, Complex.I)) = p * J := by
    rw [hJ, mul_inv_cancel_left₀ hp0]
  rw [hT'] at h2
  rw [hJ'] at h1
  have h3 := (dist_triangle_left _ _ _).trans (add_le_add h2 h1)
  have h4 : p * (m * T) * J - m * (p * J) * T = p * m * (T * J + J * T) := by
    rw [← mul_assoc m p J, h.anticommute]
    noncomm_ring
  rw [dist_eq_norm, h4, norm_mul, norm_mul, h.norm_p, h.norm_m, one_mul, one_mul] at h3
  exact h3.trans_eq (by ring)

end IsNeckPair

end FurtherProofs.PropertyP
