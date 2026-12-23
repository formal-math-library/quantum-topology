/-
The relations between the transports on two sheets in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckPair

/-!
# The relations between the transports

The transports of a connection with small curvature on the two sheets of a neck agree on the ring in
which the sheets are glued, up to the holonomies of the loops.

## Main result

* `FurtherProofs.PropertyP.IsNeckPair.isNeckTransport`: the relations.
-/

open scoped Quaternion
open Set FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- Products of nearly equal factors. -/
theorem dist_mul_mul_le_of_norm {a b c d : ℍ[ℝ]} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    dist (a * b) (c * d) ≤ dist a c + dist b d :=
  (dist_triangle _ (c * b) _).trans_eq
    (congrArg₂ _ (dist_mul_right_of_norm hb) (dist_mul_left_of_norm hc))

theorem inner_ringCorner (u : ℂ) (a b : ℝ) :
    inner ℝ u (ringCorner a b).2 = u.re * (a * (3 / 20)) + u.im * (b * (1 / 5)) :=
  inner_eq_re_add_im _ _

theorem ringCorner_one : ringCorner 1 1 = (0, ringPoint) := by
  simp [ringCorner, ringPoint]

theorem ringCorner_mem_ringLens {u : ℂ} (hu : ‖u‖ = 1) {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (h : 7 / 50 < u.re * (a * (3 / 20)) + u.im * (b * (1 / 5))) : ringCorner a b ∈ ringLens u := by
  have h1 : Complex.normSq (ringCorner a b).2 = a ^ 2 * (3 / 20) ^ 2 + b ^ 2 * (1 / 5) ^ 2 := by
    rw [ringCorner, Complex.normSq_apply]
    ring
  rw [mem_ringLens_iff hu, inner_ringCorner, h1, ha, hb]
  exact ⟨h, by linarith⟩

/-- The parts of the ring are small. -/
theorem norm_le_one_of_mem_ringLens {u : ℂ} (hu : IsUnitDirection u) {x : ℝ × ℂ}
    (hx : x ∈ ringLens u) (hx1 : |x.1| ≤ 1) : ‖x‖ ≤ 1 := by
  refine max_le hx1 ?_
  have h1 := (mem_ringLens_iff hu.1).1 hx
  have h2 := (real_inner_le_norm u x.2).trans_eq (by rw [hu.1, one_mul])
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg x.2]

/-- The part of the ring in the direction `u` lies between two lines. -/
theorem inner_mem_Ioo_of_mem_ringLens {u : ℂ} (hu : ‖u‖ = 1) {x : ℝ × ℂ} (hx : x ∈ ringLens u) :
    inner ℝ u x.2 ∈ Ioo (7 / 50 : ℝ) (25 / 56) := by
  have h1 := (mem_ringLens_iff hu).1 hx
  have h2 := (real_inner_le_norm u x.2).trans_eq (by rw [hu, one_mul])
  rw [Complex.normSq_eq_norm_sq] at h1
  refine ⟨h1.1, ?_⟩
  nlinarith [norm_nonneg x.2]

theorem ringLens_neg_one_add_one {x : ℝ × ℂ}
    (hx : x ∈ ringLens (-1)) : x + (0, 1) ∈ coreVertical := by
  have h1 := inner_mem_Ioo_of_mem_ringLens isUnitDirection_neg_one.1 hx
  rw [inner_eq_re_add_im] at h1
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, mem_Ioo] at h1
  exact ⟨by simp; linarith [h1.2], by simp; linarith [h1.1]⟩

theorem ringLens_neg_I_add_I {x : ℝ × ℂ}
    (hx : x ∈ ringLens (-Complex.I)) : x + (0, Complex.I) ∈ coreHorizontal := by
  have h1 := inner_mem_Ioo_of_mem_ringLens isUnitDirection_neg_I.1 hx
  rw [inner_eq_re_add_im] at h1
  simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, mem_Ioo] at h1
  exact ⟨by simp; linarith [h1.2], by simp; linarith [h1.1]⟩

/-- A translate of the ring in a direction without twist. -/
theorem dist_translate_mul_le {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}
    {η : ℝ} {W : Set (ℝ × ℂ)} {τ x y : ℝ × ℂ} (hα : IsConnectionOn α sheet) (hη0 : 0 ≤ η)
    (hη : ∀ x v w, x ∈ coreSheet → ‖formCurvature α x v w‖ ≤ η * ‖v‖ * ‖w‖) (hW : IsCoreStrip W)
    (hτ : ∀ x v, x ∈ sheet → α (x + τ) v = α x v) {u : ℂ} (hu : IsUnitDirection u)
    (hy : y ∈ ringLens u) (hx : x ∈ ringLens u) (hy1 : |y.1| ≤ 1) (hx1 : |x.1| ≤ 1)
    (hy' : y + τ ∈ W) (hx' : x + τ ∈ W) (hτ1 : ‖τ‖ ≤ 1) {X : ℍ[ℝ]} (hX : ‖X‖ = 1)
    (h : dist (baseTransport α (y + τ) * X) (baseTransport α y) ≤ 36 * η) :
    dist (baseTransport α (x + τ) * X) (segmentTransport α y x * baseTransport α y) ≤ 42 * η := by
  have hs := (ringLens_subset_coreSheet hu).trans coreSheet_subset
  have h1 := dist_baseTransport_translate_le hα hη0 hη hW (q := 1) (convex_ringLens u) hs norm_one
    (fun x v hx => by rw [hτ x v hx, one_mul, inv_one, mul_one]) hy hx hy' hx'
    (norm_le_one_of_mem_ringLens hu hy hy1) (norm_le_one_of_mem_ringLens hu hx hx1) hτ1
  rw [one_mul, inv_one, mul_one, ← dist_mul_right_of_norm hX, mul_assoc] at h1
  have h2 : ‖segmentTransport α y x‖ = 1 :=
    norm_segmentTransport hα (((convex_ringLens u).segment_subset hy hx).trans hs)
  rw [← dist_mul_left_of_norm h2] at h
  linarith [dist_triangle (baseTransport α (x + τ) * X)
    (segmentTransport α y x * (baseTransport α (y + τ) * X))
    (segmentTransport α y x * baseTransport α y)]

namespace IsNeckPair

variable {m p : ℍ[ℝ]} {η : ℝ} {α α' : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {W : Set (ℝ × ℂ)} {x : ℝ × ℂ}
  (h : IsNeckPair m p η α α')
include h

/-- Segments in the ring. -/
theorem dist_ring {u : ℂ} (hu : IsUnitDirection u) {x y : ℝ × ℂ} (hx : x ∈ ringLens u)
    (hy : y ∈ ringLens u) (hx1 : |x.1| ≤ 1) (hy1 : |y.1| ≤ 1) :
    dist (segmentTransport α x y) (segmentTransport α' (ringMap x) (ringMap y)) ≤ 64 * η := by
  have h1 : ‖y - x‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith [norm_le_one_of_mem_ringLens hu hx hx1, norm_le_one_of_mem_ringLens hu hy hy1])
  rw [dist_eq_norm]
  refine (h.ring hu hx hy).trans ?_
  have h2 := h.nonneg
  have h3 : (4 * ‖y - x‖) ^ 2 ≤ 64 := by nlinarith [norm_nonneg (y - x)]
  linarith [mul_le_mul_of_nonneg_left h3 h2]

/-- The transports from the base point on the ring. -/
theorem dist_ring_base {u : ℂ} (hu : IsUnitDirection u) (hc : (0, ringPoint) ∈ ringLens u)
    {x : ℝ × ℂ} (hx : x ∈ ringLens u) (hx1 : |x.1| ≤ 1) :
    dist (baseTransport α x) (baseTransport α' (ringMap x)) ≤ 64 * η := by
  have h1 := h.dist_ring hu hc hx (by simp) hx1
  have h2 : ringMap (0, ringPoint) = (0, ringPoint) := Prod.ext rfl ringInversion_ringPoint
  rwa [h2] at h1

theorem norm_U : ‖baseTransport α ((0, ringPoint) - (0, 1))‖ = 1 :=
  norm_baseTransport h.up isCoreStrip_coreHorizontal
    (by simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0)

theorem norm_V : ‖baseTransport α ((0, ringPoint) - (0, Complex.I))‖ = 1 :=
  norm_baseTransport h.up isCoreStrip_coreVertical
    (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)

theorem norm_A : ‖baseTransport α' ((0, ringPoint) - (0, 1))‖ = 1 :=
  norm_baseTransport h.low isCoreStrip_coreHorizontal
    (by simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0)

theorem norm_J : ‖p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))‖ = 1 := by
  rw [norm_mul, norm_inv, h.norm_p, inv_one, one_mul]
  exact norm_baseTransport h.low isCoreStrip_coreVertical
    (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)

theorem norm_T : ‖m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0))‖ = 1 := by
  rw [norm_mul, norm_inv, h.norm_m, inv_one, one_mul]
  exact norm_baseTransport h.up isCoreStrip_coreVertical
    (isCoreStrip_coreVertical.add_time (ringPoint_mem_coreVertical 0))

theorem dist_ring_left (hx : x ∈ ringLens (-1)) (hx1 : |x.1| ≤ 1) :
    dist (baseTransport α (x + (0, 1)) * baseTransport α ((0, ringPoint) - (0, 1)))
      (baseTransport α' (ringMap x + (0, 1)) * baseTransport α' ((0, ringPoint) - (0, 1))) ≤
        212 * η := by
  have hc : ringCorner (-1) 1 ∈ ringLens (-1) :=
    ringCorner_mem_ringLens isUnitDirection_neg_one.1 (by norm_num) (by norm_num) (by norm_num)
  have hc' : ringCorner (-1) 1 ∈ ringLens Complex.I :=
    ringCorner_mem_ringLens isUnitDirection_I.1 (by norm_num) (by norm_num) (by norm_num)
  have hm : ringMap (ringCorner (-1) 1) = ringCorner (-1) 1 :=
    ringMap_ringCorner (by norm_num) (by norm_num)
  have hc3 : ‖ringCorner (-1) 1‖ ≤ 3 :=
    (norm_le_one_of_mem_ringLens isUnitDirection_I hc' (by simp [ringCorner])).trans (by norm_num)
  have hcH : ringCorner (-1) 1 ∈ coreHorizontal := by norm_num [coreHorizontal, ringCorner]
  have hx' := ringMap_mem_ringLens isUnitDirection_neg_one.1 hx
  have h1 := dist_translate_mul_le h.up h.nonneg h.curvature_up isCoreStrip_coreVertical h.up_one
    isUnitDirection_neg_one hc hx (by simp [ringCorner]) hx1 (ringLens_neg_one_add_one hc)
    (ringLens_neg_one_add_one hx) (by simp [Prod.norm_def]) h.norm_U (h.dist_up_one hcH hc3)
  have h2 := dist_translate_mul_le h.low h.nonneg h.curvature_low isCoreStrip_coreVertical h.low_one
    isUnitDirection_neg_one hc hx' (by simp [ringCorner]) hx1 (ringLens_neg_one_add_one hc)
    (ringLens_neg_one_add_one hx') (by simp [Prod.norm_def]) h.norm_A (h.dist_low_one hcH hc3)
  have h3 := h.dist_ring isUnitDirection_neg_one hc hx (by simp [ringCorner]) hx1
  have h4 := h.dist_ring_base isUnitDirection_I (by
    rw [← ringCorner_one]
    exact ringCorner_mem_ringLens isUnitDirection_I.1 (by norm_num) (by norm_num) (by norm_num)) hc'
      (by simp [ringCorner])
  rw [hm] at h3 h4
  have h5 := dist_mul_mul_le_of_norm (a := segmentTransport α (ringCorner (-1) 1) x)
    (b := baseTransport α (ringCorner (-1) 1))
    (c := segmentTransport α' (ringCorner (-1) 1) (ringMap x))
    (d := baseTransport α' (ringCorner (-1) 1))
    (norm_baseTransport h.up isCoreStrip_coreHorizontal hcH) (norm_segmentTransport h.low
      (((convex_ringLens _).segment_subset hc hx').trans
        ((ringLens_subset_coreSheet isUnitDirection_neg_one).trans coreSheet_subset)))
  rw [dist_comm] at h2
  linarith [dist_triangle4
    (baseTransport α (x + (0, 1)) * baseTransport α ((0, ringPoint) - (0, 1)))
    (segmentTransport α (ringCorner (-1) 1) x * baseTransport α (ringCorner (-1) 1))
    (segmentTransport α' (ringCorner (-1) 1) (ringMap x) * baseTransport α' (ringCorner (-1) 1))
    (baseTransport α' (ringMap x + (0, 1)) * baseTransport α' ((0, ringPoint) - (0, 1)))]

theorem dist_ring_bottom (hx : x ∈ ringLens (-Complex.I)) (hx1 : |x.1| ≤ 1) :
    dist (p * (baseTransport α (x + (0, Complex.I)) *
      baseTransport α ((0, ringPoint) - (0, Complex.I))) *
        (p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))))
      (baseTransport α' (ringMap x + (0, Complex.I))) ≤ 212 * η := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_p])
  have hc : ringCorner 1 (-1) ∈ ringLens (-Complex.I) :=
    ringCorner_mem_ringLens isUnitDirection_neg_I.1 (by norm_num) (by norm_num) (by norm_num)
  have hc' : ringCorner 1 (-1) ∈ ringLens 1 :=
    ringCorner_mem_ringLens isUnitDirection_one.1 (by norm_num) (by norm_num) (by norm_num)
  have hm : ringMap (ringCorner 1 (-1)) = ringCorner 1 (-1) :=
    ringMap_ringCorner (by norm_num) (by norm_num)
  have hc1 : ‖ringCorner 1 (-1)‖ ≤ 1 :=
    norm_le_one_of_mem_ringLens isUnitDirection_one hc' (by simp [ringCorner])
  have hcV : ringCorner 1 (-1) ∈ coreVertical := by norm_num [coreVertical, ringCorner]
  have hx' := ringMap_mem_ringLens isUnitDirection_neg_I.1 hx
  have hs := (ringLens_subset_coreSheet isUnitDirection_neg_I).trans coreSheet_subset
  have h1 := dist_translate_mul_le h.up h.nonneg h.curvature_up isCoreStrip_coreHorizontal h.up_I
    isUnitDirection_neg_I hc hx (by simp [ringCorner]) hx1 (ringLens_neg_I_add_I hc)
    (ringLens_neg_I_add_I hx) (by simp [Prod.norm_def]) h.norm_V
    (h.dist_up_I hcV (hc1.trans (by norm_num)))
  have h2 := dist_baseTransport_translate_le h.low h.nonneg h.curvature_low
    isCoreStrip_coreHorizontal (convex_ringLens _) hs h.norm_p h.low_I hc hx'
    (ringLens_neg_I_add_I hc) (ringLens_neg_I_add_I hx') hc1
    (norm_le_one_of_mem_ringLens isUnitDirection_neg_I hx' hx1) (by simp [Prod.norm_def])
  have h2' := h.dist_low_I hcV (hc1.trans (by norm_num))
  have h3 := h.dist_ring isUnitDirection_neg_I hc hx (by simp [ringCorner]) hx1
  have h4 := h.dist_ring_base isUnitDirection_one (by
    rw [← ringCorner_one]
    exact ringCorner_mem_ringLens isUnitDirection_one.1 (by norm_num) (by norm_num) (by norm_num))
      hc' (by simp [ringCorner])
  rw [hm] at h3 h4
  set J := p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))
  set S := segmentTransport α (ringCorner 1 (-1)) x
  set S' := segmentTransport α' (ringCorner 1 (-1)) (ringMap x)
  have hS' : ‖S'‖ = 1 :=
    norm_segmentTransport h.low (((convex_ringLens _).segment_subset hc hx').trans hs)
  have h5 := dist_mul_mul_le_of_norm (a := S) (b := baseTransport α (ringCorner 1 (-1)))
    (c := S') (d := baseTransport α' (ringCorner 1 (-1)))
    (norm_baseTransport h.up isCoreStrip_coreVertical hcV) hS'
  have hJ := h.norm_J
  have h6 : ∀ {X Y : ℍ[ℝ]}, dist (p * X * J) (p * Y * J) = dist X Y := fun {X Y} => by
    rw [dist_mul_right_of_norm hJ, dist_mul_left_of_norm h.norm_p]
  have h7 : ‖p * S' * p⁻¹‖ = 1 := by rw [norm_mul, norm_mul, norm_inv, h.norm_p, hS']; norm_num
  rw [← dist_mul_left_of_norm h7] at h2'
  have h8 : p * S' * p⁻¹ * (p * baseTransport α' (ringCorner 1 (-1)) * J) =
      p * (S' * baseTransport α' (ringCorner 1 (-1))) * J := by
    simp only [mul_assoc, inv_mul_cancel_left₀ hp0]
  rw [h8] at h2'
  rw [← h6] at h1 h5
  rw [dist_comm] at h2 h2'
  have h9 := dist_triangle (p * (S' * baseTransport α' (ringCorner 1 (-1))) * J) _ _ |>.trans
    (add_le_add h2' h2)
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add h1 h5) h9).trans ?_)
  linarith

theorem norm_U_V : ‖baseTransport α ((0, ringPoint) - (0, 1)) *
    baseTransport α ((0, ringPoint) - (0, Complex.I)) -
      baseTransport α ((0, ringPoint) - (0, Complex.I)) *
        baseTransport α ((0, ringPoint) - (0, 1))‖ ≤ 288 * η :=
  (norm_mul_sub_mul_le h.norm_T h.norm_J h.norm_U h.norm_V h.norm_T_J h.norm_T_U
    h.norm_T_V).trans_eq (by ring)

theorem norm_A_J : ‖baseTransport α' ((0, ringPoint) - (0, 1)) *
    (p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))) -
      p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I)) *
        baseTransport α' ((0, ringPoint) - (0, 1))‖ ≤ 856 * η := by
  have hc : ringCorner (-1) (-1) ∈ ringLens (-1) :=
    ringCorner_mem_ringLens isUnitDirection_neg_one.1 (by norm_num) (by norm_num) (by norm_num)
  have hc' : ringCorner (-1) (-1) ∈ ringLens (-Complex.I) :=
    ringCorner_mem_ringLens isUnitDirection_neg_I.1 (by norm_num) (by norm_num) (by norm_num)
  have hm : ringMap (ringCorner (-1) (-1)) = ringCorner (-1) (-1) :=
    ringMap_ringCorner (by norm_num) (by norm_num)
  have hc1 : ‖ringCorner (-1) (-1)‖ ≤ 1 :=
    norm_le_one_of_mem_ringLens isUnitDirection_neg_one hc (by simp [ringCorner])
  have hH : ringCorner (-1) (-1) + (0, Complex.I) ∈ coreHorizontal := by
    norm_num [coreHorizontal, ringCorner]
  have hV : ringCorner (-1) (-1) + (0, 1) ∈ coreVertical := by
    norm_num [coreVertical, ringCorner]
  have hn1 : ‖((0 : ℝ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have hn2 : ‖((0 : ℝ), Complex.I)‖ = 1 := by simp [Prod.norm_def]
  have hH3 : ‖ringCorner (-1) (-1) + (0, Complex.I)‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
  have hV3 : ‖ringCorner (-1) (-1) + (0, 1)‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
  have h1 := h.dist_low_one hH hH3
  have h2 := h.dist_low_I hV hV3
  have h3 := h.dist_up_one hH hH3
  have h4 := h.dist_up_I hV hV3
  have h5 := h.dist_ring_left hc (by simp [ringCorner])
  have h6 := h.dist_ring_bottom hc' (by simp [ringCorner])
  have h7 := h.norm_U_V
  rw [← dist_eq_norm] at h7 ⊢
  rw [hm] at h5 h6
  rw [add_right_comm] at h1 h3
  have hU := h.norm_U
  have hV' := h.norm_V
  have hA := h.norm_A
  have hJ := h.norm_J
  have hz : ‖baseTransport α (ringCorner (-1) (-1) + (0, 1) + (0, Complex.I))‖ = 1 :=
    norm_baseTransport h.up isCoreStrip_coreVertical (by simpa [coreVertical] using hV)
  have ha : ‖baseTransport α' (ringCorner (-1) (-1) + (0, 1))‖ = 1 :=
    norm_baseTransport h.low isCoreStrip_coreVertical hV
  set A := baseTransport α' ((0, ringPoint) - (0, 1))
  set U := baseTransport α ((0, ringPoint) - (0, 1))
  set V := baseTransport α ((0, ringPoint) - (0, Complex.I))
  set J := p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))
  set a := baseTransport α' (ringCorner (-1) (-1) + (0, 1))
  set b := baseTransport α' (ringCorner (-1) (-1) + (0, Complex.I))
  set z := baseTransport α (ringCorner (-1) (-1) + (0, 1) + (0, Complex.I))
  have hpJ : ∀ {X Y : ℍ[ℝ]}, dist (p * X * J) (p * Y * J) = dist X Y := fun {X Y} => by
    rw [dist_mul_right_of_norm hJ, dist_mul_left_of_norm h.norm_p]
  -- the two ways from the corner to the opposite one
  have e1 : dist (p * (z * U * V) * J) b ≤ 248 * η := by
    rw [← dist_mul_right_of_norm hV', ← hpJ] at h3
    linarith [dist_triangle (p * (z * U * V) * J) _ _ |>.trans (add_le_add h3 h6)]
  have e2 : dist (p * (z * V * U) * J) (p * (a * A) * J) ≤ 248 * η := by
    rw [hpJ]
    rw [← dist_mul_right_of_norm hU] at h4
    linarith [dist_triangle (z * V * U) _ _ |>.trans (add_le_add h4 h5)]
  have e3 : dist (p * (z * U * V) * J) (p * (z * V * U) * J) ≤ 288 * η := by
    rwa [hpJ, mul_assoc, mul_assoc, dist_mul_left_of_norm hz]
  have e4 : dist (p * a * J * A) b ≤ 72 * η := by
    rw [← dist_mul_right_of_norm hA, dist_comm] at h2
    linarith [dist_triangle (p * a * J * A) _ _ |>.trans (add_le_add h2 h1)]
  have e5 : dist (A * J) (J * A) = dist (p * (a * A) * J) (p * a * J * A) := by
    have hpa : ‖p * a‖ = 1 := by rw [norm_mul, h.norm_p, ha, one_mul]
    rw [← dist_mul_left_of_norm hpa]
    simp only [mul_assoc]
  rw [e5]
  rw [dist_comm] at e2 e4
  have e6 := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add e2 (dist_comm _ _ |>.trans_le e3)) e1)
  linarith [dist_triangle (p * (a * A) * J) b (p * a * J * A)]

/-- **The relations between the transports** on the two sheets. -/
theorem isNeckTransport : IsNeckTransport p (856 * η) (baseTransport α) (baseTransport α')
    (baseTransport α ((0, ringPoint) - (0, 1))) (baseTransport α ((0, ringPoint) - (0, Complex.I)))
    (baseTransport α' ((0, ringPoint) - (0, 1)))
    (p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I)))
    (m⁻¹ * baseTransport α ((0, ringPoint) + (1, 0))) := by
  have h0 := h.nonneg
  have hJ : p * (p⁻¹ * baseTransport α' ((0, ringPoint) + (0, Complex.I))) =
      baseTransport α' ((0, ringPoint) + (0, Complex.I)) :=
    mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [h.norm_p])) _
  exact {
    norm_up := fun hx => hx.elim (norm_baseTransport h.up isCoreStrip_coreHorizontal)
      (norm_baseTransport h.up isCoreStrip_coreVertical)
    norm_low := fun hx => hx.elim (norm_baseTransport h.low isCoreStrip_coreHorizontal)
      (norm_baseTransport h.low isCoreStrip_coreVertical)
    norm_U := h.norm_U
    norm_V := h.norm_V
    norm_A := h.norm_A
    norm_J := h.norm_J
    norm_T := h.norm_T
    up_one := fun hx hx2 => by
      rw [← dist_eq_norm]
      linarith [h.dist_up_one hx (by linarith)]
    up_I := fun hx hx2 => by
      rw [← dist_eq_norm]
      linarith [h.dist_up_I hx (by linarith)]
    low_one := fun hx hx2 => by
      rw [← dist_eq_norm]
      linarith [h.dist_low_one hx (by linarith)]
    low_I := fun hx hx2 => by
      rw [← dist_eq_norm]
      linarith [h.dist_low_I hx (by linarith)]
    ring := fun {x} hx hx1 => by
      rw [← dist_eq_norm]
      have hc : ∀ {u : ℂ}, ‖u‖ = 1 → 7 / 50 < u.re * (1 * (3 / 20)) + u.im * (1 * (1 / 5)) →
          ((0 : ℝ), ringPoint) ∈ ringLens u := fun hu h => by
        rw [← ringCorner_one]
        exact ringCorner_mem_ringLens hu (by norm_num) (by norm_num) h
      rcases hx with hx | hx
      · linarith [h.dist_ring_base isUnitDirection_I (hc isUnitDirection_I.1 (by norm_num)) hx hx1]
      · linarith [h.dist_ring_base isUnitDirection_one (hc isUnitDirection_one.1 (by norm_num))
          hx hx1]
    ring_left := fun hx hx1 => by
      rw [← dist_eq_norm]
      linarith [h.dist_ring_left hx hx1]
    ring_bottom := fun hx hx1 => by
      rw [← dist_eq_norm]
      linarith [h.dist_ring_bottom hx hx1]
    U_V := h.norm_U_V.trans (by linarith)
    A_J := h.norm_A_J
    T_U := h.norm_T_U.trans (by linarith)
    T_V := h.norm_T_V.trans (by linarith)
    T_A := h.norm_T_A.trans (by linarith)
    T_J := h.norm_T_J.trans (by linarith)
    J_J := (norm_mul_self_add_one_le h.norm_J h.norm_T).trans (h.norm_T_J.trans (by linarith)) }

end IsNeckPair

end FurtherProofs.PropertyP
