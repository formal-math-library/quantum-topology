/-
Rays through the images of small spheres under a straightened family.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Straighten
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Rays through images of small spheres

Inside a radius of straightening every blend of a map with its linear part is close to the linear
part, so it carries each sphere round the origin to a hypersurface that every ray meets once, and
the ball inside it to the segments of the rays before that point.

## Main results

* `IsStraightRadius.existsUnique_blend_ray`: each ray meets the image of a sphere once.
* `IsStraightRadius.blend_ray_mem_iff`: the image of the ball is star-shaped.
* `IsStraightRadius.exists_continuous_rim`: the rim of that image.
* `IsStraightRadius.existsUnique_straight`: the directions of the blend are a bijection of each
  sphere with the unit sphere.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The map blended with its linear part by a constant weight. -/
def blend (G : P × E4 → E4) (p : P) (s : ℝ) (v : E4) : E4 :=
  linearPart G p v + s • (G (p, v) - linearPart G p v)

theorem straight_eq_blend (G : P × E4 → E4) (ρ : P → ℝ) (p : P) (v : E4) :
    straight G ρ (p, v) = blend G p (straightWeight ρ (p, v)) v := rfl

theorem blend_one (G : P × E4 → E4) (p : P) (v : E4) : blend G p 1 v = G (p, v) := by
  simp [blend]

namespace IsStraightRadius

variable {G : P × E4 → E4} {O : Set (P × E4)} {ρ : P → ℝ} (h : IsStraightRadius G O ρ)
  (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
include h hO hG

theorem hasFDerivAt_blend {p : P} {s : ℝ} {v : E4} (hv : ‖v‖ ≤ ρ p) :
    HasFDerivAt (blend G p s) (linearPart G p + s •
      ((fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4) - linearPart G p)) v :=
  (linearPart G p).hasFDerivAt.add
    (((h.hasFDerivAt_slice hO hG hv).sub (linearPart G p).hasFDerivAt).const_smul s)

/-- The blend less the linear part contracts. -/
theorem blend_sub_lipschitz (p : P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ m : ℝ, 0 < m ∧ (∀ w, m * ‖w‖ ≤ ‖linearPart G p w‖) ∧
      ∀ v v', ‖v‖ ≤ ρ p → ‖v'‖ ≤ ρ p →
        ‖(blend G p s v - linearPart G p v) - (blend G p s v' - linearPart G p v')‖ ≤
          m / 4 * ‖v - v'‖ := by
  obtain ⟨m, hm, hA, hd⟩ := h.near p
  refine ⟨m, hm, hA, fun v v' hv hv' => ?_⟩
  refine (convex_closedBall (0 : E4) (ρ p)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => blend G p s x - linearPart G p x) (fun x hx =>
      ((h.hasFDerivAt_blend hO hG (mem_closedBall_zero_iff.1 hx)).sub
        (linearPart G p).hasFDerivAt).hasFDerivWithinAt) (fun x hx => ?_)
    (mem_closedBall_zero_iff.2 hv') (mem_closedBall_zero_iff.2 hv)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [add_sub_cancel_left, smul_apply, norm_smul, Real.norm_of_nonneg hs.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
  simpa using hd x (mem_closedBall_zero_iff.1 hx) w

theorem continuousOn_blend (p : P) (s : ℝ) :
    ContinuousOn (blend G p s) (closedBall 0 (ρ p)) := fun _ hx =>
  (h.hasFDerivAt_blend hO hG (mem_closedBall_zero_iff.1 hx)).continuousAt.continuousWithinAt

/-- The blend is open on the ball. -/
theorem image_blend_mem_nhds {p : P} {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ≤ ρ p) {v : E4}
    (hv : ‖v‖ < r) : blend G p s '' ball 0 r ∈ 𝓝 (blend G p s v) := by
  obtain ⟨m, hm, hA, hd⟩ := h.near p
  have hvρ : ‖v‖ ≤ ρ p := (hv.trans_le hr).le
  have hc : ContDiffAt ℝ ∞ (blend G p s) v := by
    have h1 := (hG.contDiffAt (hO.mem_nhds (h.mem p v hvρ))).comp v
      (f := fun x : E4 => (p, x)) (contDiffAt_const.prodMk contDiffAt_id)
    exact (linearPart G p).contDiff.contDiffAt.add
      ((h1.sub (linearPart G p).contDiff.contDiffAt).const_smul s)
  set L : E4 →L[ℝ] E4 := linearPart G p +
    s • ((fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4) - linearPart G p)
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    have h1 : linearPart G p w = -(s • (fderiv ℝ G (p, v) (0, w) - linearPart G p w)) :=
      eq_neg_of_add_eq_zero_left (by simpa [L] using hw)
    have h2 := hA w
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at h2
    have h3 := mul_le_of_le_one_left (norm_nonneg _) hs.2 (a := s)
      (b := ‖fderiv ℝ G (p, v) (0, w) - linearPart G p w‖)
    by_contra hw0
    nlinarith [hd v hvρ w, norm_pos_iff.2 hw0]
  have hsurj : L.range = ⊤ := LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).1 hinj)
  rw [← (hc.hasStrictFDerivAt' (h.hasFDerivAt_blend hO hG hvρ) (by simp)).map_nhds_eq_of_surj
    hsurj]
  exact image_mem_map (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv))

variable (h0 : ∀ p, G (p, 0) = 0)
include h0

omit h hO hG in
theorem blend_zero (p : P) (s : ℝ) : blend G p s 0 = 0 := by simp [blend, h0]

/-- A ray meets the image of a sphere at most once. -/
theorem eq_of_blend_smul {p : P} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v v' : E4}
    (hv : ‖v‖ ≤ ρ p) (hn : ‖v‖ = ‖v'‖) {c : ℝ} (hc : 0 < c)
    (he : blend G p s v = c • blend G p s v') : v = v' := by
  wlog hc1 : c ≤ 1 generalizing v v' c
  · refine (this (v := v') (v' := v) (hn ▸ hv) hn.symm (inv_pos.2 hc) ?_
      (inv_le_one_of_one_le₀ (not_le.1 hc1).le)).symm
    rw [he, inv_smul_smul₀ hc.ne']
  obtain ⟨m, hm, hA, hE⟩ := h.blend_sub_lipschitz hO hG p hs
  have hv' : ‖v'‖ ≤ ρ p := hn ▸ hv
  set B := fun x => blend G p s x - linearPart G p x
  set r := ‖v‖
  set d := ‖v - v'‖
  have h1 : ‖B v‖ ≤ m / 4 * r := by
    simpa [B, blend_zero h0] using hE v 0 hv (by simp [(h.pos p).le])
  have h2 : ‖B v - B v'‖ ≤ m / 4 * d := hE v v' hv hv'
  have h3 : linearPart G p (v - c • v') = -((1 - c) • B v + c • (B v - B v')) := by
    simp only [B, map_sub, map_smul, he]
    module
  have h4 : m * ‖v - c • v'‖ ≤ m / 4 * ((1 - c) * r + c * d) := by
    refine (hA _).trans ?_
    rw [h3, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hc1), Real.norm_of_nonneg hc.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hc1),
      mul_le_mul_of_nonneg_left h2 hc.le]
  have h5 : ‖v - c • v'‖ ^ 2 = ((1 - c) * r) ^ 2 + c * d ^ 2 := by
    simp only [d, r, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hc.le, hn]
    ring
  have h6 : 4 * ‖v - c • v'‖ ≤ (1 - c) * r + c * d := by nlinarith
  have h7 : 16 * ‖v - c • v'‖ ^ 2 ≤ ((1 - c) * r + c * d) ^ 2 := by
    nlinarith [norm_nonneg (v - c • v')]
  by_contra hne
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [sq_nonneg ((1 - c) * r - c * d), mul_le_mul_of_nonneg_left hc1 hc.le,
    mul_pos hc (mul_pos hd hd)]

variable {p : P} {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hrρ : r ≤ ρ p) {d : E4}
  (hd : ‖d‖ = 1)
include hs hr hrρ hd

omit hs in
/-- The point at which a ray leaves the image of the closed ball comes from the sphere. -/
theorem exists_blend_exit (Z : Set ℝ) (hZ : IsClosed Z) (hZ0 : (0 : ℝ) ∈ Z) :
    ∃ c ∈ Z, ∃ v, ‖v‖ ≤ r ∧ blend G p s v = c • d ∧
      ∀ c' ∈ Z, ∀ v', ‖v'‖ ≤ r → blend G p s v' = c' • d → c' ≤ c := by
  set K := blend G p s '' closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall (0 : E4) r).image_of_continuousOn
    ((h.continuousOn_blend hO hG p s).mono (closedBall_subset_closedBall hrρ))
  set J : Set ℝ := Z ∩ (fun c : ℝ => c • d) ⁻¹' K
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hJ : IsCompact J := (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    (hZ.inter (hK.isClosed.preimage (continuous_id.smul continuous_const))) fun c hc => by
      have h1 := mem_closedBall_zero_iff.1 (hR hc.2)
      rw [norm_smul, hd, mul_one, Real.norm_eq_abs] at h1
      exact abs_le.1 h1
  have hne : J.Nonempty :=
    ⟨0, hZ0, 0, mem_closedBall_self hr.le, by simp [blend_zero h0]⟩
  obtain ⟨c, ⟨hcZ, v, hv, e⟩, hmax⟩ := hJ.exists_isGreatest hne
  exact ⟨c, hcZ, v, mem_closedBall_zero_iff.1 hv, e, fun c' hc' v' hv' e' =>
    hmax ⟨hc', v', mem_closedBall_zero_iff.2 hv', e'⟩⟩

omit h0 hr hd in
/-- An inner point of the image on the ray is not the exit. -/
theorem exists_gt_of_norm_lt {v : E4} (hv : ‖v‖ < r) {c : ℝ} (e : blend G p s v = c • d) {b : ℝ}
    (hb : c < b) : ∃ c' ∈ Ioo c b, ∃ v', ‖v'‖ < r ∧ blend G p s v' = c' • d := by
  have hev : ∀ᶠ c' : ℝ in 𝓝[>] c, c' • d ∈ blend G p s '' ball 0 r :=
    nhdsWithin_le_nhds ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (by
      have h1 := h.image_blend_mem_nhds hO hG hs hrρ hv
      rw [e] at h1
      exact h1))
  obtain ⟨c', ⟨v', hv', e'⟩, hc'⟩ := (hev.and (Ioo_mem_nhdsGT hb)).exists
  exact ⟨c', hc', v', mem_ball_zero_iff.1 hv', e'⟩

/-- **Each ray meets the image of a sphere once.** -/
theorem existsUnique_blend_ray :
    ∃! v, ‖v‖ = r ∧ ∃ c > (0 : ℝ), blend G p s v = c • d := by
  obtain ⟨c, hc, v, hv, e, hmax⟩ := h.exists_blend_exit hO hG h0 hr hrρ hd (Ici 0)
    isClosed_Ici self_mem_Ici
  have hvr : ‖v‖ = r := hv.eq_or_lt.resolve_right fun hlt => by
    obtain ⟨c', hc', v', hv', e'⟩ :=
      h.exists_gt_of_norm_lt hO hG hs hrρ hlt e (lt_add_one c)
    exact hc'.1.not_ge (hmax c' (hc.trans hc'.1.le) v' hv'.le e')
  have hc0 : 0 < c := (show 0 ≤ c from hc).lt_of_ne fun hc0 => by
    obtain ⟨m, hm, hA, hE⟩ := h.blend_sub_lipschitz hO hG p hs
    have h1 := hE v 0 (hvr ▸ hrρ) (by simp [(h.pos p).le])
    rw [blend_zero h0, map_zero, sub_self, sub_zero, sub_zero, e, ← hc0, zero_smul,
      zero_sub, norm_neg, hvr] at h1
    nlinarith [hA v]
  refine ⟨v, ⟨hvr, c, hc0, e⟩, fun v' ⟨hv', c', hc', e'⟩ => ?_⟩
  refine h.eq_of_blend_smul hO hG h0 hs (hv' ▸ hrρ) (hv'.trans hvr.symm) (div_pos hc' hc0) ?_
  rw [e, e', smul_smul, div_mul_cancel₀ _ hc0.ne']

/-- **The image of the ball is star-shaped.** -/
theorem blend_ray_mem_iff {v : E4} (hv : ‖v‖ = r) {k : ℝ} (hk : 0 < k)
    (e : blend G p s v = k • d) {c : ℝ} (hc : 0 ≤ c) :
    c • d ∈ blend G p s '' ball 0 r ↔ c < k := by
  have hd0 : d ≠ 0 := fun h' => by simp [h'] at hd
  have key : ∀ c' v', 0 < c' → ‖v'‖ = r → blend G p s v' = c' • d → c' = k :=
    fun c' v' hc' hv' e' => by
    obtain rfl := (h.existsUnique_blend_ray hO hG h0 hs hr hrρ hd).unique
      ⟨hv', c', hc', e'⟩ ⟨hv, k, hk, e⟩
    exact smul_left_injective ℝ hd0 (e'.symm.trans e)
  constructor
  · rintro ⟨v', hv', e'⟩
    rw [mem_ball_zero_iff] at hv'
    obtain ⟨C, hC, w, hw, ew, hmax⟩ := h.exists_blend_exit hO hG h0 hr hrρ hd (Ici 0)
      isClosed_Ici self_mem_Ici
    have hwr : ‖w‖ = r := hw.eq_or_lt.resolve_right fun hlt => by
      obtain ⟨c', hc', v'', hv'', e''⟩ :=
        h.exists_gt_of_norm_lt hO hG hs hrρ hlt ew (lt_add_one C)
      exact hc'.1.not_ge (hmax c' (le_trans hC hc'.1.le) v'' hv''.le e'')
    obtain ⟨c', hc', v'', hv'', e''⟩ :=
      h.exists_gt_of_norm_lt hO hG hs hrρ hv' e' (lt_add_one c)
    have h1 := hmax c' (hc.trans hc'.1.le) v'' hv''.le e''
    rw [← key C w (hc.trans_lt (hc'.1.trans_le h1)) hwr ew]
    exact hc'.1.trans_le h1
  · intro hck
    obtain ⟨C, ⟨hC0, hCc⟩, w, hw, ew, hmax⟩ := h.exists_blend_exit hO hG h0 hr hrρ hd (Icc 0 c)
      isClosed_Icc (left_mem_Icc.2 hc)
    rcases hw.eq_or_lt with hwr | hlt
    · rcases hC0.eq_or_lt with hC | hC
      · obtain ⟨m, hm, hA, hE⟩ := h.blend_sub_lipschitz hO hG p hs
        have h1 := hE w 0 (hwr ▸ hrρ) (by simp [(h.pos p).le])
        rw [blend_zero h0, map_zero, sub_self, sub_zero, sub_zero, ew, ← hC, zero_smul,
          zero_sub, norm_neg, hwr] at h1
        nlinarith [hA w]
      · linarith [key C w hC hwr ew]
    · rcases hCc.eq_or_lt with rfl | hCc
      · exact ⟨w, mem_ball_zero_iff.2 hlt, ew⟩
      · obtain ⟨c', hc', v'', hv'', e''⟩ :=
          h.exists_gt_of_norm_lt hO hG hs hrρ hlt ew hCc
        linarith [hc'.1, hmax c' ⟨hC0.trans hc'.1.le, hc'.2.le⟩ v'' hv''.le e'']

omit hs in
/-- **The directions of the blend are a bijection of each sphere with the unit sphere.** -/
theorem existsUnique_straight :
    ∃! v, ‖v‖ = r ∧ ‖straight G ρ (p, v)‖⁻¹ • straight G ρ (p, v) = d := by
  obtain ⟨v, ⟨hv, c, hc, e⟩, huniq⟩ := h.existsUnique_blend_ray hO hG h0
    (straightWeight_mem ρ (p, r • d)) hr hrρ hd
  have hw : ∀ v, ‖v‖ = r → straightWeight ρ (p, v) = straightWeight ρ (p, r • d) := fun v hv => by
    simp only [straightWeight, hv, norm_smul, hd, mul_one, Real.norm_of_nonneg hr.le]
  refine ⟨v, ⟨hv, ?_⟩, fun v' ⟨hv', e'⟩ => huniq v' ⟨hv', ?_⟩⟩
  · rw [straight_eq_blend, hw v hv, e, norm_smul, hd, mul_one, Real.norm_of_nonneg hc.le,
      inv_smul_smul₀ hc.ne']
  · rw [straight_eq_blend, hw v' hv'] at e'
    set u := blend G p (straightWeight ρ (p, r • d)) v'
    have hu : u ≠ 0 := fun h' => by simp [h'] at e'; simp [← e'] at hd
    exact ⟨‖u‖, norm_pos_iff.2 hu, by rw [← e', smul_inv_smul₀ (norm_ne_zero_iff.2 hu)]⟩

omit hs hr hrρ hd in
/-- The rim of the image of the ball depends continuously on the direction. -/
theorem exists_continuous_rim (p : P) : ∃ k : E4 → ℝ, ContinuousOn k (sphere 0 1) ∧
    (∀ d, ‖d‖ = 1 → 0 < k d ∧ k d < 1 / 4 ∧
      ∀ c, 0 ≤ c → (c • d ∈ (fun v => G (p, v)) '' ball 0 (ρ p) ↔ c < k d)) ∧
    ∀ v, ‖v‖ = ρ p → k (‖G (p, v)‖⁻¹ • G (p, v)) = ‖G (p, v)‖ := by
  classical
  have hG1 : blend G p 1 = fun v => G (p, v) := funext fun v => blend_one G p v
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hne : ∀ v, ‖v‖ = ρ p → G (p, v) ≠ 0 := fun v hv e => by
    obtain ⟨m, hm, hA, hE⟩ := h.blend_sub_lipschitz hO hG p hone
    have h1 := hE v 0 hv.le (by simp [(h.pos p).le])
    simp only [blend_one, e, h0, map_zero, sub_self, sub_zero, zero_sub, norm_neg, hv] at h1
    nlinarith [hA v, h.pos p]
  let f : sphere (0 : E4) (ρ p) → sphere (0 : E4) 1 := fun v =>
    ⟨‖G (p, v)‖⁻¹ • G (p, v), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne v (mem_sphere_zero_iff_norm.1 v.2)))])⟩
  have hfc : Continuous f := by
    have hc : Continuous fun v : sphere (0 : E4) (ρ p) => G (p, v) := by
      refine ((h.continuousOn_blend hO hG p 1).mono sphere_subset_closedBall).domRestrict.congr
        fun v => ?_
      exact blend_one G p v
    exact ((hc.norm.inv₀ fun v => norm_ne_zero_iff.2
      (hne v (mem_sphere_zero_iff_norm.1 v.2))).smul hc).subtype_mk _
  have hbij : Bijective f := (bijective_iff_existsUnique f).2 fun d => by
    obtain ⟨v, ⟨hv, c, hc, e⟩, huniq⟩ := h.existsUnique_blend_ray hO hG h0 hone (h.pos p) le_rfl
      (mem_sphere_zero_iff_norm.1 d.2)
    rw [blend_one] at e
    refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, Subtype.ext ?_, fun w hw => Subtype.ext ?_⟩
    · show ‖G (p, v)‖⁻¹ • G (p, v) = d
      rw [e, norm_smul, mem_sphere_zero_iff_norm.1 d.2, mul_one, Real.norm_of_nonneg hc.le,
        inv_smul_smul₀ hc.ne']
    · refine huniq w ⟨mem_sphere_zero_iff_norm.1 w.2, ‖G (p, (w : E4))‖,
        norm_pos_iff.2 (hne w (mem_sphere_zero_iff_norm.1 w.2)), ?_⟩
      rw [← hw, blend_one, smul_inv_smul₀ (norm_ne_zero_iff.2
        (hne w (mem_sphere_zero_iff_norm.1 w.2)))]
  let e := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  set k : E4 → ℝ := fun d => if hd : d ∈ sphere (0 : E4) 1 then ‖G (p, e.symm ⟨d, hd⟩)‖ else 0
  refine ⟨k, continuousOn_iff_continuous_domRestrict.2 ?_, fun d hd => ?_, fun v hv => ?_⟩
  · refine Continuous.congr ?_ fun d => (dif_pos d.2).symm
    exact (((h.continuousOn_blend hO hG p 1).congr fun v _ =>
      (blend_one G p v).symm).comp_continuous
      (continuous_subtype_val.comp e.symm.continuous)
      fun d => sphere_subset_closedBall (e.symm d).2).norm
  · have hds : d ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 hd
    set w := e.symm ⟨d, hds⟩
    have hw : ‖(w : E4)‖ = ρ p := mem_sphere_zero_iff_norm.1 w.2
    have hwd : ‖G (p, (w : E4))‖⁻¹ • G (p, (w : E4)) = d :=
      congrArg Subtype.val (e.apply_symm_apply ⟨d, hds⟩)
    have hk : k d = ‖G (p, (w : E4))‖ := dif_pos hds
    have hpos : 0 < k d := hk ▸ norm_pos_iff.2 (hne w hw)
    refine ⟨hpos, hk ▸ (h.small p w hw.le).1, fun c hc => ?_⟩
    rw [← hG1]
    exact h.blend_ray_mem_iff hO hG h0 hone (h.pos p) le_rfl hd hw hpos
      (by rw [blend_one, hk, ← hwd, smul_inv_smul₀ (norm_ne_zero_iff.2 (hne w hw))]) hc
  · set v' : sphere (0 : E4) (ρ p) := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    have hsym : e.symm (f v') = v' := e.symm_apply_apply v'
    have hk : k (f v' : E4) = ‖G (p, (e.symm ⟨(f v' : E4), (f v').2⟩ : E4))‖ := dif_pos (f v').2
    rw [Subtype.coe_eta, hsym] at hk
    exact hk

end IsStraightRadius

end Lasagna.GlTwo

end
