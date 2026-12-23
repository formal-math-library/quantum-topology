import Canon.Lemmas.Geometry.Manifold.SmoothArc.Line
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Vertical arcs in a strip

The strip `ℝ × [0, 1]` is a surface whose boundary consists of the two lines at heights `0` and
`1`. A vertical line of the strip is a smooth curve which ends on the boundary at its two ends and
passes through each of its other points.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

namespace Strip

/-- The height function of the strip is smooth. -/
theorem contMDiff_height : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

/-- The vertical arc `t ↦ (a, c * t + s)` of the strip, with the height cut to `[0, 1]`. -/
noncomputable def vArc (a s c : ℝ) (t : ℝ) : ℝ × Icc (0 : ℝ) 1 :=
  (a, projIcc 0 1 zero_le_one (c * t + s))

/-- A vertical arc of the strip is a smooth embedded arc on every set of parameters with unique
derivatives along which its height stays in `[0, 1]`. -/
theorem isSmoothArcOn_vArc {a s c : ℝ} (hc : c ≠ 0) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hmaps : ∀ t ∈ J, c * t + s ∈ Icc (0 : ℝ) 1) :
    IsSmoothArcOn (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (vArc a s c) J := by
  refine IsSmoothArcOn.of_comp (b := s) hJ ?_ contMDiff_height hc fun t ht => ?_
  · exact contMDiffOn_const.prodMk
      (contMDiffOn_projIcc.comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn hmaps)
  · simp [vArc, projIcc_of_mem _ (hmaps t ht)]

/-- A vertical line of the strip is a smooth curve near its point at height `s`, with local form
`J`, as soon as an affine map `t ↦ c * t + s` sends `J` onto the heights lying in some open set. -/
theorem isCurveAt_vline {a s c : ℝ} (hc : c ≠ 0) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hs : s ∈ Icc (0 : ℝ) 1) {W : Set ℝ} (hW : IsOpen W)
    (himg : (fun t : ℝ => c * t + s) '' J = Icc 0 1 ∩ W) :
    IsCurveAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) (a, ⟨s, hs⟩)
      J := by
  have hmaps : ∀ t ∈ J, c * t + s ∈ Icc (0 : ℝ) 1 := fun t ht =>
    (himg ▸ mem_image_of_mem (fun t : ℝ => c * t + s) ht : c * t + s ∈ Icc (0 : ℝ) 1 ∩ W).1
  refine ⟨(fun p : ℝ × Icc (0 : ℝ) 1 => (p.2 : ℝ)) ⁻¹' W, hW.preimage contMDiff_height.continuous,
    vArc a s c, ?_, isSmoothArcOn_vArc hc hJ hmaps, ?_⟩
  · simp [vArc, projIcc_of_mem _ hs]
  · ext q
    constructor
    · rintro ⟨⟨hq1, -⟩, hqW⟩
      have hq : (q.2 : ℝ) ∈ (fun t : ℝ => c * t + s) '' J := himg ▸ ⟨q.2.2, hqW⟩
      obtain ⟨t, ht, hts⟩ := hq
      have hts' : c * t + s = q.2 := hts
      refine ⟨t, ht, Prod.ext hq1.symm ?_⟩
      change projIcc 0 1 zero_le_one (c * t + s) = q.2
      rw [hts', projIcc_val]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨rfl, mem_univ _⟩, ?_⟩
      change ((projIcc 0 1 zero_le_one (c * t + s) : Icc (0 : ℝ) 1) : ℝ) ∈ W
      rw [projIcc_of_mem _ (hmaps t ht)]
      exact (himg ▸ mem_image_of_mem (fun t : ℝ => c * t + s) ht : c * t + s ∈ Icc (0 : ℝ) 1 ∩ W).2

/-- The image of the half-open unit interval under a decreasing affine map. -/
theorem image_affine_Ico_of_neg {c : ℝ} (hc : c < 0) (v : ℝ) :
    (fun t : ℝ => c * t + v) '' Ico 0 1 = Ioc (c + v) v := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(y - v) / c, ⟨div_nonneg_of_nonpos (by linarith) hc.le, ?_⟩, ?_⟩
    · rw [div_lt_one_of_neg hc]
      linarith
    · change c * ((y - v) / c) + v = y
      rw [mul_div_cancel₀ _ hc.ne]
      ring

/-- The boundary of the strip consists of the points at heights `0` and `1`. -/
theorem mem_boundary_iff (x : ℝ × Icc (0 : ℝ) 1) :
    x ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (0 : ℝ) 1) ↔ (x.2 : ℝ) = 0 ∨ (x.2 : ℝ) = 1 := by
  rw [boundary_product]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (h | h)
    · exact ⟨mem_univ _, Or.inl (Subtype.ext h)⟩
    · exact ⟨mem_univ _, Or.inr (Subtype.ext h)⟩

/-- Near each of its points off the boundary of the strip, a vertical line is a smooth curve
through the point. -/
theorem isCurveAt_vline_of_notMem_boundary (a : ℝ) (x : ℝ × Icc (0 : ℝ) 1)
    (hx : x ∈ ({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1)))
    (hxb : x ∉ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (0 : ℝ) 1)) :
    IsCurveAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) x
      (Ioo (-1) 1) := by
  rw [mem_boundary_iff, not_or] at hxb
  obtain ⟨x1, ⟨s, hs⟩⟩ := x
  have hx1 : x1 = a := hx.1
  subst hx1
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hxb.1)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 hxb.2
  have hc : 0 < min s (1 - s) := lt_min hs0 (by linarith)
  have h1 := min_le_left s (1 - s)
  have h2 := min_le_right s (1 - s)
  refine isCurveAt_vline hc.ne' (uniqueDiffOn_Ioo _ _) hs
    (W := Ioo (s - min s (1 - s)) (s + min s (1 - s))) isOpen_Ioo ?_
  rw [image_affine_Ioo hc]
  ext y
  constructor
  · rintro ⟨hy1, hy2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨-, hy1, hy2⟩
    exact ⟨by linarith, by linarith⟩

/-- Near each of its points on the boundary of the strip, a vertical line is a smooth curve
ending at the point. -/
theorem isCurveAt_vline_of_mem_boundary (a : ℝ) (x : ℝ × Icc (0 : ℝ) 1)
    (hx : x ∈ ({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1)))
    (hxb : x ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (0 : ℝ) 1)) :
    IsCurveAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) x
      (Ico 0 1) := by
  rw [mem_boundary_iff] at hxb
  obtain ⟨x1, ⟨s, hs⟩⟩ := x
  have hx1 : x1 = a := hx.1
  subst hx1
  rcases hxb with h | h
  · have h' : s = 0 := h
    subst h'
    refine isCurveAt_vline (c := 1 / 2) (by norm_num) (uniqueDiffOn_Ico _ _) hs
      (W := Iio (1 / 2)) isOpen_Iio ?_
    rw [image_affine_Ico (by norm_num : (0 : ℝ) < 1 / 2)]
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨by linarith, by linarith⟩, by simpa using hy2⟩
    · rintro ⟨⟨hy1, -⟩, hy2⟩
      exact ⟨by linarith, by simpa using hy2⟩
  · have h' : s = 1 := h
    subst h'
    refine isCurveAt_vline (c := -(1 / 2)) (by norm_num) (uniqueDiffOn_Ico _ _) hs
      (W := Ioi (1 / 2)) isOpen_Ioi ?_
    rw [image_affine_Ico_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨by linarith, hy2⟩, by simp only [mem_Ioi]; linarith⟩
    · rintro ⟨⟨-, hy2⟩, hy1⟩
      exact ⟨by simp only [mem_Ioi] at hy1; linarith, hy2⟩

/-- A set of points of the strip which all lie on one vertical line is not a smooth curve passing
through a point of it at height `0`. -/
theorem not_isCurveAt_Ioo_of_height_zero {a : ℝ} {S : Set (ℝ × Icc (0 : ℝ) 1)}
    (hS : S ⊆ ({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) {x : ℝ × Icc (0 : ℝ) 1}
    (hx : (x.2 : ℝ) = 0) : ¬ IsCurveAt (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) S x (Ioo (-1) 1) := by
  rintro ⟨U, -, γ, hγ0, hγ, hSU⟩
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfst : ∀ t ∈ Ioo (-1 : ℝ) 1, (γ t).1 = a := fun t ht =>
    (hS (hSU ▸ mem_image_of_mem γ ht : γ t ∈ S ∩ U).1).1
  have hcont : ContinuousOn (fun t => ((γ t).2 : ℝ)) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    contMDiff_height.continuous.comp_continuousOn (hγ.continuousOn.mono hsub)
  have hinj : InjOn (fun t => ((γ t).2 : ℝ)) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro t ht t' ht' h
    refine hγ.injOn (hsub ht) (hsub ht') (Prod.ext ?_ (Subtype.ext h))
    rw [hfst t (hsub ht), hfst t' (hsub ht')]
  have hm : (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hp : (1 / 2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have h0 : ((γ 0).2 : ℝ) = 0 := by rw [hγ0, hx]
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hcont hinj with hmono | hanti
  · have := hmono hm hz (by norm_num)
    simp only [h0] at this
    exact absurd (γ (-(1 / 2))).2.2.1 (not_le.2 this)
  · have := hanti hz hp (by norm_num)
    simp only [h0] at this
    exact absurd (γ (1 / 2)).2.2.1 (not_le.2 this)

/-- A vertical line of the strip meets the boundary in its two ends. -/
theorem vline_inter_boundary (a : ℝ) :
    (({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) ∩
      (𝓘(ℝ, ℝ).prod (𝓡∂ 1)).boundary (ℝ × Icc (0 : ℝ) 1) =
      {(a, ⟨0, le_rfl, zero_le_one⟩), (a, ⟨1, zero_le_one, le_rfl⟩)} := by
  ext x
  simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_boundary_iff,
    mem_insert_iff, Prod.ext_iff, Subtype.ext_iff]
  tauto

end Strip

end Manifold
