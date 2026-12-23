/-
The lines near a chord between two sheets of a family of cones.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineCoordinates

/-!
# The lines near a chord between two sheets

Coordinates for the directions near a chord, in which the difference of the support functions of the
sheets is `k x ± s ^ 2 / 2`, give coordinates for the lines near the chord.

## Main definitions

* `KnotContact.sheetLines`: the lines.

## Main results

* `KnotContact.IsFoldChart.eventually_mem_iff`: the cones in the coordinates.
* `KnotContact.IsFoldChart.eventually_forall_mem_region`: the lines contain all points near the
  chord.
* `KnotContact.IsFoldChart.eventually_exists_relDist_lt`: these points are near the chord.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open Compactness (relDist)

variable {L : ℝ → Set Phase} {t₀ b ρ ϱ : ℝ} {x : Phase} {q q' : ℝ × Space → Space} {τ : ℝ → ℝ}
  {E : ℝ × ℝ × ℝ → Space} {R : ℝ × ℝ → ℝ} {k : ℝ → ℝ → ℝ} {ε r δ : ℝ}

/-- The distance of the points on two lines. -/
private theorem relDist_le {x : Phase} (hx : ‖x.2‖ = 1) {t : ℝ} (ht : 0 < t) (B D : Space)
    (z z' : ℝ) : relDist (B + z • D, t • D) (scaleFibre t (reebFlow z' x)) ≤
      ‖B - x.1‖ + (|z| + 1) * ‖D - x.2‖ + |z - z'| := by
  have h1 : B + z • D - (x.1 + z' • x.2) = B - x.1 + z • (D - x.2) + (z - z') • x.2 := by module
  have h2 : ‖t • x.2‖⁻¹ * ‖t • D - t • x.2‖ = ‖D - x.2‖ := by
    rw [← smul_sub, norm_smul, norm_smul, hx, mul_one,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 ht.ne')]
  have h3 := norm_add₃_le (a := B - x.1) (b := z • (D - x.2)) (c := (z - z') • x.2)
  rw [norm_smul, norm_smul, hx, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  change ‖B + z • D - (x.1 + z' • x.2)‖ + ‖t • x.2‖⁻¹ * ‖t • D - t • x.2‖ ≤ _
  rw [h1, h2]
  linarith

/-- The lines with the directions `E`, through the points `q` of a sheet. -/
def sheetLines (q : ℝ × Space → Space) (τ : ℝ → ℝ) (E : ℝ × ℝ × ℝ → Space) (R : ℝ × ℝ → ℝ) :
    ℝ → LineFamily :=
  directedLines E (fun y => q (τ y.1, E y)) R

namespace IsFoldChart

variable (h : IsFoldChart t₀ ρ ϱ x q q' τ E R k ε r δ)
include h

theorem zero_mem : (0 : ℝ) ∈ Ioo (-δ) δ :=
  ⟨neg_lt_zero.2 h.pos, h.pos⟩

theorem continuousAt_time : ContinuousAt τ 0 :=
  (h.contDiffOn_time.contDiffAt (isOpen_Ioo.mem_nhds h.zero_mem)).continuousAt

theorem base_zero (hq : IsSheet L t₀ x ρ q) : (sheetLines q τ E R 0).base 0 = x.1 := by
  have h1 : (sheetLines q τ E R 0).base 0 =
    q (τ 0, E 0) + (directionProducts E 0).inverse (0, R 0 * 0, 0) := rfl
  rw [h1, mul_zero, h.time_zero, h.apply_zero, hq.apply_eq, ← Prod.zero_eq_mk, ← Prod.zero_eq_mk,
    map_zero, add_zero]

theorem direction_zero : (sheetLines q τ E R 0).direction 0 = x.2 :=
  h.apply_zero

theorem point_zero (hq : IsSheet L t₀ x ρ q) (z : ℝ) :
    (sheetLines q τ E R 0).point 0 z 1 = reebFlow z x := by
  rw [LineFamily.point, h.base_zero hq, h.direction_zero, one_smul]
  rfl

/-- The lines near the line of the chord. -/
theorem continuousAt_lines : ContinuousAt (fun y : ℝ × ℂ × ℂ =>
    ((sheetLines q τ E R y.1).base y.2, (sheetLines q τ E R y.1).direction y.2)) 0 :=
  (h.isDirected.contDiffOn_lines.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
    ⟨h.zero_mem, mem_ball_self h.radius_pos⟩)).continuousAt

/-- The points near the chord. -/
theorem tendsto_point (hq : IsSheet L t₀ x ρ q) (z : ℝ) : Tendsto (fun y : (ℝ × ℂ × ℂ) × ℝ =>
    (sheetLines q τ E R y.1.1).point y.1.2 y.2 1) (𝓝 (0, z)) (𝓝 (reebFlow z x)) := by
  have h1 : ContinuousAt (fun y : (ℝ × ℂ × ℂ) × ℝ => ((sheetLines q τ E R y.1.1).base y.1.2,
      (sheetLines q τ E R y.1.1).direction y.1.2)) (0, z) :=
    ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ × ℂ × ℂ), z)) h.continuousAt_lines
      continuousAt_fst
  have h2 := (h1.fst.add (continuousAt_snd.smul h1.snd)).prodMk (h1.snd.const_smul (1 : ℝ))
  exact h.point_zero hq z ▸ h2.tendsto

theorem eventually_mem : ∀ᶠ y : ℝ × ℂ × ℂ in 𝓝 0, y.1 ∈ Ioo (-δ) δ ∧ y.2 ∈ ball 0 r :=
  (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h.zero_mem, mem_ball_self h.radius_pos⟩

/-- The points of the lines over a direction. -/
theorem point_eq_iff {a z : ℝ} (ha : a ∈ Ioo (-δ) δ) {ζ : ℂ × ℂ} (hζ : ζ ∈ ball 0 r)
    (p : ℝ × Space → Space) : ((sheetLines q τ E R a).point ζ z 1).1 =
      p (τ a, ((sheetLines q τ E R a).point ζ z 1).2) ↔
        directionProducts E (a, ζ.1.re, ζ.2.re)
          (p (τ a, E (a, ζ.1.re, ζ.2.re)) - q (τ a, E (a, ζ.1.re, ζ.2.re))) =
            (z, R (a, ζ.1.re) * ζ.1.im, ζ.2.im) := by
  have h1 : ((sheetLines q τ E R a).point ζ z 1).2 = E (a, ζ.1.re, ζ.2.re) := one_smul ℝ _
  rw [h1]
  exact h.isDirected.base_add_smul_eq_iff ha hζ

/-- The cones near the beginning of the chord. -/
theorem eventually_mem_iff_start (hq : IsSheet L t₀ x ρ q) (hx : ‖x.2‖ = 1) {z : ℝ} (hz : |z| < ρ) :
    ∀ᶠ y : (ℝ × ℂ × ℂ) × ℝ in 𝓝 (0, z),
      (sheetLines q τ E R y.1.1).point y.1.2 y.2 1 ∈ L (τ y.1.1) ↔
        y.1.2.1.im = 0 ∧ y.1.2.2.im = 0 ∧ y.2 = 0 := by
  have h1 : reebFlow z x ∈ ball x ρ := by
    simpa [reebFlow, dist_eq_norm, Prod.norm_def, norm_smul, hx, hq.pos] using hz
  filter_upwards [(h.tendsto_point hq z).eventually (isOpen_ball.mem_nhds h1),
    continuousAt_fst.eventually h.eventually_mem] with y h2 ⟨h3, h4⟩
  rw [hq.mem_iff _ (h.time_mem _ h3) _ h2, h.point_eq_iff h3 h4, sub_self, map_zero, eq_comm]
  simp only [Prod.mk_eq_zero, mul_eq_zero,
    (h.isDirected.density_pos _ h3 _ (IsDirected.re_mem h4)).ne', false_or]
  tauto

/-- The cones near the end of the chord. -/
theorem eventually_mem_iff_finish (hq : IsSheet L t₀ x ρ q) (hq' : IsSheet L t₀ (reebFlow b x) ρ q')
    (hx : ‖x.2‖ = 1) {z : ℝ} (hz : |z - b| < ρ) :
    ∀ᶠ y : (ℝ × ℂ × ℂ) × ℝ in 𝓝 (0, z),
      (sheetLines q τ E R y.1.1).point y.1.2 y.2 1 ∈ L (τ y.1.1) ↔
        y.1.2.1.im = arcHeight ϱ y.1.1 y.1.2.1.re ∧ y.1.2.2.im = ε * y.1.2.2.re ∧
          y.2 = k y.1.1 y.1.2.1.re + ε * y.1.2.2.re ^ 2 / 2 := by
  have h1 : reebFlow z x ∈ ball (reebFlow b x) ρ := by
    simpa [reebFlow, dist_eq_norm, Prod.norm_def, ← sub_smul, norm_smul, hx, hq.pos] using hz
  filter_upwards [(h.tendsto_point hq z).eventually (isOpen_ball.mem_nhds h1),
    continuousAt_fst.eventually h.eventually_mem] with y h2 ⟨h3, h4⟩
  rw [hq'.mem_iff _ (h.time_mem _ h3) _ h2, h.point_eq_iff h3 h4,
    h.products_sub _ h3 _ (IsDirected.mem_ball h4), Prod.mk.injEq, Prod.mk.injEq,
    mul_right_inj' (h.isDirected.density_pos _ h3 _ (IsDirected.re_mem h4)).ne']
  tauto

/-- The lengths of the chords. -/
theorem tendsto_length (hq : IsSheet L t₀ x ρ q) (hq' : IsSheet L t₀ (reebFlow b x) ρ q')
    (hx : ‖x.2‖ = 1) :
    Tendsto (fun y : ℝ × ℝ × ℝ => k y.1 y.2.1 + ε * y.2.2 ^ 2 / 2) (𝓝 0) (𝓝 b) := by
  have h0 : Ioo (-δ) δ ×ˢ ball 0 r ∈ 𝓝 (0 : ℝ × ℝ × ℝ) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h.zero_mem, mem_ball_self h.radius_pos⟩
  have h1 : ContinuousAt E 0 := (h.isDirected.contDiffOn.contDiffAt h0).continuousAt
  have h2 : ContinuousAt (fun y : ℝ × ℝ × ℝ => τ y.1) 0 :=
    ContinuousAt.comp (f := Prod.fst) (x := (0 : ℝ × ℝ × ℝ)) h.continuousAt_time continuousAt_fst
  have h3 : ∀ {x' : Phase} {p : ℝ × Space → Space}, IsSheet L t₀ x' ρ p → x'.2 = x.2 →
      Tendsto (fun y => p (τ y.1, E y)) (𝓝 0) (𝓝 x'.1) := fun {x' p} hp hx' => by
    have h4 := (hp.contDiffAt (mem_ball_self hp.pos) (mem_ball_self hp.pos)).continuousAt.tendsto
    rw [hp.apply_eq] at h4
    refine h4.comp ?_
    have h5 := (h2.prodMk h1).tendsto
    rwa [h.apply_zero, Prod.fst_zero, h.time_zero, ← hx'] at h5
  have h4 := (h.apply_zero ▸ h1.tendsto).inner (𝕜 := ℝ) ((h3 hq' rfl).sub (h3 hq rfl))
  have h5 : ⟪x.2, (reebFlow b x).1 - x.1⟫ = b := by
    simp [reebFlow, inner_smul_right, hx]
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [h0] with y hy
  have h6 := congrArg Prod.fst (h.products_sub y.1 hy.1 y.2 hy.2)
  rw [directionProducts, innerProducts_apply] at h6
  exact h6

/-- The cones near the chord. -/
theorem eventually_mem_iff (hb : 0 < b) (hq : IsSheet L t₀ x ρ q)
    (hq' : IsSheet L t₀ (reebFlow b x) ρ q') (hx : ‖x.2‖ = 1)
    (hclosed : ∀ y ∈ closure {y : ℝ × Phase | y.2 ∈ L y.1}, y.2.2 ≠ 0 → y.2 ∈ L y.1)
    (hlines : ∀ z ∈ Ioo 0 b, reebFlow z x ∉ L t₀) :
    ∀ᶠ y : ℝ × ℂ × ℂ in 𝓝 0, ∀ z ∈ Icc (-(ρ / 2)) (b + ρ / 2),
      (sheetLines q τ E R y.1).point y.2 z 1 ∈ L (τ y.1) ↔ y.2.1.im = 0 ∧ y.2.2.im = 0 ∧ z = 0 ∨
        y.2.1.im = arcHeight ϱ y.1 y.2.1.re ∧ y.2.2.im = ε * y.2.2.re ∧
          z = k y.1 y.2.1.re + ε * y.2.2.re ^ 2 / 2 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
  have hρ := hq.pos
  have h1 : z ≠ 0 → ∀ᶠ y : (ℝ × ℂ × ℂ) × ℝ in 𝓝 (0, z), y.2 ≠ 0 := fun h0 =>
    continuousAt_snd.eventually_ne h0
  have h2 : z ≠ b → ∀ᶠ y : (ℝ × ℂ × ℂ) × ℝ in 𝓝 (0, z),
      y.2 ≠ k y.1.1 y.1.2.1.re + ε * y.1.2.2.re ^ 2 / 2 := fun h0 => by
    have h3 : Tendsto (fun y : (ℝ × ℂ × ℂ) × ℝ => (y.1.1, y.1.2.1.re, y.1.2.2.re)) (𝓝 (0, z))
        (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ rfl
    have h4 : Tendsto Prod.snd (𝓝 ((0 : ℝ × ℂ × ℂ), z)) (𝓝 z) := continuousAt_snd
    exact ((h4.sub ((h.tendsto_length hq hq' hx).comp h3)).eventually_ne (sub_ne_zero.2 h0)).mono
      fun y hy => sub_ne_zero.1 hy
  rcases le_or_gt z 0 with h0 | h0
  · have h3 : |z| < ρ := by
      rw [abs_of_nonpos h0]
      linarith [hz.1]
    filter_upwards [h.eventually_mem_iff_start hq hx h3, h2 (h0.trans_lt hb).ne] with y h4 h5
    rw [h4]
    tauto
  rcases lt_or_ge z b with h0' | h0'
  · have h3 : Tendsto (fun y : (ℝ × ℂ × ℂ) × ℝ => τ y.1.1) (𝓝 (0, z)) (𝓝 t₀) := by
      have h4 := h.continuousAt_time.tendsto
      rw [h.time_zero] at h4
      exact h4.comp (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have h4 : (closure {y : ℝ × Phase | y.2 ∈ L y.1})ᶜ ∈ 𝓝 (t₀, reebFlow z x) := by
      refine isClosed_closure.isOpen_compl.mem_nhds fun h4 => hlines z ⟨h0, h0'⟩ (hclosed _ h4 ?_)
      exact norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
    filter_upwards [(h3.prodMk_nhds (h.tendsto_point hq z)).eventually h4, h1 h0.ne', h2 h0'.ne]
      with y h5 h6 h7
    exact iff_of_false (fun h => h5 (subset_closure h)) (by tauto)
  · have h3 : |z - b| < ρ := by
      rw [abs_of_nonneg (sub_nonneg.2 h0')]
      linarith [hz.2]
    filter_upwards [h.eventually_mem_iff_finish hq hq' hx h3, h1 h0.ne'] with y h4 h5
    rw [h4]
    tauto

/-- The lines contain all points near the chord. -/
theorem eventually_mem_region (hq : IsSheet L t₀ x ρ q) {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r)
    {z : ℝ} (hz : z ∈ Ioo (-r') (b + r')) : ∀ᶠ y : ℝ × Phase in 𝓝 (0, reebFlow z x),
      y.2 ∈ (sheetLines q τ E R y.1).region r' b := by
  let F (y : ℝ × LineFamily.Coordinates) : ℝ × Phase := (y.1, (sheetLines q τ E R y.1).place y.2)
  have h0 : ((0 : ℂ × ℂ), z, (1 : ℝ)) ∈ LineFamily.box r' b :=
    ⟨mem_ball_self hr', hz, mem_Ioi.2 one_pos⟩
  have hF0 : F (0, 0, z, 1) = (0, reebFlow z x) := Prod.ext rfl (h.point_zero hq z)
  have hl : ContDiffAt ℝ ∞ (fun y : ℝ × LineFamily.Coordinates => ((sheetLines q τ E R y.1).base
      y.2.1, (sheetLines q τ E R y.1).direction y.2.1)) (0, 0, z, 1) :=
    ContDiffAt.comp (f := fun y : ℝ × LineFamily.Coordinates => (y.1, y.2.1)) (0, 0, z, 1)
      (h.isDirected.contDiffOn_lines.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨h.zero_mem, mem_ball_self h.radius_pos⟩)) (contDiff_fst.prodMk contDiff_snd.fst).contDiffAt
  have hF : ContDiffAt ℝ ∞ F (0, 0, z, 1) :=
    contDiffAt_fst.prodMk ((hl.fst.add (contDiffAt_snd.snd.fst.smul hl.snd)).prodMk
      (contDiffAt_snd.snd.snd.smul hl.snd))
  have hd : DifferentiableAt ℝ F (0, 0, z, 1) := hF.differentiableAt (by simp)
  have h1 : (fderiv ℝ F (0, 0, z, 1)).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨α, w⟩ => ?_
    have hc : (sheetLines q τ E R 0).IsContact r' b :=
      (h.isDirected.mono le_rfl hrr).isContact h.zero_mem hr' b
    have h2 : DifferentiableAt ℝ (sheetLines q τ E R 0).place (0, z, 1) :=
      (hc.contDiffOn_place.contDiffAt
        (LineFamily.isOpen_box.mem_nhds h0)).differentiableAt (by simp)
    have h3 : ∀ c, fderiv ℝ F (0, 0, z, 1) (0, c) =
        (0, fderiv ℝ (sheetLines q τ E R 0).place (0, z, 1) c) := fun c =>
      (fderiv_zero_prod hd c).trans (DFunLike.congr_fun
        ((hasFDerivAt_const (0 : ℝ) _).prodMk h2.hasFDerivAt).fderiv c)
    have h4 : ∀ v, (fderiv ℝ F (0, 0, z, 1) v).1 = v.1 :=
      DFunLike.congr_fun (hd.hasFDerivAt.fst.unique hasFDerivAt_fst)
    refine ⟨(α, (fderiv ℝ (sheetLines q τ E R 0).place (0, z, 1)).inverse
      (w - (fderiv ℝ F (0, 0, z, 1) (α, 0)).2)), ?_⟩
    have h5 : ∀ c, fderiv ℝ F (0, 0, z, 1) (α, c) = fderiv ℝ F (0, 0, z, 1) (α, 0) +
        (0, fderiv ℝ (sheetLines q τ E R 0).place (0, z, 1) c) := fun c => by
      rw [← h3, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [ContinuousLinearMap.coe_coe, h5, (hc.isInvertible_fderiv_place h0).self_apply_inverse]
    exact Prod.ext (by simp [h4]) (by simp)
  have h2 := (hF.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj h1
  have h3 : {y : ℝ × LineFamily.Coordinates | y.2 ∈ LineFamily.box r' b} ∈
      𝓝 ((0 : ℝ), (0 : ℂ × ℂ), z, (1 : ℝ)) :=
    (LineFamily.isOpen_box.preimage continuous_snd).mem_nhds h0
  have h4 := h2 ▸ image_mem_map (m := F) h3
  rw [hF0] at h4
  filter_upwards [h4] with y hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact LineFamily.place_image_box ▸ mem_image_of_mem _ hy'

/-- The same for the whole chord. -/
theorem eventually_forall_mem_region (hq : IsSheet L t₀ x ρ q) {r' : ℝ} (hr' : 0 < r')
    (hrr : r' ≤ r) : ∀ᶠ y : ℝ × Phase in 𝓝 0, ∀ z ∈ Icc 0 b,
      reebFlow z x + y.2 ∈ (sheetLines q τ E R y.1).region r' b := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun z hz => ?_
  have h1 : Tendsto (fun y : (ℝ × Phase) × ℝ => (y.1.1, reebFlow y.2 x + y.1.2)) (𝓝 (0, z))
      (𝓝 (0, reebFlow z x)) :=
    Continuous.tendsto' (by unfold reebFlow; fun_prop) _ _ (by simp)
  exact h1.eventually (h.eventually_mem_region hq hr' hrr
    ⟨(neg_lt_zero.2 hr').trans_le hz.1, hz.2.trans_lt (lt_add_of_pos_right b hr')⟩)

/-- The derivative of the lengths of the chords is small. -/
theorem eventually_abs_lt : ∀ᶠ y : ℝ × ℝ in 𝓝 0, |R y * arcHeight ϱ y.1 y.2| < 1 / 8 := by
  have h1 : ContinuousAt R 0 := (h.isDirected.contDiffOn_density.contDiffAt
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h.zero_mem, neg_lt_zero.2 h.radius_pos,
      h.radius_pos⟩)).continuousAt
  have h2 : Continuous fun y : ℝ × ℝ => arcHeight ϱ y.1 y.2 := by
    unfold arcHeight
    fun_prop
  have h3 := (h1.mul h2.continuousAt).abs.tendsto
  refine h3.eventually_lt_const ?_
  simp [arcHeight]

/-- The point on the chord next to a point of a line near it. -/
theorem eventually_exists_relDist_lt (hq : IsSheet L t₀ x ρ q) (hx : ‖x.2‖ = 1) (hb : 0 < b) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ y : ℝ × ℂ × ℂ in 𝓝 0, ∀ z ∈ Ioo (-(η / 2)) (b + η / 2), ∀ t : ℝ, 0 < t →
      ∃ z' ∈ Icc 0 b, relDist ((sheetLines q τ E R y.1).point y.2 z t)
        (scaleFibre t (reebFlow z' x)) < η := by
  have h1 : ∀ᶠ y : ℝ × ℂ × ℂ in 𝓝 0, ‖(sheetLines q τ E R y.1).base y.2 - x.1‖ +
      (b + η + 1) * ‖(sheetLines q τ E R y.1).direction y.2 - x.2‖ < η / 2 := by
    refine (((h.continuousAt_lines.fst.sub continuousAt_const).norm.add
      ((h.continuousAt_lines.snd.sub continuousAt_const).norm.const_mul
        (b + η + 1))).tendsto).eventually_lt_const ?_
    simp [h.base_zero hq, h.direction_zero, hη]
  filter_upwards [h1] with y h1 z hz t ht
  refine ⟨max 0 (min z b), ⟨le_max_left _ _, max_le hb.le (min_le_right _ _)⟩, ?_⟩
  have h2 : |z - max 0 (min z b)| < η / 2 := by
    rcases le_total z 0 with h | h
    · rw [min_eq_left (h.trans hb.le), max_eq_left h, sub_zero, abs_of_nonpos h]
      linarith [hz.1]
    rcases le_total z b with h' | h'
    · simpa [h, h'] using hη
    · rw [min_eq_right h', max_eq_right hb.le, abs_of_nonneg (sub_nonneg.2 h')]
      linarith [hz.2]
  have h3 : |z| ≤ b + η := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine (relDist_le hx ht _ _ z _).trans_lt ?_
  nlinarith [norm_nonneg ((sheetLines q τ E R y.1).direction y.2 - x.2)]

end IsFoldChart

end KnotContact

end
