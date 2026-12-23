/-
The arcs of the diagram closed by the peripheral circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedRegions

/-!
# The arcs of the closed diagram

Off the crossings the curves of the closed diagram run along the arcs of a code of the bordered
diagram, shifted out of the disc at the puncture, along the collar between neighbouring rays, and
along the glued arcs on the side of the cap.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_codeArc`: an arc of the code.
* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_collarArc`: an arc of the collar.
* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_capArc`: an arc on the side of the cap.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle capSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle}

/-- The shift moves a ray along itself. -/
theorem shift_rayPoint {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) (q : Fin (4 * 1)) {r : ℝ}
    (hr : r ∈ Ioc 0 ρ) :
    Nice.shift H ρ (rayPoint H q r) = rayPoint H q (1 / 2 + r * ((ρ - 1 / 2) / ρ)) := by
  obtain ⟨hs, -, hval, -⟩ := rayPoint_spec H q (r := r) ⟨hr.1, hr.2.trans_lt hρ.2⟩
  rw [Nice.shift, if_pos hs, hval, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.1.le, rayPoint, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (Nice.shiftScale ρ r), Nice.mul_shiftScale hρ.1 hr]

variable (H) in
/-- From the ray of the end `endRay (-k)` the next one counterclockwise is that of the end
`endRay (1 - k)`. -/
theorem exists_gap (k : ZMod 4) : ∃ L > 0,
    Circle.exp (H.angle (endRay (-k)) + L) = Circle.exp (H.angle (endRay (1 - k))) ∧
      ∀ θ ∈ Ioo 0 L, ∀ q, Circle.exp (H.angle (endRay (-k)) + θ) ≠ Circle.exp (H.angle q) := by
  have h01 : H.angle 1 < H.angle 0 := H.angle_spec.1 (by decide)
  have h12 : H.angle 2 < H.angle 1 := H.angle_spec.1 (by decide)
  have h23 : H.angle 3 < H.angle 2 := H.angle_spec.1 (by decide)
  have h0 := (H.angle_spec.2 0).2
  have h3 := (H.angle_spec.2 3).1
  obtain ⟨p, p', L, hp, hp', hL, hexp, hbet⟩ : ∃ (p p' : Fin (4 * 1)) (L : ℝ),
      endRay (-k) = p ∧ endRay (1 - k) = p' ∧ 0 < L ∧
        Circle.exp (H.angle p + L) = Circle.exp (H.angle p') ∧
        ∀ θ ∈ Ioo 0 L, (H.angle 0 < H.angle p + θ ∧ H.angle p + θ < H.angle 3 + 2 * π) ∨
          (H.angle 1 < H.angle p + θ ∧ H.angle p + θ < H.angle 0) ∨
          (H.angle 2 < H.angle p + θ ∧ H.angle p + θ < H.angle 1) ∨
          (H.angle 3 < H.angle p + θ ∧ H.angle p + θ < H.angle 2) := by
    fin_cases k
    · exact ⟨0, 3, H.angle 3 + 2 * π - H.angle 0, rfl, rfl, by linarith,
        by rw [add_sub_cancel, Circle.exp_add, Circle.exp_two_pi, mul_one],
        fun θ hθ => .inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    · exact ⟨1, 0, H.angle 0 - H.angle 1, rfl, rfl, by linarith, by rw [add_sub_cancel],
        fun θ hθ => .inr (.inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)⟩
    · exact ⟨2, 1, H.angle 1 - H.angle 2, rfl, rfl, by linarith, by rw [add_sub_cancel],
        fun θ hθ => .inr (.inr (.inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))⟩
    · exact ⟨3, 2, H.angle 2 - H.angle 3, rfl, rfl, by linarith, by rw [add_sub_cancel],
        fun θ hθ => .inr (.inr (.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))⟩
  rw [hp, hp']
  refine ⟨L, hL, hexp, fun θ hθ q he => ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hq0 : H.angle q ≤ H.angle 0 := H.angle_spec.1.antitone (Fin.zero_le q)
  have hq3 : H.angle 3 ≤ H.angle q := H.angle_spec.1.antitone (Fin.le_last q)
  have hm0 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
    constructor <;> rcases hbet θ hθ with h | h | h | h <;> nlinarith [h.1, h.2, Real.pi_pos]
  obtain rfl : m = 0 := by
    have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hm0.1, by exact_mod_cast hm0.2⟩
    omega
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  rcases hbet θ hθ with h | h | h | h <;> rw [hm] at h <;> fin_cases q <;> simp at h <;> linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  [ConnectedSpace Y] {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {ε : ℝ} {w : Y}
  (h : IsClosing H ε ι w)
include h

/-- **An arc of the code** between crossings, or to the circle. -/
theorem IsClosing.exists_codeArc {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {m : ℕ}
    {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
    {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
    {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {v : H.Surface}
    (hcode : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c v)
    {d : Fin m × ZMod 4} (hd : d.1 ≠ p₀) :
    ∃ A : Set Y, IsPreconnected A ∧ A ⊆
        ((FarFloer.Based.Cells.cellPair (closedDiagram h)).union false ∪
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).union true) \
            (FarFloer.Based.Cells.cellPair (closedDiagram h)).crossings ∧
      (∃ᶠ x in 𝓝 (pt d.1), (∃ r ∈ Ioo (0 : ℝ) 1,
        x = ((c d.1).symm (r * Complex.I ^ d.2.val) : H.Surface)) ∧ closingMap ι x ∈ A) ∧
      ((edge d).1 ≠ p₀ → ∃ᶠ x in 𝓝 (pt (edge d).1), (∃ r ∈ Ioo (0 : ℝ) 1,
        x = ((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : H.Surface)) ∧
          closingMap ι x ∈ A) ∧
      ((edge d).1 = p₀ → ∃ η > 0, ∀ s ∈ Ioo (1 / 2 : ℝ) (1 / 2 + η),
        closingMap ι (rayPoint H (endRay (edge d).2) s) ∈ A) := by
  set Q := FarFloer.Based.Cells.cellPair (closedDiagram h)
  have hγ' := isLoopPairAt_iff.2 hγ
  have hZ : ∀ s, torusCircle.matching (frontEnd s) = torusCircle.matching (backEnd s) := by decide
  obtain ⟨hA, hB⟩ := curves_eq hγ' hZ hcode
  obtain ⟨-, -, F, hF, hF0, hF1, hin, ⟨ε₀, hε₀, hstart⟩, ⟨ε₁, hε₁, hend⟩, -⟩ :=
    hcode.2.2.2.2.2.1 d
  obtain ⟨-, hp₀, -, hr⟩ := hcode.1
  have hpu : pt p₀ = H.puncture := hp₀.trans (hγ 0).2.2.1
  set G : ℝ → H.Surface := fun s => F s 0
  have hG : ContinuousOn G (Icc 0 1) :=
    hF.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) fun s hs =>
      ⟨hs, left_mem_Icc.2 zero_le_one⟩
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, G s ≠ H.puncture := fun s hs e =>
    (hin s hs).2 ⟨p₀, hpu.trans e.symm⟩
  set S : ℝ → H.Surface := fun s => Nice.shift H (5 / 8) (G s)
  have hout : ∀ s ∈ Ioo (0 : ℝ) 1, S s ∉ H.endChart.symm '' closedBall 0 (1 / 3) := fun s hs hm =>
    Nice.shift_mem H sideRadius_mem (hne s hs)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hm)
  have hiff : ∀ s ∈ Ioo (0 : ℝ) 1, (S s ∈ H.alphaSet ↔ G s ∈ H.alphaSet) ∧
      (S s ∈ H.betaSet ↔ G s ∈ H.betaSet) := fun s hs =>
    ⟨Nice.shift_mem_iff H sideRadius_mem (alphaSet_radial H) (hne s hs),
      Nice.shift_mem_iff H sideRadius_mem (betaSet_radial H) (hne s hs)⟩
  have hcur : ∀ s ∈ Ioo (0 : ℝ) 1, S s ∈ H.alphaSet ∪ H.betaSet := fun s hs => by
    have hc := (hin s hs).1
    rw [hA, show (⋃ j, range (upperCircles H j)) = H.betaSet from hB] at hc
    exact hc.imp (hiff s hs).1.2 (hiff s hs).2.2
  have hsrc : ∀ s ∈ Ioo (0 : ℝ) 1, S s ∈ (closingMap ι).source := fun s hs =>
    h.mem_source (hout s hs) ((hcur s hs).imp_right .inl)
  set K : ℝ → Y := fun s => closingMap ι (S s)
  have hK : ContinuousOn K (Ioo 0 1) := (closingMap ι).continuousOn.comp
    ((Nice.continuousOn_shift H sideRadius_mem).comp (hG.mono Ioo_subset_Icc_self) hne) hsrc
  have hsub : K '' Ioo 0 1 ⊆ (Q.union false ∪ Q.union true) \ Q.crossings := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hcur s hs).imp (h.closingMap_mem_lower_iff (hsrc s hs) (hout s hs)).2
      fun hb => (h.closingMap_mem_upper_iff (hsrc s hs)).2 (.inl hb), fun hcr => ?_⟩
    have ha := (h.closingMap_mem_lower_iff (hsrc s hs) (hout s hs)).1 hcr.1
    rcases (h.closingMap_mem_upper_iff (hsrc s hs)).1 hcr.2 with hb | ⟨u, hu⟩
    · exact (hin s hs).2 ((hr _).2 (.inr (by
        rw [hA, show (⋃ j, range (upperCircles H j)) = H.betaSet from hB]
        exact ⟨(hiff s hs).1.1 ha, (hiff s hs).2.1 hb⟩)))
    · exact Nice.shift_mem H sideRadius_mem (hne s hs)
        ⟨_, mem_closedBall_zero_iff.2 (Nice.norm_half u).le, hu⟩
  have hmeet : ∀ (a : Fin m × ZMod 4), a.1 ≠ p₀ → ∀ (t₀ : ℝ) (l : Filter ℝ), l.NeBot →
      l ≤ 𝓝[Icc 0 1] t₀ → Ioo 0 1 ∈ l → t₀ ∈ Icc (0 : ℝ) 1 → G t₀ = pt a.1 →
      (∀ᶠ s in l, ∃ r ∈ Ioo (0 : ℝ) 1,
        G s = ((c a.1).symm (r * Complex.I ^ a.2.val) : H.Surface)) →
      ∃ᶠ x in 𝓝 (pt a.1), (∃ r ∈ Ioo (0 : ℝ) 1,
        x = ((c a.1).symm (r * Complex.I ^ a.2.val) : H.Surface)) ∧
          closingMap ι x ∈ K '' Ioo 0 1 := by
    intro a ha t₀ l hl hle hio ht₀ hG0 hgerm
    have hlim : Tendsto G l (𝓝 (pt a.1)) := hG0 ▸ (hG t₀ ht₀).mono_left hle
    have hoff : ∀ᶠ x in 𝓝 (pt a.1), x ∉ H.endChart.symm '' closedBall 0 (5 / 8) :=
      (Nice.isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds
        (notMem_disc H (h.pt_mem hγ hcode ha).2.1 (closedBall_subset_ball (by norm_num)))
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [hlim.eventually hoff, hgerm, hio] with s hso hsg hsi
    exact ⟨hsg, s, hsi, congrArg (closingMap ι) (Nice.shift_of_notMem H (by norm_num)
      fun hb => hso (image_mono ball_subset_closedBall hb))⟩
  refine ⟨K '' Ioo 0 1, isPreconnected_Ioo.image _ hK, hsub, ?_, fun hd' => ?_, fun hd' => ?_⟩
  · exact hmeet d hd 0 (𝓝[>] 0) inferInstance
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
      (Ioo_mem_nhdsGT one_pos) (left_mem_Icc.2 zero_le_one) hF0
      (eventually_of_mem (Ioo_mem_nhdsGT hε₀) hstart)
  · exact hmeet (edge d) hd' 1 (𝓝[<] 1) inferInstance
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
      (Ioo_mem_nhdsLT zero_lt_one) (right_mem_Icc.2 zero_le_one) hF1
      (eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) hend)
  set q := endRay (edge d).2
  obtain ⟨ρ, hρ, hρ1, -, hray, -⟩ := exists_rays hγ' hZ hcode
  have hG1 : G 1 = H.puncture := hF1.trans (hd' ▸ hpu)
  have hlim : Tendsto G (𝓝[<] 1) (𝓝 H.puncture) :=
    hG1 ▸ (hG 1 (right_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  set D : ℂ → H.Surface := fun z => ((c p₀).symm z : H.Surface)
  obtain ⟨-, hDi, hD0⟩ := CodeDomain.disc_spec hcode p₀
  have hnhds : D '' ball 0 ρ ∩ H.endChart.symm '' ball 0 (5 / 8) ∈ 𝓝 H.puncture := by
    refine inter_mem (IsOpen.mem_nhds ?_ ⟨0, mem_ball_self hρ, hD0.trans hpu⟩) ?_
    · rw [show D = fun z => Subtype.val ((c p₀).symm z) from rfl, ← image_image (g := Subtype.val)]
      exact isOpen_univ.isOpenMap_subtype_val _ ((c p₀).isOpen_image_symm_of_subset_target
        isOpen_ball ((hcode.2.2.1 p₀).1 ▸ ball_subset_ball hρ1))
    · exact (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball (by
        rw [H.endChart_spec.2.2.1]; exact ball_subset_ball (by norm_num))).mem_nhds
        (puncture_mem H (by norm_num))
  -- near the puncture the arc runs on the ray
  have hon : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ G s ∈ H.endChart.source ∧
      ‖H.endChart (G s)‖ ∈ Ioo (0 : ℝ) (5 / 8) ∧ G s = rayPoint H q ‖H.endChart (G s)‖ := by
    filter_upwards [hlim.eventually (eventually_mem_set.2 hnhds),
      eventually_of_mem (Ioo_mem_nhdsLT (by linarith : 1 - ε₁ < 1)) hend,
      Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s ⟨⟨z, hz, hzs⟩, hball⟩ ⟨r, hr', hrs⟩ hs
    rw [hd'] at hrs
    obtain rfl : z = (r : ℂ) * Complex.I ^ (edge d).2.val :=
      hDi (ball_subset_ball hρ1 hz) (CodeGluing.mul_I_pow_mem_ball hr' _) (hzs.trans hrs)
    obtain ⟨s', hs', hpt⟩ := hray (edge d).2 r
      ⟨hr'.1, by simpa [abs_of_pos hr'.1] using mem_ball_zero_iff.1 hz⟩
    have hGs : G s = rayPoint H q s' := hrs.trans hpt
    obtain ⟨hsrc', -, hval, -⟩ := rayPoint_spec H q hs'
    have hnorm : ‖H.endChart (G s)‖ = s' := by
      rw [hGs, hval, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs'.1.le]
    refine ⟨hs, hGs ▸ hsrc', ⟨hnorm.symm ▸ hs'.1, ?_⟩, hnorm.symm ▸ hGs⟩
    obtain ⟨x, hx, hxs⟩ := hball
    rw [← hxs, H.endChart.right_inv (mem_endChart_target H
      ((mem_ball_zero_iff.1 hx).trans (by norm_num)))]
    exact mem_ball_zero_iff.1 hx
  obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hon
  obtain ⟨s₁, hls₁, hs₁1⟩ := exists_between (show l < 1 from hl)
  set f : ℝ → ℝ := fun s => ‖H.endChart (G s)‖
  have hs₁ := hls ⟨hls₁, hs₁1⟩
  refine ⟨f s₁ / 5, div_pos hs₁.2.2.1.1 (by norm_num), fun s hs => ?_⟩
  have hfc : ContinuousOn f (Icc s₁ 1) := by
    refine (H.endChart.continuousOn.comp (hG.mono (Icc_subset_Icc_left hs₁.1.1.le))
      fun t ht => ?_).norm
    rcases ht.2.eq_or_lt with rfl | ht'
    · exact hG1.symm ▸ H.endChart_spec.1
    · exact (hls ⟨hls₁.trans_le ht.1, ht'⟩).2.1
  obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo' hs₁1.le hfc
    (show 5 * (s - 1 / 2) ∈ Ioo (f 1) (f s₁) by
      refine ⟨?_, by linarith [hs.2]⟩
      simp only [f, hG1, H.endChart_spec.2.1, norm_zero]
      linarith [hs.1])
  obtain ⟨hti, -, htr, hGt⟩ := hls ⟨hls₁.trans ht.1, ht.2⟩
  refine ⟨t, hti, congrArg (closingMap ι) ?_⟩
  show Nice.shift H (5 / 8) (G t) = _
  rw [hGt, shift_rayPoint sideRadius_mem q ⟨htr.1, htr.2.le⟩]
  simp only [f] at hft
  rw [hft]
  ring_nf

/-- **An arc of the collar** between the rays of neighbouring ends. -/
theorem IsClosing.exists_collarArc (k : ZMod 4) :
    ∃ A : Set Y, IsPreconnected A ∧ A ⊆
        ((FarFloer.Based.Cells.cellPair (closedDiagram h)).union false ∪
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).union true) \
            (FarFloer.Based.Cells.cellPair (closedDiagram h)).crossings ∧
      ∃ η > 0, ∀ t ∈ Ioo (0 : ℝ) η,
        closingMap ι (halfCircle H (Circle.exp (H.angle (endRay (1 - k)) - t))) ∈ A ∧
          closingMap ι (halfCircle H (Circle.exp (H.angle (endRay (-k)) + t))) ∈ A := by
  obtain ⟨L, hL, hLe, hgap⟩ := exists_gap H k
  set a := H.angle (endRay (-k))
  have hout : ∀ u, halfCircle H u ∉ H.endChart.symm '' closedBall 0 (1 / 3) := fun u hu =>
    (Nice.halfCircle_spec H u).2.2 (image_mono (closedBall_subset_ball (by norm_num)) hu)
  have hsrc : ∀ u, halfCircle H u ∈ (closingMap ι).source := fun u =>
    h.mem_source (hout u) (.inr (.inr (mem_range_self u)))
  refine ⟨(fun θ => closingMap ι (halfCircle H (Circle.exp (a + θ)))) '' Ioo 0 L,
    isPreconnected_Ioo.image _ ((closingMap ι).continuousOn.comp
      ((Nice.halfCircle_regular H 1).2.2.continuous.comp (continuous_const.add continuous_id)
        ).continuousOn fun θ _ => hsrc _), ?_, L, hL, fun t ht => ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨.inr ((h.closingMap_mem_upper_iff (hsrc _)).2 (.inr (mem_range_self _))), fun hcr => ?_⟩
    obtain ⟨q, hq⟩ := exists_rayPoint_half ((h.closingMap_mem_lower_iff (hsrc _) (hout _)).1 hcr.1)
    refine hgap θ hθ q (Subtype.ext ?_)
    have hval := (Nice.halfCircle_spec H (Circle.exp (a + θ))).2.1
    rw [hq, (rayPoint_spec H q (r := 1 / 2) ⟨by norm_num, by norm_num⟩).2.2.1,
      Circle.coe_exp] at hval
    rw [Circle.coe_exp, Circle.coe_exp]
    push_cast at hval ⊢
    linear_combination (-2 : ℂ) * hval
  · refine ⟨⟨L - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩, ⟨t, ht, rfl⟩⟩
    show closingMap ι (halfCircle H (Circle.exp (a + (L - t)))) = _
    rw [← add_sub_assoc, Circle.exp_sub, hLe, ← Circle.exp_sub]

/-- **An arc of the cap** between the two ends of a pair. -/
theorem IsClosing.exists_capArc (k : ZMod 4) :
    ∃ A : Set Y, IsPreconnected A ∧ A ⊆
        ((FarFloer.Based.Cells.cellPair (closedDiagram h)).union false ∪
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).union true) \
            (FarFloer.Based.Cells.cellPair (closedDiagram h)).crossings ∧
      ∃ η > 0, ∀ s ∈ Ioo (1 / 2 - η : ℝ) (1 / 2),
        closingMap ι (rayPoint H (endRay (1 - k)) s) ∈ A ∧
          closingMap ι (rayPoint H (endRay (3 - k)) s) ∈ A := by
  set q₁ := (endRay (1 - k)).rev with hq₁
  set q₂ := (endRay (3 - k)).rev with hq₂
  obtain ⟨hne, hi⟩ : q₁ ≠ q₂ ∧
      torusCircle.reverse.matching q₁ = torusCircle.reverse.matching q₂ := by
    rw [hq₁, hq₂]
    fin_cases k <;> exact ⟨by decide, rfl⟩
  set i := torusCircle.reverse.matching q₁ with hi'
  set C := range (cap.arc i) \ cap.endChart.symm '' ball 0 (1 / 2) with hC
  have hpre : IsPreconnected C := by
    have key : ∀ q, StrictMonoOn (rayParameter cap q) (Ioo 0 1) →
        IsPreconnected (range (cap.arc (torusCircle.reverse.matching q)) \
          cap.endChart.symm '' ball 0 (1 / 2)) := fun q hq => by
      rw [(arc_diff_disc cap hq (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩).2]
      exact isPreconnected_Icc.image _
        ((cap.arc_spec.1 _).1.continuous.comp Circle.exp.continuous).continuousOn
    rcases strictMono_or_strictAnti_rayParameter cap q₁ with hm | hm
    · exact key q₁ hm
    · rw [hC, hi]
      exact key q₂ ((rayParameter_opposite cap hi hne).2 hm)
  have hN : ∀ q, IsPreconnected ((fun r => neckPoint cap H q r) '' Ioc (1 / 8 : ℝ) (1 / 2)) :=
    fun q => isPreconnected_Ioc.image _
      ((continuousOn_neckAt cap H (contDiff_neckAngle cap H q).continuous).mono fun r hr =>
        ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hend : ∀ q, torusCircle.reverse.matching q = i →
      ((fun r => neckPoint cap H q r) '' Ioc (1 / 8 : ℝ) (1 / 2) ∩ left cap H '' C).Nonempty :=
    fun q hq => ⟨left cap H (rayPoint cap q (1 / 2)),
      ⟨1 / 2, ⟨by norm_num, le_rfl⟩, neckPoint_eq_left cap H q (by norm_num)⟩,
      mem_image_of_mem _ (by rw [hC, ← hq]; exact Gluing.rayPoint_half_mem cap q)⟩
  set N₁ := (fun r => neckPoint cap H q₁ r) '' Ioc (1 / 8 : ℝ) (1 / 2)
  set N₂ := (fun r => neckPoint cap H q₂ r) '' Ioc (1 / 8 : ℝ) (1 / 2)
  set S := N₁ ∪ left cap H '' C ∪ N₂
  have hS : IsPreconnected S := by
    obtain ⟨x, hx, hx'⟩ := hend q₁ rfl
    obtain ⟨y, hy, hy'⟩ := hend q₂ hi.symm
    exact ((hN q₁).union x hx hx' (hpre.image _ ((left cap H).continuousOn.mono fun z hz =>
      mem_piece cap H hz.2))).union y (.inr hy') hy (hN q₂)
  have hSs : S ⊆ capSide H ∩ circleSet (lowerCircle cap H) := by
    rintro g ((⟨r, hr, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨r, hr, rfl⟩)
    · exact ⟨Nice.neckAt_mem_capSide H _ ⟨hr.1, hr.2.trans_lt (by norm_num)⟩,
        neckPoint_mem_lower (H₁ := cap) (H₂ := H) q₁ ⟨hr.1.le, hr.2⟩⟩
    · exact ⟨Nice.left_outside_mem_capSide H hx.2,
        (left_mem_lower_iff cap H hx.2).2 (.inr (mem_iUnion.2 ⟨i, hx.1⟩))⟩
    · exact ⟨Nice.neckAt_mem_capSide H _ ⟨hr.1, hr.2.trans_lt (by norm_num)⟩,
        neckPoint_mem_lower (H₁ := cap) (H₂ := H) q₂ ⟨hr.1.le, hr.2⟩⟩
  have hsrc : S ⊆ ι.source := fun g hg => h.curves_subset (.inl (hSs hg).2)
  refine ⟨ι '' S, hS.image _ (ι.continuousOn.mono hsrc), ?_, 1 / 6, by norm_num, fun s hs => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨.inl (h.union_cellPair.1 ▸ ⟨g, (hSs hg).2, rfl⟩), fun hcr => ?_⟩
    have hu := hcr.2
    rw [h.union_cellPair.2] at hu
    obtain ⟨g', hg', he⟩ := hu
    rw [ι.injOn (h.curves_subset (.inr hg')) (hsrc hg) he] at hg'
    rcases hg' with ⟨x, hx, hxg⟩ | hc
    · exact (hSs hg).1 (.inl (hxg ▸
        right_mem_outer_of_notMem H (notMem_source_of_mem_betaSet H hx)))
    · exact (hSs hg).1 (.inr hc)
  have hr : 1 / (16 * s) ∈ Ioc (1 / 8 : ℝ) (3 / 16) := by
    constructor
    · rw [lt_div_iff₀ (by linarith [hs.1])]; linarith [hs.2]
    · rw [div_le_iff₀ (by linarith [hs.1])]; linarith [hs.1]
  have hinv : 1 / (16 * (1 / (16 * s))) = s := by field_simp [(by linarith [hs.1] : s ≠ 0)]
  have hray : ∀ q, closingMap ι (rayPoint H q s) = ι (neckPoint cap H q.rev (1 / (16 * s))) :=
    fun q => by
      rw [neckPoint_eq_right cap H q.rev ⟨by linarith [hr.1], hr.2⟩, Fin.rev_rev, hinv]
      rfl
  rw [hray, hray]
  exact ⟨mem_image_of_mem _ (.inl (.inl ⟨_, ⟨hr.1, hr.2.trans (by norm_num)⟩, rfl⟩)),
    mem_image_of_mem _ (.inr ⟨_, ⟨hr.1, hr.2.trans (by norm_num)⟩, rfl⟩)⟩

end FloerTheory.BorderedUniqueness.Extend

end
