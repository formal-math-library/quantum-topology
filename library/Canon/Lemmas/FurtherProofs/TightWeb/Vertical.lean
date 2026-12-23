import Canon.Lemmas.Port.Manifold.Chartwise.TubeCut
import Canon.Lemmas.FurtherProofs.TightWeb.Box

/-!
# Making a sphere vertical

A level sphere is made vertical over one regular level of a product of a disc and an interval,
where it is over finitely many circles.

## Main results

* `FurtherProofs.TightWeb.exists_circleBox`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Some level of a box off given levels is regular on a compact regular zero set. -/
theorem exists_regularLevel_notMem {Z U : Set N} {f : N → ℝ} (hZc : IsCompact Z) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hr : ∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hZ : Z = {x | x ∈ U ∧ f x = 0})
    {ι : OpenPartialHomeomorph (ℂ × ℝ) N} (hι : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι ι.source)
    (hι' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ι.symm ι.target) {T : Set ℝ} (hT : T.Finite) :
    ∃ a ∈ Ioo (-1 / 2 : ℝ) (1 / 2), a ∉ T ∧ ∀ p ∈ ι.source, ι p ∈ Z → p.2 = a →
      ∃ b : ℂ, fderiv ℝ (f ∘ ι) p (b, 0) ≠ 0 := by
  obtain ⟨a, ha⟩ := ((Ioo_infinite (show (-1 / 2 : ℝ) < 1 / 2 by norm_num)).sdiff hT).nonempty
  obtain ⟨s, hs, hsT⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hT.isClosed) a ha
  let τ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (p.1, a + s * p.2), fun p => (p.1, (p.2 - a) / s), fun p => by simp [hs.ne'],
        fun p => by simp [mul_div_cancel₀, hs.ne']⟩,
      (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff,
      (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const s)).contMDiff⟩
  obtain ⟨b, hb, hreg⟩ := Port.GraphThickening.exists_regularLevel hZc hU hf hr hZ
    (ι := τ.toHomeomorph.toOpenPartialHomeomorph.trans ι)
    ((hι.comp τ.contDiff.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p _ => rfl)
    ((τ.symm.contDiff.contMDiff.comp_contMDiffOn
      (hι'.mono fun y hy => hy.1)).congr fun p _ => rfl)
  have hab : a + s * b ∈ ball a s := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  refine ⟨a + s * b, (hsT hab).1, (hsT hab).2, fun p hp hpZ hpa => ?_⟩
  have hq : τ (p.1, b) = p := Prod.ext rfl hpa.symm
  obtain ⟨c, hc⟩ := hreg (p.1, b) ⟨mem_univ _, hq ▸ hp⟩ (show ι (τ (p.1, b)) ∈ Z from hq ▸ hpZ) rfl
  refine ⟨c, fun h => hc ?_⟩
  have hpU := (hZ.subset hpZ).1
  have h₁ : HasFDerivAt (f ∘ ι) (fderiv ℝ (f ∘ ι) p) (τ (p.1, b)) := by
    rw [hq]
    exact (mdifferentiableAt_iff_differentiableAt.1
      (((hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)).comp p
        ((hι.contMDiffAt (ι.open_source.mem_nhds hp)).mdifferentiableAt (by simp)))).hasFDerivAt
  have h₂ : HasFDerivAt τ ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
      (s • ContinuousLinearMap.snd ℝ ℂ ℝ)) (p.1, b) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul s).const_add a)
  have h₃ := (h₁.comp _ h₂).fderiv
  change fderiv ℝ ((f ∘ ι) ∘ τ) (p.1, b) (c, 0) = 0
  rw [h₃]
  simpa using h

/-- A level sphere that meets a product of a disc and an interval in the inside only is made
vertical over a level of the product, off given levels. -/
theorem exists_circleBox [T2Space N] {ι : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hι : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι ι.source)
    (hι' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ι.symm ι.target)
    (hsrc : ι.source = ball 0 2 ×ˢ Ioo (-1) 1) {Z : Set N} (hZ : Port.IsLevelSphere Z)
    (hfar : ∀ p ∈ ι.source, ι p ∈ Z → ‖p.1‖ < 1) {T : Set ℝ} (hT : T.Finite) :
    ∃ a ∈ Ioo (-1 / 2 : ℝ) (1 / 2), a ∉ T ∧ ∃ (C : CircleBox N) (w : ℝ),
      C.IsVertical Z Finset.univ w ∧ C.chart.target ⊆ ι.target ∧
      ∀ x ∈ ball (0 : ℂ) 2, (x, 0) ∈ C.chart.source ∧ C.chart (x, 0) = ι (x, a) := by
  have hZk := hZ.isCompact
  obtain ⟨-, U, f, hU, hf, hr, hZe⟩ := hZ
  obtain ⟨a, ha, haT, hreg⟩ := exists_regularLevel_notMem hZk hU hf hr hZe hι hι' hT
  refine ⟨a, ha, haT, ?_⟩
  have hmem : closedBall (0 : ℂ) 1 ×ˢ Icc (a - 1 / 4) (a + 1 / 4) ⊆ ι.source := by
    rw [hsrc]
    exact prod_mono (closedBall_subset_ball one_lt_two) fun z hz =>
      ⟨by linarith [hz.1, ha.1], by linarith [hz.2, ha.2]⟩
  -- the sphere read in the box
  set S : Set (ℂ × ℝ) := {p | p ∈ ι.source ∧ ι p ∈ Z}
  have hg : ContDiffOn ℝ ∞ (f ∘ ι) (ι.source ∩ ι ⁻¹' U) := contMDiffOn_iff_contDiffOn.1
    (hf.comp (hι.mono inter_subset_left) fun p hp => hp.2)
  let u : Port.Alexander.DefiningFunction S :=
    { toFun := f ∘ ι
      dom := ι.source ∩ ι ⁻¹' U
      isOpen_dom := ι.isOpen_inter_preimage hU
      subset_dom := fun p hp => ⟨hp.1, (hZe.subset hp.2).1⟩
      contDiffOn := hg
      mem_iff := fun p hp => ⟨fun h => (hZe.subset h.2).2, fun h => ⟨hp.1, hZe ▸ ⟨hp.2, h⟩⟩⟩
      fderiv_ne_zero := fun p hp h0 => by
        have hpU := (hZe.subset hp.2).1
        have := Port.mfderiv_comp_ne_zero hι hι' hp.1 (EventuallyEq.refl (𝓝 p) (f ∘ ι))
          ((hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp))
          (hr _ hpU (hZe.subset hp.2).2)
        rw [mfderiv_eq_fderiv] at this
        exact this h0 }
  have hband : IsCompact (S ∩ Prod.snd ⁻¹' Icc (a - 1 / 4) (a + 1 / 4)) := by
    have e : S ∩ Prod.snd ⁻¹' Icc (a - 1 / 4) (a + 1 / 4) =
        closedBall (0 : ℂ) 1 ×ˢ Icc (a - 1 / 4) (a + 1 / 4) ∩ ι ⁻¹' Z := by
      ext p
      exact ⟨fun h => ⟨⟨mem_closedBall_zero_iff.2 (hfar p h.1.1 h.1.2).le, h.2⟩, h.1.2⟩,
        fun h => ⟨⟨hmem h.1, h.2⟩, h.1.2⟩⟩
    rw [e]
    exact ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
      ((ι.continuousOn.mono hmem).preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod isClosed_Icc) hZk.isClosed) inter_subset_left
  obtain ⟨L, δ, hδ, -, hLfix, hLS⟩ := u.exists_straighten {a}
    (fun b hb => ⟨1 / 4, by norm_num, (Finset.mem_singleton.1 hb).symm ▸ hband⟩)
    fun p hp hpa hcrit => by
      obtain ⟨b, hb⟩ := hreg p hp.1 hp.2 (Finset.mem_singleton.1 hpa)
      exact hb (hcrit b)
  -- the circles of the level
  set K : Set ℂ := {x | (x, a) ∈ S}
  have hK : IsCompact K := by
    have e : K = Prod.fst '' ((S ∩ Prod.snd ⁻¹' Icc (a - 1 / 4) (a + 1 / 4)) ∩
        Prod.snd ⁻¹' {a}) := by
      ext x
      exact ⟨fun hx => ⟨(x, a), ⟨⟨hx, (by constructor <;> linarith)⟩, rfl⟩, rfl⟩,
        fun ⟨p, ⟨⟨hp, _⟩, hpa⟩, e⟩ => show (x, a) ∈ S by
          rwa [show ((x, a) : ℂ × ℝ) = p from Prod.ext e.symm (show p.2 = a from hpa).symm]⟩
    rw [e]
    exact (hband.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  obtain ⟨n, φ, hφd, hφK⟩ := Port.Alexander.exists_circles (h := fun x => (f ∘ ι) (x, a))
    (N := (fun x => ((x, a) : ℂ × ℝ)) ⁻¹' u.dom) (u.isOpen_dom.preimage (by fun_prop)) hK
    (fun x hx => u.subset_dom hx)
    (hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => hx)
    (fun x hx => u.mem_iff _ hx) fun x hx h0 => by
      obtain ⟨b, hb⟩ := hreg _ hx.1 hx.2 rfl
      have h : HasFDerivAt (f ∘ ι) (fderiv ℝ (f ∘ ι) (x, a)) ((fun y : ℂ => (y, a)) x) :=
        ((u.contDiffAt (u.subset_dom hx)).differentiableAt (by simp)).hasFDerivAt
      have h' : HasFDerivAt (fun y : ℂ => (y, a)) (ContinuousLinearMap.inl ℝ ℂ ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const a x)
      have h₀ := (h.comp x h').fderiv.symm.trans h0
      exact hb (DFunLike.congr_fun h₀ b)
  -- the box
  let τ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (p.1, p.2 + a), fun p => (p.1, p.2 - a), fun p => by simp, fun p => by simp⟩,
      (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff,
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff⟩
  let σ := τ.trans L.symm
  have hσ0 : ∀ x, σ (x, 0) = (x, a) := fun x => by
    change L.symm (x, 0 + a) = (x, a)
    rw [zero_add]
    conv_lhs => rw [← hLfix a (Finset.mem_singleton_self a) x]
    exact L.symm_apply_apply _
  let κ : OpenPartialHomeomorph (ℂ × ℝ) N := σ.toHomeomorph.toOpenPartialHomeomorph.trans ι
  have hκs : ∀ p, p ∈ κ.source ↔ σ p ∈ ι.source := fun p =>
    ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨η, hη, hηs⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open κ.open_source
    fun p hp => (hκs _).2 (by
      rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp.2, hσ0]
      exact hmem ⟨hp.1, by constructor <;> linarith⟩)
  set w := min η δ
  have hw : 0 < w := lt_min hη hδ
  have hbox : closedBall (0 : ℂ) 1 ×ˢ Icc (-w) w ⊆ κ.source := fun p hp => hηs <|
    mem_cthickening_of_dist_le p (p.1, 0) η _ ⟨hp.1, rfl⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by linarith [hp.2.1, min_le_left η δ], by linarith [hp.2.2, min_le_left η δ]⟩)
  refine ⟨{
    chart := κ
    smooth := (hι.comp σ.contDiff.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p _ => rfl
    smooth_symm := (σ.symm.contDiff.contMDiff.comp_contMDiffOn
      (hι'.mono fun y hy => hy.1)).congr fun p _ => rfl
    width := w
    width_pos := hw
    box_subset := hbox
    numCircles := n
    circle := φ
    disjoint_circle := hφd
    circle_subset := fun j => by
      have h : φ j '' sphere 0 1 ⊆ (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) '' ball 0 1 := by
        simp only [Diffeomorph.coe_refl, image_id]
        exact (subset_iUnion (fun j => φ j '' sphere 0 1) j).trans
          (hφK.trans_subset fun x hx => mem_ball_zero_iff.2 (hfar _ hx.1 hx.2))
      simpa using Port.Alexander.closedDisc_subset_disc h }, w, ⟨hw, le_rfl, fun x hx z hz => ?_⟩,
    fun y hy => hy.1, fun x hx => ⟨(hκs _).2 ?_, congrArg ι (hσ0 x)⟩⟩
  swap
  · rw [hσ0, hsrc]
    exact ⟨hx, by linarith [ha.1], by linarith [ha.2]⟩
  have h : κ (x, z) ∈ Z ↔ L.symm (x, z + a) ∈ S :=
    ⟨fun h => ⟨(hκs (x, z)).1 (hbox ⟨hx, hz⟩), h⟩, fun h => h.2⟩
  have hK' : (∃ j ∈ Finset.univ, x ∈ φ j '' sphere 0 1) ↔ x ∈ K := by
    rw [← hφK]
    simp
  refine h.trans (Iff.trans ?_ (hLS a (Finset.mem_singleton_self a) x (z + a) ?_)) |>.trans hK'.symm
  · exact ⟨fun h => ⟨_, h, L.apply_symm_apply _⟩, fun ⟨p, hp, hpe⟩ => by
      rwa [← hpe, L.symm_apply_apply]⟩
  · rw [add_sub_cancel_right, abs_le]
    exact ⟨by linarith [hz.1, min_le_right η δ], by linarith [hz.2, min_le_right η δ]⟩

end FurtherProofs.TightWeb
