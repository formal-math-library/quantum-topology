/-
The integer function swept between a circle and its image under an isotopy.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateRegions
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Canon.Lemmas.FloerAnalysis.ISO.BandCut
import Canon.Lemmas.FloerAnalysis.SURG.FarTransport
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension

/-!
# The function swept by a translate

An isotopy of a surface with compact support carries a circle onto a second one.  The collapse map
of a band about the first circle follows it, and a lift of the change over the isotopy is, less the
two cut functions, an integer function.  It vanishes outside the support and the band, is locally
constant off the two circles and jumps by one or minus one across the first and oppositely across
the second.

## Main results

* `FloerTheory.AbsoluteGrading.exists_tendsto_bandCut`: the jump of the cut of a band at its core.
* `FloerTheory.AbsoluteGrading.exists_translate_function`: the function.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis HeegaardFloer Manifold3
open FloerAnalysis.Surgery (exists_hasJump_of_isSplit)
open FloerAnalysis.Isotopy (IsBand CutFamily bandCut bandRamp AmbientIsotopy liftValue IsPeriodicLift)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The jump of a cut at its core** is one or minus one. -/
theorem exists_tendsto_bandCut [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G)
    {c : Circle → S} (hcore : ∀ s, G (s, 0) = c (Circle.exp s))
    (hB : IsBandSystem fun _ : Fin 1 => G) (θ : ℝ) (hvne : velocity c (Circle.exp θ) ≠ 0) :
    ∃ κ : ℤ, κ.natAbs = 1 ∧
      Tendsto (fun ε => bandCut (fun _ : Fin 1 => G) 0 (sidePoint c θ ε) -
        bandCut (fun _ : Fin 1 => G) 0 (sidePoint c θ (-ε))) (𝓝[>] 0) (𝓝 (κ : ℝ)) := by
  classical
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨g, hgs, hg⟩ := exists_height hG
  have hO : IsOpen (G '' {p | |p.2| < 1}) := isOpen_image_band hG isOpen_strip fun _ h => h
  set p := c (Circle.exp θ) with hp
  have hp' : G (θ, 0) = p := hcore θ
  have hpO : p ∈ G '' {p | |p.2| < 1} := ⟨(θ, 0), by simp, hp'⟩
  have hg0 : g p = 0 := by rw [← hp']; exact hg _ (by simp)
  set φ := chartAt ℂ p with hφ
  set h : ℂ → ℝ := fun w => g (φ.symm w) with hh
  -- the height in the chart
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) g p :=
    (hgs.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hL := hgd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
    extChartAt_coe, PartialEquiv.refl_coe, id_comp, extChartAt_coe_symm,
    modelWithCornersSelf_coe_symm, comp_id] at hL
  obtain ⟨L, hLd⟩ : ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt h L (φ p) :=
    ⟨_, hL.hasFDerivAt Filter.univ_mem⟩
  -- the band in the chart
  have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (θ, 0) :=
    hG.contMDiff.mdifferentiableAt (by simp)
  have hM := hGd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id,
    extChartAt_coe, id_eq, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_comp, comp_id,
    hp'] at hM
  obtain ⟨M, hMd⟩ : ∃ M : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (fun q => φ (G q)) M (θ, 0) :=
    ⟨_, hM.hasFDerivAt Filter.univ_mem⟩
  have hcomp : L.comp M = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have h1 : HasFDerivAt (fun q => h (φ (G q))) (L.comp M) (θ, 0) :=
      HasFDerivAt.comp (g := h) (θ, 0) (by rwa [hp']) hMd
    refine h1.unique (hasFDerivAt_snd.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_strip.mem_nhds (show |((θ, 0) : ℝ × ℝ).2| < 1 by simp),
      hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (hp'.symm ▸ mem_chart_source ℂ p))] with q hq hqs
    simp only [hh, φ.left_inv hqs, hg q hq]
  -- the velocity runs along the core
  set v := velocity c (Circle.exp θ) with hv
  have hvM : v = M (1, 0) := by
    have hd : HasDerivAt (fun t : ℝ => φ (G (θ + t, 0))) (M (1, 0)) 0 :=
      hMd.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).const_add θ).prodMk (hasDerivAt_const 0 (0 : ℝ))) (by simp)
    rw [← hd.deriv, hv, velocity]
    simp only [← Circle.exp_add, hcore]
    rfl
  have hLv : L v = 0 := by
    rw [hvM, ← ContinuousLinearMap.comp_apply, hcomp]
    rfl
  have hd0 : L (Complex.I * v) ≠ 0 := by
    intro h0
    have hzero : L = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      have hw : w = (w / v).re • v + (w / v).im • (Complex.I * v) := by
        rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
          div_mul_cancel₀ _ hvne]
      rw [hw, map_add, map_smul, map_smul, hLv, h0]
      simp
    have := DFunLike.congr_fun hcomp ((0, 1) : ℝ × ℝ)
    simp [hzero] at this
  set d := L (Complex.I * v) with hd
  -- the height along the side points
  have hk : HasDerivAt (fun ε : ℝ => g (sidePoint c θ ε)) d 0 := by
    have hline : HasDerivAt (fun ε : ℝ => φ p + (ε : ℂ) * (Complex.I * v)) (Complex.I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (Complex.I * v)).const_add (φ p)
    exact hLd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp [hφ, hp])
  have hside : Tendsto (sidePoint c θ) (𝓝[>] 0) (𝓝 p) :=
    (tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds
  have hside' : Tendsto (fun ε => sidePoint c θ (-ε)) (𝓝[>] 0) (𝓝 p) :=
    (tendsto_sidePoint c θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
  have hsign : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < d * g (sidePoint c θ ε) ∧
      d * g (sidePoint c θ (-ε)) < 0 := by
    have ht : Tendsto (fun ε : ℝ => ε⁻¹ * g (sidePoint c θ ε)) (𝓝[>] 0) (𝓝 d) := by
      have := hk.tendsto_slope_zero_right
      simpa [sidePoint, hφ, ← hp, (chartAt ℂ p).left_inv (mem_chart_source ℂ p), hg0] using this
    have ht' : Tendsto (fun ε : ℝ => (-ε)⁻¹ * g (sidePoint c θ (-ε))) (𝓝[>] 0) (𝓝 d) := by
      have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[<] 0) := by
        simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
      have := hk.tendsto_slope_zero_left.comp hneg
      simpa [sidePoint, hφ, ← hp, (chartAt ℂ p).left_inv (mem_chart_source ℂ p), hg0,
        Function.comp_def] using this
    have hdd : 0 < d * d := mul_self_pos.2 hd0
    filter_upwards [(ht.const_mul d).eventually (eventually_gt_nhds hdd),
      (ht'.const_mul d).eventually (eventually_gt_nhds hdd), self_mem_nhdsWithin]
      with ε h₁ h₂ (hε : 0 < ε)
    constructor
    · rw [mul_left_comm] at h₁
      exact (mul_pos_iff_of_pos_left (inv_pos.2 hε)).1 h₁
    · rw [mul_left_comm, inv_neg, neg_mul, neg_pos] at h₂
      rcases mul_neg_iff.1 h₂ with ⟨-, h⟩ | ⟨h, -⟩
      exacts [h, absurd h (inv_pos.2 hε).le.not_gt]
  refine ⟨if 0 < d then -1 else 1, by split_ifs <;> rfl, ?_⟩
  -- the cut is the ramp of the height less one on the far side
  have hcut : ∀ {y}, y ∈ G '' {p | |p.2| < 1} → bandCut (fun _ : Fin 1 => G) 0 y =
      bandRamp (g y) - if 0 < g y then 1 else 0 := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hg q hq, Isotopy.bandCut_apply hB 0 (p := q) ⟨mem_univ _, abs_lt.1 hq⟩]
  have hramp : ContinuousAt (fun y => bandRamp (g y)) p :=
    Isotopy.continuous_bandRamp.continuousAt.comp (hgs.continuousOn.continuousAt (hO.mem_nhds hpO))
  have hlim := ((hramp.tendsto.comp hside).sub (hramp.tendsto.comp hside')).add_const
    (((if 0 < d then -1 else 1 : ℤ)) : ℝ)
  rw [sub_self, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [hside.eventually (hO.mem_nhds hpO), hside'.eventually (hO.mem_nhds hpO), hsign]
    with ε h₁ h₂ ⟨h₃, h₄⟩
  simp only [Function.comp_apply, hcut h₁, hcut h₂]
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · rw [if_neg hneg.not_gt, if_neg fun h => (mul_neg_of_neg_of_pos hneg h).not_gt h₃,
      if_pos ((mul_neg_iff.1 h₄).resolve_left fun h => h.1.not_gt hneg).2]
    push_cast
    ring
  · rw [if_pos hpos, if_pos ((mul_pos_iff.1 h₃).resolve_right fun h => h.1.not_gt hpos).2,
      if_neg fun h => (mul_pos hpos h).not_gt h₄]
    push_cast
    ring

omit [ChartedSpace ℂ S] in
/-- An integer function that is near a point a continuous real function plus a second one has the
limit of the second as its jump there. -/
theorem eventually_eq_of_tendsto {α : Type*} {l : Filter α} {m : α → ℤ} {u : α → ℝ} {k : ℤ}
    (hu : Tendsto u l (𝓝 (k : ℝ))) (h : ∀ᶠ a in l, (m a : ℝ) = u a) : ∀ᶠ a in l, m a = k :=
  (Int.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff.2
    (hu.congr' (h.mono fun _ e => e.symm))).eventually ((isOpen_discrete {k}).mem_nhds rfl)

/-- An integer function that is near the point a continuous real function plus a multiple of the
cut jumps by that multiple of the jump of the cut. -/
theorem hasJump_of_eventuallyEq {P : S → ℤ} {c : Circle → S} {θ : ℝ} {cut r : S → ℝ} {κ σ : ℤ}
    (hκ : Tendsto (fun ε => cut (sidePoint c θ ε) - cut (sidePoint c θ (-ε))) (𝓝[>] 0)
      (𝓝 (κ : ℝ))) (hr : ContinuousAt r (c (Circle.exp θ)))
    (h : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), (P y : ℝ) = r y + σ * cut y) :
    HasJump P c θ (σ * κ) := by
  have h₁ : Tendsto (sidePoint c θ) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
    (tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun ε => sidePoint c θ (-ε)) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
    (tendsto_sidePoint c θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
  refine eventually_eq_of_tendsto (u := fun ε => r (sidePoint c θ ε) - r (sidePoint c θ (-ε)) +
    σ * (cut (sidePoint c θ ε) - cut (sidePoint c θ (-ε)))) ?_ ?_
  · simpa using ((hr.tendsto.comp h₁).sub (hr.tendsto.comp h₂)).add (hκ.const_mul (σ : ℝ))
  · filter_upwards [h₁.eventually h, h₂.eventually h] with ε e₁ e₂
    push_cast
    rw [e₁, e₂]
    ring

variable [RiemannSurface S]

/-- **The function swept between a circle and its translate.** -/
theorem exists_translate_function [CompactSpace S] [ConnectedSpace S] {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {L W : Set S} (hL : IsCompact L)
    (hW : IsClosed W) (hWne : W.Nonempty) (hLW : Disjoint L W) (hcW : Disjoint (range c) W)
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (hfin : (range c ∩ A.map 1 '' range c).Finite) :
    ∃ (U : Set S) (P : S → ℤ) (ε : ℤ), IsOpen U ∧ W ⊆ U ∧ ε.natAbs = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, A.map s (c t) ∉ U) ∧ (∀ y ∈ U, P y = 0) ∧
      (∀ x ∉ range c ∪ A.map 1 '' range c, ∀ᶠ y in 𝓝 x, P y = P x) ∧
      (∀ θ, c (Circle.exp θ) ∉ A.map 1 '' range c → HasJump P c θ ε) ∧
      ∀ θ, A.map 1 (c (Circle.exp θ)) ∉ range c → HasJump P (A.map 1 ∘ c) θ (-ε) := by
  classical
  have := SmoothEmbedding.isManifold_real S
  have : T2Space S := inferInstance
  have hfam : CurveFamily.IsCurveFamily (fun _ : Fin 1 => c) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc) fun i j h =>
      absurd (Subsingleton.elim i j) h
  -- a band about the circle
  have hγr : range (fun s : ℝ => c (Circle.exp s)) = range c := Circle.exp_surjective.range_comp c
  obtain ⟨G, hG, hG0, hGW, hGd⟩ := Isotopy.exists_isBand (n := Fin 1)
    (γ := fun _ s => c (Circle.exp s)) (fun _ => hc.contMDiff.comp contMDiff_circleExp)
    (fun _ s => by simp only [Circle.periodic_exp s])
    (fun _ s => by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff 0)]
      exact hfam.velocity_ne_zero 0 _)
    (fun _ s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective 0 h)
      exact ⟨m, by linarith⟩)
    (fun i j h => absurd (Subsingleton.elim i j) h) hW (fun _ => hγr.symm ▸ hcW)
  obtain ⟨G, rfl⟩ : ∃ G₀, G = fun _ : Fin 1 => G₀ :=
    ⟨G 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  have hB : IsBandSystem fun _ : Fin 1 => G := Isotopy.isBandSystem hG hGd
  have hcore : (range fun s => G (s, 0)) = range c := by simp only [hG0 0, hγr]
  set cut := bandCut (fun _ : Fin 1 => G) 0 with hcut
  let F : CutFamily S (Fin 1) :=
    { curve := fun _ => range fun s => G (s, 0)
      cut := fun _ => cut
      isCut := fun _ => Isotopy.isCutFunction_bandCut hB 0
      disjoint := fun i j h => absurd (Subsingleton.elim i j) h
      isConnected := fun _ => isConnected_range
        (hB.continuous 0 |>.comp (continuous_id.prodMk continuous_const)) }
  -- the lift of the change over the isotopy
  obtain ⟨Λ, hΛ, hfix⟩ := Isotopy.exists_periodicLift_move (F := F) (G := F) (b := ∅)
    (e := A.back) (e' := fun _ => Homeomorph.refl S) A.continuous_back continuous_snd
    (fun y hy => hy.elim) 0 1 (n := 1) (m := -1) (L := 0)
    ⟨fun x => by simp [CutFamily.comap, CutFamily.combo, A.back_zero], fun y hy => hy.elim⟩
  obtain ⟨P, hPsplit, hPval⟩ := hΛ.exists_isSplit
  have hP : ∀ x, (P x : ℝ) = Λ x - cut (A.back 1 x) + cut x := fun x => by
    rw [← hPval x]
    simp [liftValue, CutFamily.comap, CutFamily.combo, F]
    ring
  set K : Set S := G '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hK
  have hKc : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image (hB.continuous 0)).isClosed
  have hcK : range c ⊆ K := by
    rw [← hcore, Isotopy.range_core_eq hB 0]
    exact image_mono (prod_mono subset_rfl (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩))
  have hcut0 : ∀ y ∉ K, cut y = 0 := fun y hy => by
    by_cases hys : y ∈ G '' bandStrip
    · obtain ⟨q, hq, rfl⟩ := hys
      rw [hcut, Isotopy.bandCut_apply hB 0 hq]
      obtain ⟨θ', hθ', h⟩ := (hB.periodic 0 q.2).exists_mem_Ico₀ Real.two_pi_pos q.1
      have hq2 : q.2 < -(1 / 2) ∨ 1 / 2 < q.2 := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hy ⟨(θ', q.2), ⟨Ico_subset_Icc_self hθ', hcon⟩, h.symm⟩
      rcases hq2 with h' | h'
      · rw [if_neg (by linarith), sub_zero, bandRamp, max_eq_left]
        exact (min_le_right _ _).trans (by linarith)
      · rw [if_pos (by linarith), bandRamp, min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    · exact Isotopy.bandCut_eq_zero (i := 0) hys
  have hcutc : ∀ y ∉ range c, ContinuousAt cut y := fun y hy =>
    (Isotopy.isCutFunction_bandCut hB 0).continuousOn.continuousAt
      ((Isotopy.isCutFunction_bandCut hB 0).isClosed.isOpen_compl.mem_nhds
        (show y ∉ range fun s => G (s, 0) from hcore ▸ hy))
  -- the map at time one preserves the orientation
  have hback : ∀ {x}, A.back 1 x ∈ range c ↔ x ∈ A.map 1 '' range c := fun {x} =>
    ⟨fun h => ⟨_, h, A.map_back_one x⟩, fun ⟨y, hy, e⟩ => by rw [← e, A.back_one_map]; exact hy⟩
  have hpos : ∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A.map 1).symm y : ℂ →L[ℝ] ℂ).det := by
    obtain ⟨w, hw⟩ := hWne
    refine det_mfderiv_pos_of_eventuallyEq_id (w := w) ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds (disjoint_right.1 hLW hw)] with y hy
    conv_lhs => rw [← A.map_eq_self 1 y hy]
    exact (A.map 1).toEquiv.symm_apply_apply y
  have hloc : ∀ x ∉ range c ∪ A.map 1 '' range c, ∀ᶠ y in 𝓝 x, P y = P x := fun x hx => by
    have hcont : ContinuousAt (fun y => Λ y - cut (A.back 1 y) + cut y) x :=
      (Λ.continuous.continuousAt.sub ((hcutc _ fun h => hx (Or.inr (hback.1 h))).comp
        (A.back 1).continuous.continuousAt)).add (hcutc x fun h => hx (Or.inl h))
    refine eventually_eq_of_tendsto (u := fun y => Λ y - cut (A.back 1 y) + cut y) ?_
      (Eventually.of_forall hP)
    rw [hP x]
    exact hcont
  -- the pointwise jumps
  have hjump : ∀ θ, ∃ κ : ℤ, κ.natAbs = 1 ∧
      (c (Circle.exp θ) ∉ A.map 1 '' range c → HasJump P c θ κ) ∧
      (A.map 1 (c (Circle.exp θ)) ∉ range c → HasJump P (A.map 1 ∘ c) θ (-κ)) := by
    intro θ
    obtain ⟨κ, hκ1, hκ⟩ := exists_tendsto_bandCut (hG 0) (fun s => hG0 0 s) hB θ
      (hfam.velocity_ne_zero 0 _)
    refine ⟨κ, hκ1, fun hθ => ?_, fun hθ => ?_⟩
    · have h := hasJump_of_eventuallyEq (P := P) (σ := 1) hκ
        (Λ.continuous.continuousAt.sub ((hcutc _ fun h => hθ (hback.1 h)).comp
          (A.back 1).continuous.continuousAt))
        (Eventually.of_forall fun y => by
          rw [hP y, Int.cast_one, one_mul, Pi.sub_apply, Function.comp_apply])
      rwa [one_mul] at h
    · have h := hasJump_of_eventuallyEq (P := P ∘ A.map 1) (σ := -1) hκ
        ((Λ.continuous.continuousAt.comp (A.map 1).continuous.continuousAt).add
          ((hcutc _ hθ).comp (A.map 1).continuous.continuousAt))
        (Eventually.of_forall fun y => by
          rw [Function.comp_apply, hP, A.back_one_map, Pi.add_apply, Function.comp_apply,
            Function.comp_apply]
          push_cast
          ring)
      rw [neg_one_mul] at h
      set e := (A.map 1).symm with he
      have hec : e ∘ (A.map 1 ∘ c) = c :=
        funext fun t => (A.map 1).toEquiv.symm_apply_apply (c t)
      have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A.map 1 ∘ c) :=
        isSmoothEmbedding_comp_surfaceDiffeomorph (A.map 1) hc
      have hcl : IsClosed (range (A.map 1 ∘ c) ∪ range c) :=
        (isCompact_range hemb.isEmbedding.continuous).isClosed.union
          (isCompact_range hc.isEmbedding.continuous).isClosed
      have hj := HS.hasJump_comp_diffeomorph e hcl (f := P ∘ A.map 1) ?_ hemb
        ((Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => A.map 1 ∘ c)
          (fun _ => hemb) fun i j h => absurd (Subsingleton.elim i j) h).velocity_ne_zero 0)
        (hpos _) ?_ (n := -κ) (hec.symm ▸ h)
      · rwa [show (P ∘ A.map 1) ∘ e = P from
          funext fun y => congrArg P ((A.map 1).toEquiv.apply_symm_apply y)] at hj
      · refine fun u hu v hv => eq_of_isPreconnected isPreconnected_connectedComponentIn
          (fun x hx => ?_) hv (mem_connectedComponentIn hu)
        have hxC := connectedComponentIn_subset _ _ hx
        have hAx : A.map 1 x ∉ range c ∪ A.map 1 '' range c := by
          rintro (h' | h')
          · exact hxC ⟨A.map 1 x, Or.inr h', (A.map 1).toEquiv.symm_apply_apply x⟩
          · rw [← range_comp] at h'
            exact hxC ⟨A.map 1 x, Or.inl h', (A.map 1).toEquiv.symm_apply_apply x⟩
        exact ((A.map 1).continuous.tendsto x).eventually (hloc _ hAx)
      · filter_upwards [(isCompact_range hc.isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
          hθ] with y hy h'
        exact h'.resolve_right hy
  choose κ hκ1 hκb hκc using hjump
  -- one number along each circle
  have hrc : circleSet (fun _ : Fin 1 => c) = range c := iUnion_const _
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A.map 1 ∘ c) :=
    isSmoothEmbedding_comp_surfaceDiffeomorph (A.map 1) hc
  have hfam' : CurveFamily.IsCurveFamily (fun _ : Fin 1 => A.map 1 ∘ c) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hemb) fun i j h =>
      absurd (Subsingleton.elim i j) h
  have hrc' : circleSet (fun _ : Fin 1 => A.map 1 ∘ c) = A.map 1 '' range c := by
    rw [show circleSet (fun _ : Fin 1 => A.map 1 ∘ c) = range (A.map 1 ∘ c) from iUnion_const _,
      range_comp]
  have hu0 : (F.comap (A.back 1)).union = A.map 1 '' range c := by
    show (⋃ _ : Fin 1, A.back 1 ⁻¹' range fun s => G (s, 0)) = _
    rw [iUnion_const, hcore]
    ext x
    exact hback
  have hu1 : (F.comap (Homeomorph.refl S)).union = range c := by
    show (⋃ _ : Fin 1, id ⁻¹' range fun s => G (s, 0)) = _
    rw [iUnion_const, preimage_id, hcore]
  rw [hu0, hu1] at hPsplit
  have hswap : IsSplit (range c) (A.map 1 '' range c) P := fun p => by
    obtain ⟨V, hV, hpV, f, g, hf, hg, hfg⟩ := hPsplit p
    exact ⟨V, hV, hpV, g, f, hg, hf, fun x hx => by
      rw [hfg x ⟨hx.1, fun h => hx.2 h.symm⟩, add_comm]⟩
  obtain ⟨N, hN⟩ := exists_hasJump_of_isSplit hfam (isCompact_range hc.isEmbedding.continuous
    |>.image (A.map 1).continuous).isClosed (by rw [hrc]; exact hfin) (by rw [hrc]; exact hswap) 0
  obtain ⟨N', hN'⟩ := exists_hasJump_of_isSplit hfam'
    (isCompact_range hc.isEmbedding.continuous).isClosed (by rw [hrc', inter_comm]; exact hfin)
    (by rw [hrc']; exact hPsplit) 0
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ, c (Circle.exp θ) ∉ A.map 1 '' range c ∧
      A.map 1 (c (Circle.exp θ)) ∉ range c := by
    by_contra hcon
    push Not at hcon
    have hinf : (range c).Infinite := by
      refine ((Ioo_infinite Real.two_pi_pos).image (f := fun s => c (Circle.exp s))
        fun s hs t ht e => ?_).mono (image_subset_iff.2 fun s _ => mem_range_self _)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective e)
      have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have h2 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
      rw [abs_lt] at h2
      obtain rfl : m = 0 := by omega
      simpa using hm
    refine hinf ?_
    refine (hfin.union (hfin.image (A.map 1).symm)).subset ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    by_cases h : c (Circle.exp θ) ∈ A.map 1 '' range c
    · exact Or.inl ⟨mem_range_self _, h⟩
    · exact Or.inr ⟨_, ⟨hcon θ h, mem_image_of_mem _ (mem_range_self _)⟩,
        (A.map 1).toEquiv.symm_apply_apply _⟩
  have hNκ : N = κ θ := (hN θ hθ1).unique (hκb θ hθ1)
  have hN'κ : N' = -κ θ := (hN' θ hθ2).unique (hκc θ hθ2)
  refine ⟨(L ∪ K)ᶜ, P, κ θ, (hL.isClosed.union hKc).isOpen_compl,
    subset_compl_iff_disjoint_right.2 (disjoint_union_right.2 ⟨hLW.symm, ?_⟩), hκ1 θ, ?_, ?_, hloc,
    fun t ht => hNκ ▸ hN t ht, fun t ht => hN'κ ▸ hN' t ht⟩
  · refine disjoint_right.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hGW 0 q (abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
  · intro s _ t hm
    by_cases hL' : c t ∈ L
    · refine hm (Or.inl ?_)
      by_contra h
      have e : A.map s (c t) = c t := (A.map s).injective (A.map_eq_self s _ h)
      exact h (e.symm ▸ hL')
    · exact hm (Or.inr (by rw [A.map_eq_self s _ hL']; exact hcK (mem_range_self t)))
  · intro y hy
    have hfy : ∀ t, A.back t y = y ∧ Homeomorph.refl S y = y := fun t =>
      ⟨A.back_eq_self t fun h => hy (Or.inl h), rfl⟩
    have h := hfix y hfy
    rw [hPval y] at h
    simp [liftValue, CutFamily.comap, CutFamily.combo, A.back_zero, F] at h
    exact_mod_cast h

end FloerTheory.AbsoluteGrading
