import Canon.Bridge.Proofs.Morse.Boxes

/-!
# Handle orders on four-manifolds

A Morse function on a four-manifold, a field for it with its flow and two levels are in the order of
the handles in the sense of the official `Manifold.IsHandleOrdered`, whose fields have rate two in
Morse coordinates, or of `Canon.IsHandleOrder`, whose fields have rate one.  The second is the first
with the field halved and the flow at half speed.

## Main results

* `Published2.Links.Manifold.contMDiff_flow`: the orbits of a smooth field form a smooth flow.
* `Published2.Links.Manifold.isHandleOrder_half_iff`: the two notions agree.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.Manifold

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}

/-- If every point has an orbit of a smooth field for all times, these orbits together are smooth in
time and initial point. -/
theorem contMDiff_flow (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := by
  suffices h : ∀ x t, ∀ᶠ q in 𝓝 (t, x),
      ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) q from
    fun ⟨t, x⟩ => (h x t).self_of_nhds
  intro x
  let A : Set ℝ := {t | ∀ᶠ q in 𝓝 (t, x),
    ContMDiffAt (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) q}
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht =>
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (eventually_eventually_nhds.2 ht)
  have hcurve : Continuous fun t => Φ t x := (hΦ x).continuous
  have hclosed : IsClosed A := isClosed_of_closure_subset fun t ht => by
    have hy := eventually_eventually_nhds.2 (Canon.eventually_contMDiffAt_flow hv h0 hΦ (Φ t x))
    rw [← sub_self t] at hy
    have hs : ContinuousAt (fun s => (t - s, Φ s x)) t :=
      ((continuous_const.sub continuous_id).prodMk hcurve).continuousAt
    obtain ⟨s, hsA, hs⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually
      (hs.eventually hy)).exists
    have hx : ∀ᶠ x' in 𝓝 x, ContMDiffAt I I ∞ (Φ s) x' := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hsA]
        with x' hx' using hx'.comp x' (contMDiffAt_const.prodMk contMDiffAt_id)
    have hc : ContinuousAt (fun q : ℝ × M => (q.1 - s, Φ s q.2)) (t, x) :=
      (continuousAt_fst.sub continuousAt_const).prodMk
        (hx.self_of_nhds.continuousAt.comp_of_eq continuousAt_snd rfl)
    filter_upwards [hc.eventually hs, continuousAt_snd.eventually hx] with q hq hq'
    refine (hq.comp q ((contMDiffAt_fst.sub contMDiffAt_const).prodMk
      (hq'.comp q contMDiffAt_snd))).congr_of_eventuallyEq (.of_forall fun p => ?_)
    show Φ p.1 p.2 = Φ (p.1 - s) (Φ s p.2)
    rw [← Canon.integralFlow_add hv h0 hΦ, sub_add_cancel]
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨0, (Canon.eventually_contMDiffAt_flow hv h0 hΦ x : _)⟩
  exact fun t => huniv.symm.subset (mem_univ t)

end Flow

open _root_.Manifold (morseIndexB IsHandleOrdered)

/-- A field is a pseudo-gradient of a function exactly when the function is a Morse function and
half of the field is gradient-like for it. -/
theorem isPseudoGradient_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : M → EuclideanSpace ℝ (Fin n)} : Export.Manifold.IsPseudoGradient n f X ↔
      Canon.IsMorseFunction (𝓡 n) f ∧ Canon.IsGradientLike f fun x => (2⁻¹ : ℝ) • X x := by
  constructor
  · intro h
    exact ⟨Export.Manifold3.isMorseFunction_of_nondegenerate h.isMorseFunction.contMDiff
      h.isMorseFunction.nondegenerate, _root_.Manifold.isGradientLike_halfField h.contMDiff_field
        h.pos h.eq_zero fun p hp => _root_.Manifold.exists_isMorseChart_of_normalForm h
          (_root_.Manifold.isCriticalPoint_of_eq_zero h.pos hp)⟩
  · rintro ⟨hf, hX, hpos, hform⟩
    refine ⟨⟨hf.1, fun p hp => ⟨(hf.2 p hp).1, hp, fun u hu => ?_⟩⟩, ?_, fun x hx => ?_,
      fun p hp => ?_⟩
    · by_contra! h
      refine hu ((hf.2 p hp).2.2.2 u fun v => ?_)
      rw [← Export.Manifold3.chartHessianB_eq_chartHessian]
      exact h v
    · have h := ContMDiff.const_smul_section (a := (2 : ℝ)) hX
      refine h.congr fun x => ?_
      exact congrArg _ (smul_inv_smul₀ (two_ne_zero' ℝ) (X x)).symm
    · have h := hpos x hx
      rw [map_smul] at h
      exact (mul_pos_iff_of_pos_left (by norm_num)).1 h
    · obtain ⟨i, χ, ⟨hχ, hp, h0, hf⟩, hl⟩ := hform p hp
      refine ⟨χ, hχ, fun l => Canon.morseSign i l, hp, h0,
        fun l => (Canon.morseSign_eq_or i l).symm, fun x hx => ⟨hf x hx, PiLp.ext fun l => ?_⟩⟩
      have h := hl x hx l
      rw [map_smul] at h
      have h' := (inv_mul_eq_iff_eq_mul₀ two_ne_zero).1 h
      exact h'.trans (mul_assoc _ _ _).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {a b : ℝ}

/-- **The two notions of a handle order agree** on every Hausdorff four-manifold.  The official
notion asks for a field of rate two in Morse coordinates; the other asks for rate one, so that the
field is halved and the flow runs at half speed. -/
theorem isHandleOrder_half_iff [T2Space M] :
    Canon.IsHandleOrder f (fun x => (2⁻¹ : ℝ) • X x) (fun t => φ (t * 2⁻¹)) a b ↔
      IsHandleOrdered f X φ a b := by
  have hbot {l : Filter M} {x : M} :
      Tendsto (fun t => φ (t * 2⁻¹) x) atBot l ↔ Tendsto (fun t => φ t x) atBot l :=
    _root_.Manifold.tendsto_halfSpeed_atBot_iff
  have htop {l : Filter M} {x : M} :
      Tendsto (fun t => φ (t * 2⁻¹) x) atTop l ↔ Tendsto (fun t => φ t x) atTop l :=
    _root_.Manifold.tendsto_halfSpeed_atTop_iff
  have hlin (h : Export.Manifold.IsPseudoGradient 4 f X) (p : M) (i : ℕ) :
      Canon.IsLinearZero (fun x => (2⁻¹ : ℝ) • X x) p i ↔ X p = 0 ∧ morseIndexB (𝓡 4) f p = i :=
    _root_.Manifold.isLinearZero_halfField_iff h.contMDiff_field h.pos h.eq_zero
      (fun p hp => _root_.Manifold.exists_isMorseChart_of_normalForm h
        (_root_.Manifold.isCriticalPoint_of_eq_zero h.pos hp)) p i
  have hcrit (h : Export.Manifold.IsPseudoGradient 4 f X) (p : M) :
      X p = 0 ↔ Canon.IsCriticalPoint (𝓡 4) f p :=
    ⟨_root_.Manifold.isCriticalPoint_of_eq_zero h.pos, h.eq_zero p⟩
  constructor
  · intro h
    have hpg := isPseudoGradient_iff.2 ⟨h.isMorse, h.isGradientLike⟩
    have hl := hlin hpg
    exact
      { isPseudoGradient := hpg
        flow_zero := fun x => by simpa using h.isFlow.map_zero x
        isMIntegralCurve := fun x =>
          (isMIntegralCurve_comp_mul_ne_zero (inv_ne_zero (two_ne_zero' ℝ))).1
            (h.isFlow.isIntegralCurve x)
        levels_lt := h.lt
        injOn_zeros := h.injOn_criticalPoints.mono fun p hp => (hcrit hpg p).1 hp
        index_low := fun p hp hi => h.index_low p _ ((hl p _).2 ⟨hp, rfl⟩) hi
        index_middle := fun p hp hi => h.index_middle p ((hl p 2).2 ⟨hp, hi⟩)
        index_high := fun p hp hi => h.index_high p _ ((hl p _).2 ⟨hp, rfl⟩) hi
        existsUnique_minimum := (existsUnique_congr fun p => hl p 0).1 h.existsUnique_source
        existsUnique_maximum := (existsUnique_congr fun p => hl p 4).1 h.existsUnique_sink
        branch_low := fun x q hq hi hne hx =>
          let ⟨p, hp, hb⟩ := h.branch_low x q ((hl q 1).2 ⟨hq, hi⟩) hne (htop.2 hx)
          ⟨p, ((hl p 0).1 hp).1, ((hl p 0).1 hp).2, hbot.1 hb⟩
        branch_high := fun x q hq hi hne hx =>
          let ⟨p, hp, hb⟩ := h.branch_high x q ((hl q 3).2 ⟨hq, hi⟩) hne (hbot.2 hx)
          ⟨p, ((hl p 4).1 hp).1, ((hl p 4).1 hp).2, htop.1 hb⟩ }
  · intro h
    have hpg := h.isPseudoGradient
    have hl := hlin hpg
    obtain ⟨hmorse, hgl⟩ := isPseudoGradient_iff.1 hpg
    have h0 (x : M) : φ (0 * 2⁻¹) x = x := by rw [zero_mul, h.flow_zero]
    have hint (x : M) : IsMIntegralCurve (I := 𝓡 4) (fun t => φ (t * 2⁻¹) x)
        fun y => (2⁻¹ : ℝ) • X y := (h.isMIntegralCurve x).comp_mul 2⁻¹
    exact
      { isMorse := hmorse
        isGradientLike := hgl
        isFlow := ⟨contMDiff_flow hgl.1 h0 hint, h0, Canon.integralFlow_add hgl.1 h0 hint, hint⟩
        lt := h.levels_lt
        injOn_criticalPoints := h.injOn_zeros.mono fun p hp => (hcrit hpg p).2 hp
        index_low := fun p i hp hi => h.index_low p ((hl p i).1 hp).1 (((hl p i).1 hp).2 ▸ hi)
        index_middle := fun p hp => h.index_middle p ((hl p 2).1 hp).1 ((hl p 2).1 hp).2
        index_high := fun p i hp hi => h.index_high p ((hl p i).1 hp).1 (((hl p i).1 hp).2 ▸ hi)
        existsUnique_source := (existsUnique_congr fun p => hl p 0).2 h.existsUnique_minimum
        existsUnique_sink := (existsUnique_congr fun p => hl p 4).2 h.existsUnique_maximum
        branch_low := fun x q hq hne hx =>
          let ⟨p, hp, hi, hb⟩ :=
            h.branch_low x q ((hl q 1).1 hq).1 ((hl q 1).1 hq).2 hne (htop.1 hx)
          ⟨p, (hl p 0).2 ⟨hp, hi⟩, hbot.2 hb⟩
        branch_high := fun x q hq hne hx =>
          let ⟨p, hp, hi, hb⟩ :=
            h.branch_high x q ((hl q 3).1 hq).1 ((hl q 3).1 hq).2 hne (hbot.1 hx)
          ⟨p, (hl p 4).2 ⟨hp, hi⟩, htop.2 hb⟩ }

end Published2.Links.Manifold
