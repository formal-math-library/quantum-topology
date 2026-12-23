/-
A narrow finger crosses the lower circles transversally.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductBoxPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSecond

/-!
# A narrow finger

The finger runs along the second curve and stops only at its foot and at its tip.  If these two
places of the curve are off the lower circles, which the curve crosses transversally, then in a
narrow enough band every crossing of the finger with a lower circle is transverse: in the
coordinates of the band the lower circle is steep there and the finger nearly level.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.narrow`: a push in the narrowed band.
* `KnotFloer.SurgeryFormula.IsFingerPush.exists_crosses_lower`: a push whose pushed family
  crosses the lower circles transversally.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFingerPush

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8)

include P hq hδ hδ1 hν hν'

/-- **A push in a narrower band.** -/
theorem narrow {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ∃ e' : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
    IsFingerPush F a₀ δ₀ q i κ ν δ Z (fun p => G (p.1, r * p.2)) e' := by
  have hsm : ∀ {x : ℝ}, |x| < 1 → |r * x| < 1 := fun {x} hx => by
    rw [abs_mul, abs_of_pos hr]
    nlinarith [abs_nonneg x]
  have hband : IsBand fun p => G (p.1, r * p.2) := by
    simpa using P.isBand.shear (f := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl) hr
      fun _ => by simpa using hr1
  have hpos : IsPositiveAt (fun p => G (p.1, r * p.2)) 0 := by
    simpa using P.isBand.isPositiveAt_shear P.isPositiveAt (f := fun _ => (0 : ℝ)) contDiff_const hr
      fun _ => by simpa using hr1
  obtain ⟨e', hdet, hfix, hedge⟩ :=
    exists_fingerDiffeomorph hband hpos (a₀ := a₀) i hq hδ hδ1 hν hν'
  exact ⟨e', {
    isBand := hband
    isPositiveAt := hpos
    apply_zero := fun y => by rw [P.apply_zero, mul_zero]
    tunnels := fun p hp => P.tunnels _ (hsm hp)
    misses := fun p hp hp' => P.misses (p.1, r * p.2) hp (hsm hp')
    low_iff := fun p hp hp' => P.low_iff (p.1, r * p.2) hp (hsm hp')
    core_iff := fun p hp hp' => P.core_iff (p.1, r * p.2) hp (hsm hp')
    between_iff := fun p hp hp' => P.between_iff (p.1, r * p.2) hp (hsm hp')
    det_pos := hdet
    fixes := hfix
    apply_edge := hedge }⟩

variable (hδs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
  (hcross : ∀ j u w, F.lower j u = δ w →
    ((starRingEnd ℂ) (velocity (F.lower j) u) * velocity δ w).im ≠ 0)
  (hfoot : δ (Circle.exp (windowParam a₀ δ₀ q i (-(1 / 8) - ν))) ∉ circleSet F.lower)
  (htip : δ (Circle.exp (fingerTip a₀ δ₀ q i)) ∉ circleSet F.lower)

include hδs hcross hfoot htip

/-- **The lower circles are steep at the crossings with a narrow finger**: there their velocity
has coordinates independent of those of the finger. -/
theorem exists_steep_lower : ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ j (v w : ℝ), |v| ≤ 1 →
    F.lower j (Circle.exp w) = G (fingerEdge a₀ δ₀ q i ν v, r * v) →
    ∃ ℓ : ℝ × ℝ, velocity (F.lower j) (Circle.exp w) =
        bandDeriv G (fingerEdge a₀ δ₀ q i ν v, r * v) ℓ ∧
      ℓ.1 * r - ℓ.2 * deriv (fingerEdge a₀ δ₀ q i ν) v ≠ 0 := by
  have := F.isOfType.t2Space
  have := SmoothEmbedding.isManifold_real S
  have hG := P.isBand
  set E := fingerEdge a₀ δ₀ q i ν with hE
  obtain ⟨-, h12, h23, -, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  have hEs : ContDiff ℝ ∞ E :=
    contDiff_const.add (contDiff_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1)
  have hEd : ∀ v, deriv E v =
      (fingerTip a₀ δ₀ q i - A) * deriv (cosineHump (1 / 4) (1 / 2)) v := fun v =>
    (((((cosineHump_spec (1 / 4) (1 / 2)).1.differentiable (by simp)) v).hasDerivAt.const_mul
      _).const_add A).deriv
  have hδc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => δ (Circle.exp φ) :=
    (hδs.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hlc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => F.lower j (Circle.exp φ) := fun j =>
    (((F.lower_isSmoothEmbedding j).contMDiff).comp contMDiff_circleExp).of_le (by simp)
  set pt : ℝ → ℝ × ℝ → ℝ × ℝ := fun r z => (E z.1, r * z.1) with hpt
  have hptc : Continuous fun x : ℝ × ℝ × ℝ => pt x.1 x.2 :=
    (hEs.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.mul (continuous_fst.comp continuous_snd))
  -- near the core, over a compact set of parameters
  have key : ∀ j, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 (2 * π),
      F.lower j (Circle.exp z.2) = G (pt r z) →
      ∃ ℓ : ℝ × ℝ, velocity (F.lower j) (Circle.exp z.2) = bandDeriv G (pt r z) ℓ ∧
        ℓ.1 * r - ℓ.2 * deriv E z.1 ≠ 0 := by
    intro j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨v₀, w₀⟩ -
    have hlcont : Continuous fun x : ℝ × ℝ × ℝ => F.lower j (Circle.exp x.2.2) :=
      (hlc j).continuous.comp (continuous_snd.comp continuous_snd)
    by_cases hne : F.lower j (Circle.exp w₀) = G (pt 0 (v₀, w₀))
    swap
    · exact Eventually.mono ((isOpen_ne_fun hlcont (hG.contMDiff.continuous.comp hptc)).mem_nhds
        (x := ((0 : ℝ), v₀, w₀)) hne) fun x hx h => absurd h hx
    have hp0 : pt 0 (v₀, w₀) = (E v₀, 0) := by simp [hpt]
    rw [hp0] at hne
    have hp1 : |((E v₀, (0 : ℝ)) : ℝ × ℝ).2| < 1 := by simp
    have hon : F.lower j (Circle.exp w₀) = δ (Circle.exp (E v₀)) := by
      rw [hne, P.apply_zero]
    -- the finger stops only at the foot and at the tip
    have hd0 : deriv E v₀ ≠ 0 := by
      rw [hEd]
      refine mul_ne_zero (sub_ne_zero.2 (h12.trans h23).ne')
        (deriv_cosineHump_ne (by norm_num) (by linarith [Real.pi_gt_three]) (fun h => hfoot ?_)
          fun h => htip ?_) <;> refine mem_iUnion.2 ⟨j, Circle.exp w₀,
            hon.trans (congrArg (fun x => δ (Circle.exp x)) ?_)⟩
      · simp only [hE, fingerEdge, h, mul_zero, add_zero]
        rfl
      · simp only [hE, fingerEdge, h, mul_one]
        ring
    set hloc := hG.isLocalDiffeomorphAt (E v₀, 0) hp1
    set R : ℝ → ℝ × ℝ := fun w => hloc.localInverse (F.lower j (Circle.exp w)) with hRdef
    set U : Set ℝ := (fun w => F.lower j (Circle.exp w)) ⁻¹' hloc.localInverse.source
    have hU : IsOpen U := hloc.localInverse_open_source.preimage (hlc j).continuous
    have hw₀ : w₀ ∈ U := by
      show F.lower j (Circle.exp w₀) ∈ hloc.localInverse.source
      rw [hne]
      exact hloc.localInverse_mem_source
    have hRs : ContDiffOn ℝ 1 R U := fun w hw =>
      ((hloc.contmdiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hw)
        |>.of_le (by simp)).comp w ((hlc j) w)).contDiffAt.contDiffWithinAt
    have hRd : ∀ w ∈ U, HasDerivAt R (deriv R w) w := fun w hw =>
      (((hRs.contDiffAt (hU.mem_nhds hw)).differentiableAt one_ne_zero)).hasDerivAt
    have hvel : ∀ w ∈ U, velocity (F.lower j) (Circle.exp w) = bandDeriv G (R w) (deriv R w) :=
      fun w hw => hG.velocity_eq (hlc j) (hRd w hw)
        (Eventually.mono (hU.mem_nhds hw) fun φ hφ => (hloc.localInverse_right_inv hφ).symm)
    have hR0 : R w₀ = (E v₀, 0) := by
      rw [hRdef]
      simp only [hne]
      exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
    have hsteep : (deriv R w₀).2 ≠ 0 := fun h0 => by
      apply hcross j _ _ hon
      have hv : velocity δ (Circle.exp (E v₀)) = bandDeriv G (E v₀, 0) (1, 0) :=
        hG.velocity_eq hδc ((hasDerivAt_id' (E v₀)).prodMk (hasDerivAt_const _ (0 : ℝ)))
          (Eventually.of_forall fun φ => P.apply_zero φ)
      rw [hvel w₀ hw₀, hR0, hv, show deriv R w₀ = (deriv R w₀).1 • ((1 : ℝ), (0 : ℝ)) from
        Prod.ext (by simp) (by simp [h0]), map_smul]
      simp [Complex.real_smul]
      ring
    have hcont : ContinuousAt (fun x : ℝ × ℝ × ℝ =>
        (deriv R x.2.2).1 * x.1 - (deriv R x.2.2).2 * deriv E x.2.1) (0, v₀, w₀) := by
      have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => deriv R x.2.2) (0, v₀, w₀) :=
        ((hRs.continuousOn_deriv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hw₀)).comp_of_eq
          (continuous_snd.comp continuous_snd).continuousAt rfl
      exact (h1.fst.mul continuousAt_fst).sub (h1.snd.mul
        ((hEs.continuous_deriv (by simp)).comp (continuous_fst.comp continuous_snd)).continuousAt)
    filter_upwards [hcont.eventually_ne (show _ ≠ (0 : ℝ) by simp [hd0, hsteep]),
      (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
        (x := ((0 : ℝ), v₀, w₀)) (hU.mem_nhds hw₀),
      hptc.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), v₀, w₀))
        (hloc.localInverse.open_target.mem_nhds
          (show pt 0 (v₀, w₀) ∈ hloc.localInverse.target from
            hp0.symm ▸ hloc.localInverse_mem_target))] with x hx hxU hxT he
    refine ⟨deriv R x.2.2, ?_, hx⟩
    have hRx : R x.2.2 = pt x.1 x.2 := by
      rw [hRdef]
      simp only [he]
      exact hloc.localInverse_eqOn_left hxT
    rw [hvel x.2.2 hxU, hRx]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨min (η / 2) 1, ⟨lt_min (half_pos hη) one_pos, min_le_right _ _⟩,
    fun r hr j v w hv he => ?_⟩
  set w' := toIcoMod Real.two_pi_pos 0 w with hw'
  have hw : Circle.exp w = Circle.exp w' := Circle.exp_eq_exp.2
    ⟨toIcoDiv Real.two_pi_pos 0 w, by
      rw [hw', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; ring⟩
  have hmem : w' ∈ Icc 0 (2 * π) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 w
    rw [zero_add] at this
    exact Ico_subset_Icc_self this
  rw [hw] at he ⊢
  exact hball (y := r) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
    linarith [hr.2, min_le_left (η / 2) (1 : ℝ)]) j (v, w') ⟨abs_le.1 hv, hmem⟩ he

/-- **A narrow finger crosses the lower circles transversally.** -/
theorem exists_crosses_lower (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ e' : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      IsFingerPush F a₀ δ₀ q i κ ν δ Z (fun p => G (p.1, r * p.2)) e' ∧
      CurveFamily.Crosses F.lower (pushedFamily F κ ν e') := by
  have := F.isOfType.t2Space
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨r, ⟨hr, hr1⟩, hsteep⟩ :=
    P.exists_steep_lower hq hδ hδ1 hν hν' hδs hcross hfoot htip
  obtain ⟨e', Q⟩ := P.narrow hq hδ hδ1 hν hν' hr hr1
  refine ⟨r, ⟨hr, hr1⟩, e', Q, crosses_lower_waveFamily (by norm_num [lowWave]) fun j u w he => ?_⟩
  obtain ⟨-, hgs, hgp⟩ := moveHeight_spec κ ν F.s₀
  set low := graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)
  have hlow : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ low :=
    (F.isBand F.μ).isSmoothEmbedding_graph hgs hgp hb
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set lo := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set hi := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set G' : ℝ × ℝ → S := fun p => G (p.1, r * p.2) with hG'
  set C := G' '' (Icc lo hi ×ˢ Icc (1 / 4) (3 / 4))
  by_cases hC : low w ∈ C
  · obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, hxe⟩ := hC
    have hv1 : |v| < 1 := abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hxA : x = windowParam a₀ δ₀ q i (-(1 / 8) - ν) :=
      (Q.low_iff (x, v) hx hv1).1 (hxe ▸ mem_range_self w)
    have hpt : (⇑e' ∘ low) w = G (fingerEdge a₀ δ₀ q i ν v, r * v) := by
      rw [comp_apply, ← hxe, hxA]
      exact Q.apply_edge v hv1
    have hu' := he.trans hpt
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨ℓ, hℓ, hne⟩ := hsteep r ⟨hr, le_rfl⟩ j v s hv1.le hu'
    have hrv : |r * v| < 1 := by
      rw [abs_mul, abs_of_pos hr]
      nlinarith [abs_nonneg v]
    obtain ⟨-, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
    have hev : ∀ᶠ z in 𝓝 (fingerEdge a₀ δ₀ q i ν v, r * v),
        z.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ |z.2 / r| < 1 := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds
          (show lo < fingerEdge a₀ δ₀ q i ν v by linarith [(hmem v).1])
          (show fingerEdge a₀ δ₀ q i ν v < hi by linarith [(hmem v).2])),
        (continuous_snd.div_const r).abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show |r * v / r| < 1 by rwa [mul_div_cancel_left₀ _ hr.ne']))] with z h1 h2
      exact ⟨h1, h2⟩
    have hgd : HasDerivAt (fun y => fingerEdge a₀ δ₀ q i ν (y / r))
        (deriv (fingerEdge a₀ δ₀ q i ν) v * (1 / r)) (r * v) := by
      refine HasDerivAt.comp (h₂ := fingerEdge a₀ δ₀ q i ν) (r * v) ?_
        ((hasDerivAt_id' (r * v)).div_const r)
      rw [mul_div_cancel_left₀ _ hr.ne']
      exact (((((cosineHump_spec (1 / 4) (1 / 2)).1.differentiable (by simp)) v).const_mul
        _).const_add _).hasDerivAt
    obtain ⟨a, ha, hLa, hva⟩ := exists_velocity_of_only P.isBand
      (p := (fingerEdge a₀ δ₀ q i ν v, r * v)) hrv (hlow.diffeomorph_comp e') hpt
      (Φ := fun z => z.1 - fingerEdge a₀ δ₀ q i ν (z.2 / r))
      (hasFDerivAt_fst.sub (HasDerivAt.comp_hasFDerivAt
        (h₂ := fun y => fingerEdge a₀ δ₀ q i ν (y / r))
        (x := (fingerEdge a₀ δ₀ q i ν v, r * v)) hgd (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
      (hev.mono fun z hz hm => sub_eq_zero.2
        ((Q.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (z.1, z.2 / r)) hz.1 hz.2).1
          (by simpa [hG', mul_div_cancel₀ _ hr.ne'] using hm)))
    simp [sub_eq_zero] at hLa
    have ha2 : a.2 ≠ 0 := fun h => ha (Prod.ext (by simp [hLa, h]) h)
    rw [hℓ, hva]
    refine P.isBand.im_conj_mul_ne_zero hrv ?_
    rw [hLa]
    rw [show ℓ.1 * a.2 - ℓ.2 * (deriv (fingerEdge a₀ δ₀ q i ν) v * r⁻¹ * a.2) =
      a.2 * r⁻¹ * (ℓ.1 * r - ℓ.2 * deriv (fingerEdge a₀ δ₀ q i ν) v) by field_simp]
    exact mul_ne_zero (mul_ne_zero ha2 (inv_ne_zero hr.ne')) hne
  · -- off the box the push is the identity
    have hCc : IsClosed C :=
      ((isCompact_Icc.prod isCompact_Icc).image Q.isBand.contMDiff.continuous).isClosed
    have hfix : ∀ p ∉ C, e' p = p := fun p hp => Q.fixes p fun h => hp
      (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    have hev : ∀ᶠ φ in 𝓝 s, (⇑e' ∘ low) (Circle.exp φ) = low (Circle.exp φ) :=
      Eventually.mono ((hlow.contMDiff.continuous.comp Circle.exp.continuous).continuousAt
        |>.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds hC)) fun φ hφ => hfix _ hφ
    have he' : F.lower j u = low (Circle.exp s) := he.trans hev.self_of_nhds
    have h1 := CurveFamily.hasDerivAt_velocity (c := low)
      ((hlow.contMDiff.comp contMDiff_circleExp).of_le (by simp)) s
    have h2 := CurveFamily.hasDerivAt_velocity (c := ⇑e' ∘ low)
      (((hlow.diffeomorph_comp e').contMDiff.comp contMDiff_circleExp).of_le (by simp)) s
    rw [hev.self_of_nhds] at h2
    have hveq : velocity (⇑e' ∘ low) (Circle.exp s) = velocity low (Circle.exp s) :=
      h2.unique (h1.congr_of_eventuallyEq (hev.mono fun φ hφ => congrArg _ hφ))
    rw [hveq]
    exact F.im_lower_graph_ne_zero F.μ hgs hgp hb he'

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFingerPush

end
