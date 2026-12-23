/-
A framed cover round its poles.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.CriticalEnds
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension

/-!
# The discs round the poles

Over the complement of a large disc a framed cover consists of one disc round each pole, in which
the function is a negative power of a parameter.  The coordinate at the pole determines the
parameter.

## Main definitions

* `GromovWitten.FramedCover.IsPoleEnd`: the parametrisation of the disc.

## Main results

* `GromovWitten.FramedCover.exists_isPoleEnd`, `GromovWitten.FramedCover.IsPoleEnd.eqOn`: it exists
  and is unique.
-/

open Set Function Metric Topology Filter Bornology Manifold
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

/-- The punctured unit disc is round zero. -/
theorem ring_mem_nhdsNE : ring 0 1 ∈ 𝓝[≠] (0 : ℂ) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
    with u hu hu0 using ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩

/-- The punctured unit disc is connected. -/
theorem isPreconnected_ring : IsPreconnected (ring 0 1) := by
  rw [show ring 0 1 = ball (0 : ℂ) 1 \ {0} by ext w; simp [ring, norm_pos_iff, and_comm]]
  exact Necks.isPreconnected_sdiff_finite (convex_ball _ _) isOpen_ball (finite_singleton 0)

/-- Multiplication keeps the punctured neighbourhoods of zero. -/
theorem tendsto_mul_nhdsNE {ζ : ℂ} (hζ : ζ ≠ 0) : Tendsto (fun u => ζ * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero ζ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu using mul_ne_zero hζ hu

namespace FramedCover

variable (C : FramedCover b w)

/-- A parametrisation of a punctured disc round the pole `i`, in which the function is `R / u ^ w`
and the coordinate begins with `c * u`. -/
structure IsPoleEnd (R c : ℂ) (i : Fin n) (A : ℂ → C.body) : Prop where
  continuousOn : ContinuousOn A (ring 0 1)
  apply : ∀ u ∈ ring 0 1, C.toFun (A u) = R / u ^ w i
  tendsto : Tendsto (fun u => (A u : C.carrier)) (𝓝[≠] 0) (𝓝 (C.pole i))
  tendsto_coord : Tendsto (fun u => C.coord i (A u) / u) (𝓝[≠] 0) (𝓝 c)

/-- The function is large near a pole. -/
theorem tendsto_toFun (i : Fin n) : Tendsto C.toFun (𝓝[≠] C.pole i) (cobounded ℂ) := by
  refine ((tendsto_cobounded_of_meromorphicOrderAt_neg (C.order_pole_neg i)).comp
    (tendsto_chartAt_punctured _)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ (C.pole i)).open_source.mem_nhds
    (mem_chart_source ℂ _))] with y hy
  simp [(chartAt ℂ (C.pole i)).left_inv hy]

/-- **The discs round the poles.** -/
theorem exists_isPoleEnd {R : ℝ} (hR : 0 < R) (hb : ∀ j, ‖b j‖ < R) {c : Fin n → ℂ}
    (hc : ∀ i, R * c i ^ w i = 1) :
    ∃ A : Fin n → ℂ → C.body, IsPowerEnds C.proj (fun v => R / v) w A ∧
      ∀ i, C.IsPoleEnd R (c i) i (A i) ∧
        ∀ᶠ x in 𝓝[≠] C.pole i, ∃ u ∈ ring 0 1, (A i u : C.carrier) = x := by
  classical
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have : Nonempty C.carrier := C.connectedSpace.toNonempty
  set F : C.carrier → ℂ := fun x => if x ∈ range C.pole then 0 else R / C.toFun x
  set S : Set C.carrier := ((range C.pole)ᶜ ∩ C.toFun ⁻¹' {0})ᶜ
  have hS : IsOpen S := (C.isCompact_preimage isCompact_singleton).isClosed.isOpen_compl
  have hFp : ∀ i, F (C.pole i) = 0 := fun i => if_pos ⟨i, rfl⟩
  have hFn : ∀ x ∉ range C.pole, F x = R / C.toFun x := fun x hx => if_neg hx
  have hSne : ∀ x ∈ S, x ∉ range C.pole → C.toFun x ≠ 0 := fun x hx hxp h => hx ⟨hxp, h⟩
  have hev : ∀ x ∉ range C.pole, F =ᶠ[𝓝 x] fun y => R / C.toFun y := fun x hx =>
    eventually_of_mem ((finite_range C.pole).isClosed.isOpen_compl.mem_nhds hx) hFn
  have hpunct : ∀ i, ∀ᶠ y in 𝓝[≠] C.pole i, y ∉ range C.pole := fun i => by
    have h : (range C.pole \ {C.pole i})ᶜ ∈ 𝓝 (C.pole i) :=
      ((finite_range C.pole).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with y hy hyi hyp
      using hy ⟨hyp, hyi⟩
  have hdiff' : ∀ x ∉ range C.pole, C.toFun x ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
    fun x hx hx0 => ((show DifferentiableAt ℂ (fun z : ℂ => R / z) (C.toFun x) by
      fun_prop (disch := exact hx0)).mdifferentiableAt.comp x
        (C.mdifferentiableAt hx)).congr_of_eventuallyEq (hev x hx)
  have hdiff : ∀ x ∈ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x := by
    intro x hx
    by_cases hxp : x ∈ range C.pole
    · obtain ⟨i, rfl⟩ := hxp
      refine mdifferentiableAt_of_eventually (continuousAt_iff_punctured_nhds.2 ?_) ?_
      · have h := (tendsto_inv₀_cobounded.comp (C.tendsto_toFun i)).const_mul (R : ℂ)
        rw [mul_zero, ← hFp i] at h
        refine h.congr' ?_
        filter_upwards [hpunct i] with y hy
        rw [hFn y hy, div_eq_mul_inv, comp_apply]
      · filter_upwards [hpunct i, (C.tendsto_toFun i).eventually_ne_cobounded 0]
          with y hy hy0 using hdiff' y hy hy0
    · exact hdiff' x hxp (hSne x hx hxp)
  obtain ⟨m, k, A, hk, hFA, hAd, hAi, hAdisj, hAU⟩ := exists_discs hS
    (fun x hx => (hdiff x hx).mdifferentiableWithinAt)
    (fun x hx hxr => by
      have hxp : x ∉ range C.pole := by
        rintro ⟨i, rfl⟩
        exact ne_zero_of_mem_ring le_rfl hxr (hFp i)
      have hx0 := hSne x hx hxp
      have hxb : C.toFun x ∉ range b := by
        rintro ⟨j, hj⟩
        have h := hxr.2
        rw [hFn x hxp, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
          div_lt_one (norm_pos_iff.2 hx0), ← hj] at h
        exact (hb j).not_gt h
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ
        (C.isLocalDiffeomorphAt hxp hxb) (isLocalDiffeomorphAt_of_deriv_ne_zero
          (h := fun z : ℂ => R / z) ?_ ?_)) (hev x hxp).symm
      · filter_upwards [isOpen_ne.mem_nhds hx0] with z hz
        exact contDiffAt_const.div contDiffAt_id hz
      · simp [div_eq_mul_inv, hx0, hRC])
    (fun x hx hx0 hev' => by
      have hxp : x ∈ range C.pole := by
        by_contra h
        rw [hFn x h, div_eq_zero_iff] at hx0
        exact hx0.elim hRC (hSne x hx h)
      obtain ⟨i, rfl⟩ := hxp
      have := (tendsto_chartAt_symm_punctured (C.pole i)).neBot
      obtain ⟨y, hy, hy0, hy'⟩ := ((hpunct i).and
        (((C.tendsto_toFun i).eventually_ne_cobounded 0).and
          (hev'.filter_mono nhdsWithin_le_nhds))).exists
      rw [hFp, hFn y hy, div_eq_zero_iff] at hy'
      exact hy'.elim hRC hy0)
    (fun K hK hKc => by
      have hS' : IsClosed ((range C.pole)ᶜ ∩ C.toFun ⁻¹' ball 0 R)ᶜ := by
        refine (ContinuousOn.isOpen_inter_preimage (fun x hx => ?_)
          (finite_range C.pole).isClosed.isOpen_compl isOpen_ball).isClosed_compl
        exact (C.mdifferentiableAt hx).continuousAt.continuousWithinAt
      have hSS : ((range C.pole)ᶜ ∩ C.toFun ⁻¹' ball 0 R)ᶜ ⊆ S := fun x hx hx' =>
        hx ⟨hx'.1, by rw [mem_preimage, show C.toFun x = 0 from hx'.2]; exact mem_ball_self hR⟩
      convert (ContinuousOn.preimage_isClosed_of_isClosed (fun x hx =>
        (hdiff x (hSS hx)).continuousAt.continuousWithinAt) hS' hKc.isClosed).isCompact using 1
      ext x
      refine ⟨fun hx => ⟨fun hx' => ?_, hx.2⟩, fun hx => ⟨hSS hx.1, hx.2⟩⟩
      have h := mem_ball_zero_iff.1 (hK hx.2)
      have h' := mem_ball_zero_iff.1 hx'.2
      rw [hFn x hx'.1, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
        div_lt_one (norm_pos_iff.2 (hSne x hx.1 hx'.1))] at h
      exact h.not_gt h')
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hball : ∀ {u : ℂ}, u ∈ ring 0 1 → u ∈ ball (0 : ℂ) 1 := fun hu => mem_ball_zero_iff.2 hu.2
  have hAS : ∀ a, ∀ u ∈ ball (0 : ℂ) 1, A a u ∈ S := fun a u hu =>
    (hAU.subset (mem_iUnion.2 ⟨a, u, hu, rfl⟩)).1
  have hAp : ∀ a, ∀ u ∈ ring 0 1, A a u ∉ range C.pole := by
    rintro a u hu ⟨i, hi⟩
    have h := hFA a u (hball hu)
    rw [← hi, hFp] at h
    exact ne_zero_of_mem_ring le_rfl hu (eq_zero_of_pow_eq_zero h.symm)
  have hAf : ∀ a, ∀ u ∈ ring 0 1, C.toFun (A a u) = R / u ^ k a := fun a u hu => by
    have h := hFA a u (hball hu)
    rw [hFn _ (hAp a u hu)] at h
    rw [← h, div_div_cancel₀ hRC]
  -- the centres are the poles
  have hτ : ∀ i, ∃ a, A a 0 = C.pole i := fun i => by
    obtain ⟨a, u, hu, ha⟩ := mem_iUnion.1 (hAU.symm.subset
      (show C.pole i ∈ _ from ⟨fun h => h.1 ⟨i, rfl⟩, by rw [mem_preimage, hFp]; exact h0⟩))
    have h := hFA a u hu
    rw [ha, hFp] at h
    exact ⟨a, by rw [← ha, eq_zero_of_pow_eq_zero h.symm]⟩
  choose τ hτ using hτ
  have hτs : ∀ a, ∃ i, τ i = a := fun a => by
    have ha : A a 0 ∈ range C.pole := by
      by_contra h
      have h1 := hFA a 0 h0
      rw [hFn _ h, zero_pow (hk a).ne', div_eq_zero_iff] at h1
      exact h1.elim hRC (hSne _ (hAS a 0 h0) h)
    obtain ⟨i, hi⟩ := ha
    refine ⟨i, ?_⟩
    by_contra hne
    exact disjoint_left.1 (hAdisj hne) ⟨0, h0, hτ i⟩ ⟨0, h0, hi.symm⟩
  have hkw : ∀ i, k (τ i) = w i := fun i => by
    have h := order_comp_isLocalDiffeomorphAt (hAd (τ i) 0 h0) C.toFun
    rw [hτ, C.isSimpleCover.order_mark, order_eq_of_zpow (k := -(k (τ i) : ℤ)) hRC,
      WithTop.coe_inj] at h
    · omega
    · filter_upwards [ring_mem_nhdsNE] with u hu
      rw [comp_apply, hAf _ u hu, zpow_neg, zpow_natCast, div_eq_mul_inv]
  -- the coordinate in the parameter
  have hA0 : ∀ i, Tendsto (A (τ i)) (𝓝[≠] 0) (𝓝[≠] C.pole i) := fun i => by
    refine tendsto_nhdsWithin_iff.2 ⟨hτ i ▸ (hAd (τ i) 0 h0).contMDiffAt.continuousAt.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [ring_mem_nhdsNE] with u hu hu' using hAp _ u hu ⟨i, hu'.symm⟩
  have hζ : ∀ i, ∃ ζ : ℂ, ζ ^ w i = 1 ∧
      Tendsto (fun u => C.coord i (A (τ i) (ζ * u)) / u) (𝓝[≠] 0) (𝓝 (c i)) := fun i => by
    have hord : meromorphicOrderAt (C.coord i ∘ A (τ i)) 0 = ((1 : ℤ) : WithTop ℤ) :=
      (order_comp_isLocalDiffeomorphAt (hAd (τ i) 0 h0) (C.coord i)).trans
        (by rw [hτ]; exact C.order_coord i)
    obtain ⟨g, hg, hg0, hgA⟩ := (meromorphicOrderAt_eq_int_iff
      (meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hord]; exact one_ne_zero))).1 hord
    have hgw : R * g 0 ^ w i = 1 := by
      refine tendsto_nhds_unique ((((hg.continuousAt.pow (w i)).const_mul (R : ℂ)).mono_left
        nhdsWithin_le_nhds).congr' ?_) ((C.tendsto_coord i).comp (hA0 i))
      filter_upwards [hgA, ring_mem_nhdsNE] with u hu hu'
      have hu0 := ne_zero_of_mem_ring le_rfl hu'
      rw [comp_apply] at hu
      rw [comp_apply, hAf _ u hu', hu, hkw, sub_zero, zpow_one, smul_eq_mul, mul_pow,
        Pi.pow_apply]
      field_simp
    have hζ1 : (c i / g 0) ^ w i = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hg0)]
      exact mul_left_cancel₀ hRC ((hc i).trans hgw.symm)
    refine ⟨c i / g 0, hζ1, ?_⟩
    set ζ := c i / g 0
    have hζ0 : ζ ≠ 0 := fun h => by
      rw [h, zero_pow (C.isSimpleCover.pos i).ne'] at hζ1
      exact zero_ne_one hζ1
    have hmul := tendsto_mul_nhdsNE hζ0
    have hlim := (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hmul |>.const_mul ζ
    rw [div_mul_cancel₀ _ hg0] at hlim
    refine hlim.congr' ?_
    filter_upwards [hmul.eventually hgA, self_mem_nhdsWithin] with u hu (hu0 : u ≠ 0)
    rw [comp_apply] at hu
    rw [hu, sub_zero, zpow_one, smul_eq_mul, comp_apply]
    field_simp
  choose ζ hζ hζc using hζ
  have hζn : ∀ i, ‖ζ i‖ = 1 := fun i =>
    Complex.norm_eq_one_of_pow_eq_one (hζ i) (C.isSimpleCover.pos i).ne'
  have hζr : ∀ i {u : ℂ}, u ∈ ring 0 1 → ζ i * u ∈ ring 0 1 := fun i u hu => by
    rw [ring, mem_ofPred, norm_mul, hζn, one_mul]
    exact hu
  have hbody : ∀ i, ∀ u ∈ ring 0 1, A (τ i) (ζ i * u) ∈ C.body := fun i u hu => by
    refine ⟨hAp _ _ (hζr i hu), ?_⟩
    rintro ⟨j, hj⟩
    have h := (pow_mem_ring_iff (hk (τ i))).2 (hζr i hu)
    have h1 := hb j
    rw [hj, hAf _ _ (hζr i hu), norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_iff₀ h.1] at h1
    nlinarith [h.2]
  set A' : Fin n → ℂ → C.body := fun i u =>
    if h : A (τ i) (ζ i * u) ∈ C.body then ⟨_, h⟩ else Classical.arbitrary _
  have hA' : ∀ i, ∀ u ∈ ring 0 1, (A' i u : C.carrier) = A (τ i) (ζ i * u) := fun i u hu => by
    simp only [A', dif_pos (hbody i u hu)]
  have hcont : ∀ i, ContinuousOn (A' i) (ring 0 1) := fun i => by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr (f := fun u =>
      A (τ i) (ζ i * u)) (fun u hu => ?_) (hA' i))
    exact ((hAd _ _ (hball (hζr i hu))).contMDiffAt.continuousAt.comp (by fun_prop)
      : ContinuousAt (A (τ i) ∘ fun u => ζ i * u) u).continuousWithinAt
  have happly : ∀ i, ∀ u ∈ ring 0 1, C.toFun (A' i u) = R / u ^ w i := fun i u hu => by
    rw [hA' i u hu, hAf _ _ (hζr i hu), hkw, mul_pow, hζ, one_mul]
  have hexists : ∀ i, ∀ u ∈ ring 0 1, ∃ v ∈ ring 0 1, (A' i v : C.carrier) = A (τ i) u := by
    intro i u hu
    have hζ0 : ζ i ≠ 0 := fun h0 => by simpa [h0] using hζn i
    have hu' : (ζ i)⁻¹ * u ∈ ring 0 1 := by
      rw [ring, mem_ofPred, norm_mul, norm_inv, hζn, inv_one, one_mul]
      exact hu
    exact ⟨_, hu', (hA' i _ hu').trans (by rw [mul_inv_cancel_left₀ hζ0])⟩
  refine ⟨A', ⟨C.isSimpleCover.pos, happly, hcont, fun i u hu v hv h => ?_, fun i i' hii => ?_,
    fun y hy => ?_⟩, fun i => ⟨⟨hcont i, happly i, ?_, ?_⟩, ?_⟩⟩
  · have h1 := hAi _ (hball (hζr i hu)) (hball (hζr i hv)) (by rw [← hA' i u hu, ← hA' i v hv, h])
    exact mul_left_cancel₀ (fun h0 => by simpa [h0] using hζn i) h1
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    refine disjoint_left.1 (hAdisj fun h' => hii (C.injective_pole ((hτ i).symm.trans
      ((congrArg (A · 0) h').trans (hτ i')))))
      ⟨_, hball (hζr i hu), rfl⟩ ⟨_, hball (hζr i' hv), ?_⟩
    rw [← hA' i u hu, ← hA' i' v hv, h]
  · obtain ⟨v, hv, hvy⟩ := hy
    have hvy : R / v = C.toFun y := hvy
    have hFy : F y = v := by rw [hFn _ y.2.1, ← hvy, div_div_cancel₀ hRC]
    have hyS : (y : C.carrier) ∈ S := fun h => by
      rw [show C.toFun y = 0 from h.2, div_eq_zero_iff] at hvy
      exact hvy.elim hRC (ne_zero_of_mem_ring le_rfl hv)
    obtain ⟨a, u, hu, hay⟩ := mem_iUnion.1 (hAU.symm.subset (show (y : C.carrier) ∈ _ from
      ⟨hyS, by rw [mem_preimage, hFy]; exact hball hv⟩))
    obtain ⟨i, rfl⟩ := hτs a
    have hu' : u ∈ ring 0 1 := (pow_mem_ring_iff (hk (τ i))).1 (by
      rw [← hFA _ u hu, hay, hFy]
      exact hv)
    obtain ⟨v, hv, hvA⟩ := hexists i u hu'
    exact ⟨i, v, hv, Subtype.ext (hvA.trans hay)⟩
  · have h : Tendsto (fun u => ζ i * u) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _)
    refine (((hAd (τ i) 0 h0).contMDiffAt.continuousAt.tendsto.comp h).mono_left
      nhdsWithin_le_nhds).congr' ?_ |>.trans (by rw [hτ])
    filter_upwards [ring_mem_nhdsNE] with u hu using (hA' i u hu).symm
  · refine (hζc i).congr' ?_
    filter_upwards [ring_mem_nhdsNE] with u hu
    rw [hA' i u hu]
  · have hd : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (A (τ i)) (ball 0 1) := fun v => hAd _ v v.2
    have h1 := image_mem_map (m := A (τ i)) (isOpen_ball.mem_nhds h0)
    rw [hd.isLocalHomeomorphOn.map_nhds_eq h0, hτ] at h1
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin]
    rintro _ ⟨u, hu, rfl⟩ hu0
    exact hexists i u ⟨norm_pos_iff.2 fun h => hu0 (by rw [h, hτ]; rfl), mem_ball_zero_iff.1 hu⟩

variable {C}

/-- **The parametrisation is unique.** -/
theorem IsPoleEnd.eqOn {R c : ℂ} {i : Fin n} (hR : R ≠ 0) (hc : c ≠ 0) {A A' : ℂ → C.body}
    (hA : C.IsPoleEnd R c i A) (hA' : C.IsPoleEnd R c i A')
    (h : ∀ᶠ x in 𝓝[≠] C.pole i, ∃ u ∈ ring 0 1, (A u : C.carrier) = x) :
    EqOn A' A (ring 0 1) := by
  have hlim : Tendsto (fun u => (A' u : C.carrier)) (𝓝[≠] 0) (𝓝[≠] C.pole i) :=
    tendsto_nhdsWithin_iff.2 ⟨hA'.tendsto, Eventually.of_forall fun u hu => (A' u).2.1 ⟨i, hu.symm⟩⟩
  obtain ⟨u₀, ⟨v, hv, hvu⟩, hu₀⟩ := ((hlim.eventually h).and ring_mem_nhdsNE).exists
  have hw : w i ≠ 0 := (C.isSimpleCover.pos i).ne'
  have hu₀0 := ne_zero_of_mem_ring le_rfl hu₀
  obtain ⟨ζ, rfl⟩ : ∃ ζ, v = ζ * u₀ := ⟨v / u₀, (div_mul_cancel₀ _ hu₀0).symm⟩
  have hζ : ζ ^ w i = 1 := by
    have h1 := congrArg C.toFun hvu
    rw [hA.apply _ hv, hA'.apply _ hu₀, mul_pow, div_eq_div_iff
      (by simpa [mul_pow] using pow_ne_zero (w i) (ne_zero_of_mem_ring le_rfl hv))
      (pow_ne_zero _ hu₀0)] at h1
    exact mul_right_cancel₀ (pow_ne_zero (w i) hu₀0)
      (by rw [one_mul]; exact (mul_left_cancel₀ hR h1).symm)
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hw
  have hζr : ∀ {u : ℂ}, u ∈ ring 0 1 → ζ * u ∈ ring 0 1 := fun {u} hu => by
    rw [ring, mem_ofPred, norm_mul, hζn, one_mul]
    exact hu
  have heq : EqOn A' (fun u => A (ζ * u)) (ring 0 1) := by
    refine C.isCoveringMap_proj.eqOn_of_comp_eqOn isPreconnected_ring hA'.continuousOn
      (hA.continuousOn.comp (by fun_prop) fun _ => hζr) (fun u hu => Subtype.ext ?_) hu₀
      (Subtype.ext hvu.symm)
    exact (hA'.apply u hu).trans (by rw [← one_mul (u ^ w i), ← hζ, ← mul_pow]
                                     exact (hA.apply _ (hζr hu)).symm)
  have hζ1 : ζ = 1 := by
    have hζ0 : ζ ≠ 0 := fun h0 => by simp [h0] at hζn
    have h1 := (hA.tendsto_coord.comp (tendsto_mul_nhdsNE hζ0)).const_mul ζ
    refine mul_right_cancel₀ hc (tendsto_nhds_unique (h1.congr' ?_) hA'.tendsto_coord |>.trans
      (one_mul c).symm)
    filter_upwards [ring_mem_nhdsNE] with u hu
    have hu0 := ne_zero_of_mem_ring le_rfl hu
    rw [heq hu, comp_apply]
    field_simp
  simpa [hζ1] using heq

end FramedCover

end GromovWitten
