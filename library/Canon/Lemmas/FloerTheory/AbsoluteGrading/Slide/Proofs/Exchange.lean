/-
A diffeomorphism that exchanges two circles of a system and fixes a point.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.TwistAction
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.EndGerms
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.PlaneExchange
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap

/-!
# Exchanging two circles of a system

Two bands about circles of a system on a surface, each with one side in each of two disjoint
connected regions, are exchanged by a diffeomorphism that keeps the regions and is the identity
outside them and the two circles and near a point off them.  Cut along the system the surface is a
plane with punctures, in which each region with two of the punctures is connected.

## Main results

* `FloerTheory.AbsoluteGrading.exists_exchange`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

open Canon (coreCompl coreSide)
open Canon.AxisPunctures (complement)

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]

/-- An open set which contains the core of a band contains a band of small width. -/
theorem exists_band_mapsTo {b : ℝ × ℝ → T} (hb : Canon.IsAnnularBand (𝓡 2) b) {O : Set T}
    (hO : IsOpen O) (h : ∀ t, b (t, 0) ∈ O) :
    ∃ ε > 0, ∀ t u : ℝ, |u| < ε → b (t, u) ∈ O := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, b (t, u) ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hb.contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_mem (hO.mem_nhds (h t))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun t u hu => ?_⟩
  rw [← Int.fract_add_floor t, hb.apply_add_int]
  exact hball (by simpa using hu) _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- A diffeomorphism carries bands to bands. -/
theorem isAnnularBand_comp {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T) {b : ℝ × ℝ → S} (hb : Canon.IsAnnularBand 𝓘(ℝ, ℂ) b) :
    Canon.IsAnnularBand (𝓡 2) (d ∘ b) :=
  ⟨d.contMDiff.comp hb.contMDiff, fun x s => congrArg d (hb.periodic x s),
    fun p q h => hb.injective_mod p q (d.injective h), fun q => by
      rw [mfderiv_comp q (d.mdifferentiable (by simp) _)
        (hb.contMDiff.mdifferentiableAt (by simp))]
      exact ((d.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp (hb.bijective_mfderiv q)⟩

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}

/-- **Two circles of a system exchanged.**  The bands are about the circles of a system; the sides
of two of them lie in two disjoint connected open sets off the system and the point `w`.  An
orientation preserving diffeomorphism, the identity near `w` and off the two sets and the two
cores, keeps each set and interchanges the two bands near their cores up to one sign of the
angle. -/
theorem exists_exchange (hS : Surface.IsOfType S n 0 0) {b₀ : Fin n → ℝ × ℝ → S}
    (hb₀ : ∀ i, Canon.IsAnnularBand 𝓘(ℝ, ℂ) (b₀ i))
    (hbd₀ : Pairwise (Disjoint on fun i => range (b₀ i)))
    (hconn : IsPreconnected {y | ∀ i t, b₀ i (t, 0) ≠ y}) {w : S}
    (hw : ∀ i t, b₀ i (t, 0) ≠ w) {ix : Bool → Fin n} (hix : Injective ix) {P : Bool → Set S}
    (hPo : ∀ s, IsOpen (P s)) (hPc : ∀ s, IsPreconnected (P s))
    (hPd : Disjoint (P true) (P false)) (hPγ : ∀ s i t, b₀ i (t, 0) ∉ P s)
    (hPw : ∀ s, w ∉ P s) {ε : Bool → ℝ} (hε : ∀ t, 0 < ε t)
    (hside : ∀ (t s : Bool) (x u : ℝ), 0 < u → u < ε t →
      b₀ (ix t) (x, coreSide s * u) ∈ P s) :
    ∃ (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (η : ℤˣ) (r : ℝ), 0 < r ∧
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det) ∧ e =ᶠ[𝓝 w] id ∧
      (∀ y, (∀ s, y ∉ P s) → (∀ t x, b₀ (ix t) (x, 0) ≠ y) → e y = y) ∧
      (∀ s y, e y ∈ P s ↔ y ∈ P s) ∧
      ∀ (t : Bool) (x u : ℝ), |u| < r →
        e (b₀ (ix t) (x, u)) = b₀ (ix (!t)) (((η : ℤ) : ℝ) * x, u) := by
  classical
  obtain ⟨T, d, _, hcard⟩ := FloerAnalysis.MOV.exists_closedSurface_diffeomorph S hS
  set b : Fin n → ℝ × ℝ → T.carrier := fun i => d ∘ b₀ i with hbdef
  have hb : ∀ i, Canon.IsAnnularBand (𝓡 2) (b i) := fun i => isAnnularBand_comp d (hb₀ i)
  have hbd : Pairwise (Disjoint on fun i => range (b i)) := fun i l hil => by
    simp only [Function.onFun, hbdef, range_comp]
    exact disjoint_image_of_injective d.injective (hbd₀ hil)
  have hoff : ∀ y, (∀ i t, b₀ i (t, 0) ≠ y) ↔ d y ∈ coreCompl b := fun y => by
    simp [coreCompl, hbdef]
  have hb'P : ∀ (t s : Bool) (x u : ℝ), 0 < u → u < ε t →
      b (ix t) (x, coreSide s * u) ∈ d '' P s := fun t s x u hu hu' =>
    ⟨_, hside t s x u hu hu', rfl⟩
  -- the model
  have hn : 0 < n := (ix true).pos
  have hconnT : IsConnected (coreCompl b) := by
    have h : coreCompl b = d '' {y | ∀ i t, b₀ i (t, 0) ≠ y} := by
      refine Subset.antisymm (fun y hy => ⟨d.symm y, (hoff _).2 ?_, d.apply_symm_apply y⟩) ?_
      · rwa [d.apply_symm_apply]
      · rintro _ ⟨y, hy, rfl⟩
        exact (hoff y).1 hy
    rw [h]
    exact ⟨⟨d w, mem_image_of_mem d hw⟩, hconn.image _ d.continuous.continuousOn⟩
  obtain ⟨M, -⟩ := Canon.exists_planarModel hb hbd hconnT hcard
    (Fintype.equivOfCardEq (α := Fin n × Bool) (β := Option (Fin (2 * n - 1)))
      (by simp; omega))
  set c : ℂ := M.invFun (d w)
  have hdw : d w ∈ coreCompl b := (hoff w).1 hw
  have hc : c ∈ complement (2 * n - 1) := M.mapsTo_invFun hdw
  set p : Fin n × Bool → ℂ := fun k => endValue c (M.endEquiv k)
  have hp : Injective p := (injective_endValue hc).comp M.endEquiv.injective
  have hpr : range p = range (endValue (n := 2 * n - 1) c) := M.endEquiv.surjective.range_comp (endValue c)
  set U : Set ℂ := (range p)ᶜ
  have hUo : IsOpen U := (finite_range p).isClosed.isOpen_compl
  -- the chart and its inverse
  set G : T.carrier → ℂ := fun y => (M.invFun y - c)⁻¹ with hG
  set F : ℂ → T.carrier := fun z => M.toFun (c + z⁻¹) with hF
  have hU0 : ∀ z ∈ U, z ≠ 0 ∧ c + z⁻¹ ∈ complement (2 * n - 1) := fun z hz => by
    have hz0 : z ≠ 0 := fun h => hz (hpr ▸ ⟨none, h.symm⟩)
    refine ⟨hz0, fun j hj => hz (hpr ▸ ⟨some j, ?_⟩)⟩
    show (((j : ℕ) : ℂ) - c)⁻¹ = z
    rw [← hj]
    simp
  have hFm : ∀ z ∈ U, F z ∈ coreCompl b ∧ G (F z) = z := fun z hz => by
    refine ⟨M.mapsTo_toFun (hU0 z hz).2, ?_⟩
    simp only [hG, hF, M.leftInvOn (hU0 z hz).2]
    simp
  have hinvne : ∀ y ∈ coreCompl b, y ≠ d w → M.invFun y ≠ c := fun y hy hne he =>
    hne (by rw [← M.rightInvOn hy, he, M.rightInvOn hdw])
  have hGm : ∀ y ∈ coreCompl b, y ≠ d w → G y ∈ U ∧ F (G y) = y := fun y hy hne => by
    refine ⟨fun h => ?_, ?_⟩
    · rw [hpr] at h
      exact (mem_range_endValue_iff _).1 h _ (M.mapsTo_invFun hy) (hinvne y hy hne) rfl
    · simp only [hG, hF, inv_inv, add_sub_cancel]
      exact M.rightInvOn hy
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ F U := fun z hz =>
    ((M.contMDiffOn_toFun.contMDiffAt (Canon.AxisPunctures.isOpen_complement.mem_nhds
      (hU0 z hz).2)).comp z
        (contDiffAt_const.add (contDiffAt_id.inv (hU0 z hz).1)).contMDiffAt).contMDiffWithinAt
  have hGs : ∀ y ∈ coreCompl b, y ≠ d w → ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ G y := fun y hy hne =>
    ((contDiffAt_id.sub contDiffAt_const).inv
      (sub_ne_zero.2 (hinvne y hy hne))).contMDiffAt.comp (f := M.invFun) y
        (M.contMDiffOn_invFun.contMDiffAt ((Canon.isOpen_coreCompl hb).mem_nhds hy))
  -- the regions with their two punctures
  have hPm : ∀ s, ∀ y ∈ P s, d y ∈ coreCompl b ∧ d y ≠ d w := fun s y hy =>
    ⟨(hoff y).1 fun i t h => hPγ s i t (h ▸ hy),
      d.injective.ne fun h => hPw s (h ▸ hy)⟩
  set V : Bool → Set ℂ := fun s => {z ∈ U | d.symm (F z) ∈ P s} with hV
  have hVo : ∀ s, IsOpen (V s) := fun s =>
    (d.symm.continuous.comp_continuousOn hFs.continuousOn).isOpen_inter_preimage hUo (hPo s)
  have hVe : ∀ s, V s = (fun y => G (d y)) '' P s := fun s => by
    ext z
    constructor
    · rintro ⟨hz, hzP⟩
      exact ⟨_, hzP, show G (d (d.symm (F z))) = z by
        rw [d.apply_symm_apply]; exact (hFm z hz).2⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := hGm _ (hPm s y hy).1 (hPm s y hy).2
      exact ⟨h1, by rw [h2, d.symm_apply_apply]; exact hy⟩
  have hVc : ∀ s, IsPreconnected (V s) := fun s => by
    rw [hVe]
    exact (hPc s).image _ fun y hy => ((hGs _ (hPm s y hy).1 (hPm s y hy).2).continuousAt.comp
      d.continuous.continuousAt).continuousWithinAt
  choose ψ ρ hρ hψs hψd hψ0 hψv using exists_endGerm M hc
  set O : Bool → Set ℂ := fun s => V s ∪ range fun t => p (ix t, s) with hOdef
  have hpU : ∀ k, p k ∉ U := fun k h => h ⟨k, rfl⟩
  -- near its puncture each germ lies in its region
  have hgermV : ∀ t s, ∃ r > 0, ∀ v : ℂ, ‖v‖ < r → v ≠ 0 → ψ (ix t, s) v ∈ V s := fun t s => by
    refine ⟨min (ε t) (ρ (ix t, s)), lt_min (hε t) (hρ _), fun v hv hv0 => ?_⟩
    have hu : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have he := hψv (ix t, s) (Complex.arg v / (2 * π)) ‖v‖ hu (hv.trans_le (min_le_right _ _))
    rw [show (2 * π * (Complex.arg v / (2 * π)) : ℝ) = Complex.arg v by field_simp,
      Complex.norm_mul_exp_arg_mul_I] at he
    rw [he, hVe]
    obtain ⟨y, hy, hy'⟩ := hb'P t s (Complex.arg v / (2 * π)) ‖v‖ hu
      (hv.trans_le (min_le_left _ _))
    exact ⟨y, hy, by simp only [hG, hy']⟩
  have hOnhds : ∀ t s, O s ∈ 𝓝 (p (ix t, s)) := fun t s => by
    obtain ⟨r, hr, hv⟩ := hgermV t s
    have hd1 := ((hψs (ix t, s)).self_of_nhds).hasStrictFDerivAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hA : HasStrictFDerivAt (ψ (ix t, s))
        (((fderiv ℝ (ψ (ix t, s)) 0).toContinuousLinearEquivOfDetNeZero (hψd _) :
          ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) 0 := by
      rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    rw [show p (ix t, s) = ψ (ix t, s) 0 from (hψ0 _).symm, ← hA.map_nhds_eq_of_equiv, mem_map]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with v hv'
    rcases eq_or_ne v 0 with rfl | h0
    · exact Or.inr ⟨t, (hψ0 _).symm⟩
    · exact Or.inl (hv v (mem_ball_zero_iff.1 hv') h0)
  have hOo : ∀ s, IsOpen (O s) := fun s => isOpen_iff_mem_nhds.2 fun z hz => by
    rcases hz with h | ⟨t, rfl⟩
    exacts [mem_of_superset ((hVo s).mem_nhds h) subset_union_left, hOnhds t s]
  have hOc : ∀ s, IsPreconnected (O s) := fun s => by
    refine (hVc s).subset_closure subset_union_left (union_subset subset_closure ?_)
    rintro _ ⟨t, rfl⟩
    obtain ⟨r, hr, hv⟩ := hgermV t s
    show p (ix t, s) ∈ _
    rw [show p (ix t, s) = ψ (ix t, s) 0 from (hψ0 _).symm]
    refine mem_closure_of_tendsto
      ((hψs (ix t, s)).self_of_nhds.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with v hv' h0
    exact hv v (mem_ball_zero_iff.1 hv') h0
  have hOd : Disjoint (O true) (O false) := disjoint_left.2 fun z hz hz' => by
    rcases hz with h | ⟨t, rfl⟩ <;> rcases hz' with h' | ⟨t', ht'⟩
    · exact disjoint_left.1 hPd h.2 h'.2
    · exact hpU _ (ht' ▸ h.1)
    · exact hpU _ h'.1
    · exact Bool.false_ne_true (congrArg Prod.snd (hp ht'))
  obtain ⟨R, R', η, C, hR, hR', hl, hr, hC, hCO, hid, hRmem, hRe⟩ := exists_planeExchange hOo hOc hOd
    (ψ := fun t s => ψ (ix t, s)) (fun t s => hψs _) (fun t s => hψd _)
    (fun t => det_endGerm_mul_neg d hb hbd M (ix t) (fun s => hψs _) (fun s => hψd _)
      (lt_min (hρ (ix t, true)) (hρ (ix t, false))) fun s x u hu hu' =>
        hψv (ix t, s) x u hu (hu'.trans_le (by cases s <;> simp)))
    (fun s t t' h => hix (congrArg Prod.fst (hp (by simpa [hψ0] using h))))
    (fun t s => Or.inr ⟨t, (hψ0 _).symm⟩)
  -- the punctures are permuted
  set σ : Equiv.Perm (Fin n) := Equiv.swap (ix true) (ix false)
  have hσt : ∀ t, σ (ix t) = ix (!t) := fun t => by cases t <;> simp [σ]
  have hσo : ∀ i, (∀ t, i ≠ ix t) → σ i = i := fun i h =>
    Equiv.swap_apply_of_ne_of_ne (h true) (h false)
  have hpC : ∀ k : Fin n × Bool, (∀ t, k.1 ≠ ix t) → p k ∉ C := fun k hk hkC => by
    rcases hCO hkC with (h | ⟨t, ht⟩) | (h | ⟨t, ht⟩)
    exacts [hpU k h.1, hk t (congrArg Prod.fst (hp ht)).symm, hpU k h.1,
      hk t (congrArg Prod.fst (hp ht)).symm]
  have hRp : ∀ k, R (p k) = p (σ k.1, k.2) := fun k => by
    by_cases h : ∃ t, k.1 = ix t
    · obtain ⟨t, ht⟩ := h
      have h0 := (hRe t k.2).self_of_nhds 0
      simp only [Complex.ofReal_zero, zero_mul, hψ0] at h0
      show R (p k) = _
      rw [ht, hσt, show k = (ix t, k.2) from Prod.ext ht rfl]
      exact h0
    · push Not at h
      rw [hσo _ h, (hid _ (hpC k h)).1]
  have hRr : R '' range p = range p := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨_, (hRp k).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨p (σ k.1, k.2), ⟨_, rfl⟩, by simp [hRp, σ, Equiv.swap_apply_self]⟩
  have hRU : ∀ z, z ∈ U → R z ∈ U := fun z hz h => by
    rw [← hRr] at h
    exact hz ((Injective.mem_set_image hl.injective).1 h)
  have hR'U : ∀ z, z ∈ U → R' z ∈ U := fun z hz h => hz (hr z ▸ hRr ▸ mem_image_of_mem R h)
  -- the map off the cores
  let lift : (ℂ → ℂ) → T.carrier → T.carrier := fun Q y => if y = d w then y else F (Q (G y))
  obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall 0
  have hlift : ∀ Q : ℂ → ℂ, ContDiff ℝ ∞ Q → (∀ z ∈ U, Q z ∈ U) → (∀ z ∉ C, Q z = z) →
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (lift Q) (coreCompl b) ∧
      MapsTo (lift Q) (coreCompl b) (coreCompl b) ∧
      (∀ y ∈ coreCompl b, y ≠ d w → lift Q y ≠ d w ∧ G (lift Q y) = Q (G y)) ∧
      lift Q =ᶠ[𝓝 (d w)] id := by
    intro Q hQ hQU hQid
    have hval : ∀ y ∈ coreCompl b, y ≠ d w → lift Q y ≠ d w ∧ G (lift Q y) = Q (G y) := by
      intro y hy hne
      obtain ⟨h1, -⟩ := hGm y hy hne
      obtain ⟨h2, h3⟩ := hFm _ (hQU _ h1)
      have he : lift Q y = F (Q (G y)) := if_neg hne
      refine ⟨fun h => (hU0 _ (hQU _ h1)).1 ?_, by rw [he, h3]⟩
      rw [← h3, ← he, h]
      simp [hG, c]
    have hnear : lift Q =ᶠ[𝓝 (d w)] id := by
      have hinv : Tendsto M.invFun (𝓝[≠] (d w)) (𝓝[≠] c) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((M.contMDiffOn_invFun.contMDiffAt
            ((Canon.isOpen_coreCompl hb).mem_nhds hdw)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_eventually_nhds ((Canon.isOpen_coreCompl hb).mem_nhds hdw)
            |>.and self_mem_nhdsWithin |>.mono fun y hy => hinvne y hy.1 hy.2)
      have hnorm : Tendsto (fun y => ‖G y‖) (𝓝[≠] (d w)) atTop := by
        have h1 : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (eventually_nhdsWithin_of_forall fun z hz => sub_ne_zero.2 hz)
          have h : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 (c - c)) :=
            (continuous_id.sub continuous_const).tendsto c
          rw [sub_self] at h
          exact h.mono_left nhdsWithin_le_nhds
        exact (tendsto_norm_inv_nhdsNE_zero_atTop.comp (h1.comp hinv))
      rw [← nhdsNE_sup_pure]
      refine eventually_sup.2 ⟨?_, eventually_pure.2 (if_pos rfl)⟩
      filter_upwards [hnorm.eventually_gt_atTop B, self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds ((Canon.isOpen_coreCompl hb).mem_nhds hdw)]
        with y hy hne hyc
      show (if y = d w then y else F (Q (G y))) = y
      rw [if_neg (show ¬y = d w from hne), hQid _ fun h => (not_le.2 hy) (mem_closedBall_zero_iff.1 (hB h)),
        (hGm y hyc hne).2]
    refine ⟨fun y hy => ContMDiffAt.contMDiffWithinAt ?_, fun y hy => ?_, hval, hnear⟩
    · rcases eq_or_ne y (d w) with rfl | hne
      · exact contMDiffAt_id.congr_of_eventuallyEq hnear
      · refine ((hFs.contMDiffAt (hUo.mem_nhds (hQU _ (hGm y hy hne).1))).comp y
          ((hQ.contMDiff.contMDiffAt).comp y (hGs y hy hne))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hne] with z hz
        exact if_neg hz
    · rcases eq_or_ne y (d w) with rfl | hne
      · show lift Q (d w) ∈ _
        simpa [lift] using hdw
      · simpa only [lift, if_neg hne] using (hFm _ (hQU _ (hGm y hy hne).1)).1
  obtain ⟨hf, hfm, hfv, hfn⟩ := hlift R hR hRU fun z hz => (hid z hz).1
  obtain ⟨hf', hfm', hfv', -⟩ := hlift R' hR' hR'U fun z hz => (hid z hz).2
  have hinvs : ∀ Q Q' : ℂ → ℂ, LeftInverse Q' Q → (∀ y ∈ coreCompl b, y ≠ d w →
      lift Q y ≠ d w ∧ G (lift Q y) = Q (G y)) → LeftInvOn (lift Q') (lift Q) (coreCompl b) := by
    intro Q Q' hQ hval y hy
    rcases eq_or_ne y (d w) with rfl | hne
    · simp [lift]
    · show (if lift Q y = d w then _ else F (Q' (G (lift Q y)))) = y
      rw [if_neg (hval y hy hne).1, (hval y hy hne).2, hQ, (hGm y hy hne).2]
  -- near the cores
  set η' : Fin n → ℤˣ := fun i => if i = ix true ∨ i = ix false then η else 1
  have hband : ∀ i, ∀ᶠ u : ℝ in 𝓝 0, u ≠ 0 → ∀ x : ℝ,
      lift R (b i (x, u)) = b (σ i) (((η' i : ℤ) : ℝ) * x, u) := fun i => by
    -- away from the point
    obtain ⟨r, hr0, hrw⟩ := exists_band_mapsTo (hb i) (isOpen_compl_singleton (x := d w))
      fun x he => hdw i x he
    -- the germs
    have hgo : ∀ s, ∀ᶠ v : ℝ in 𝓝 0, ∀ x : ℝ,
        R (ψ (i, s) (v * Complex.exp ((2 * π * x : ℝ) * Complex.I))) =
          ψ (σ i, s) (v * Complex.exp ((2 * π * ((η' i : ℤ) * x) : ℝ) * Complex.I)) := by
      intro s
      by_cases h : ∃ t, i = ix t
      · obtain ⟨t, rfl⟩ := h
        have hη : η' (ix t) = η := if_pos (by cases t <;> simp)
        simpa only [hη, hσt] using hRe t s
      · push Not at h
        have hη : η' i = 1 := if_neg (by simp [h true, h false])
        have hn : ∀ᶠ z in 𝓝 (ψ (i, s) 0), R z = z := by
          rw [hψ0]
          exact (hC.isClosed.isOpen_compl.eventually_mem (hpC (i, s) h)).mono fun z hz => (hid z hz).1
        obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1
          ((hψs (i, s)).self_of_nhds.continuousAt.eventually hn)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr'] with v hv x
        rw [hσo i h, hη]
        simp only [Units.val_one, Int.cast_one, one_mul]
        refine hball' ?_
        rw [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
        simpa using hv
    obtain ⟨r₁, hr₁, hgo'⟩ := Metric.eventually_nhds_iff.1 ((hgo true).and (hgo false))
    have hpos : 0 < min (min r r₁) (min (min (ρ (i, true)) (ρ (i, false)))
        (min (ρ (σ i, true)) (ρ (σ i, false)))) := by
      simp [hr0, hr₁, hρ]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with u hu hu0 x
    simp only [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hu
    obtain ⟨⟨hur, hur1⟩, ⟨hu1, hu2⟩, hu3, hu4⟩ := hu
    set v : ℝ := |u|
    have hv0 : 0 < v := abs_pos.2 hu0
    obtain ⟨s, hs⟩ : ∃ s, u = coreSide s * v := by
      rcases le_total 0 u with h | h
      exacts [⟨true, by simp [coreSide, v, abs_of_nonneg h]⟩,
        ⟨false, by simp [coreSide, v, abs_of_nonpos h]⟩]
    have hρi : v < ρ (i, s) ∧ v < ρ (σ i, s) := by cases s <;> exact ⟨by assumption, by assumption⟩
    have hmem : ∀ l y, b l (y, u) ∈ coreCompl b := fun l y =>
      Canon.apply_mem_coreCompl hb hbd l (q := (y, u)) hu0
    show (if b i (x, u) = d w then _ else F (R (G (b i (x, u))))) = _
    rw [if_neg (show ¬b i (x, u) = d w from hrw x u hur)]
    have e1 := hψv (i, s) x v hv0 hρi.1
    have e2 := hψv (σ i, s) ((η' i : ℤ) * x) v hv0 hρi.2
    rw [← hs] at e1 e2
    have e3 : R (ψ (i, s) (v * Complex.exp ((2 * π * x : ℝ) * Complex.I))) =
        ψ (σ i, s) (v * Complex.exp ((2 * π * ((η' i : ℤ) * x) : ℝ) * Complex.I)) := by
      have h := hgo' (y := v) (by simpa [v] using hur1)
      cases s
      exacts [h.2 x, h.1 x]
    rw [show G (b i (x, u)) = _ from e1.symm, e3, e2]
    simp only [hF, inv_inv, add_sub_cancel]
    exact M.rightInvOn (hmem _ _)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hband)
  have hσc : coreCompl (fun i => b (σ i)) = coreCompl b := by
    ext y
    exact σ.forall_congr_left (p := fun i => ∀ t, b i (t, 0) ≠ y) |>.symm.trans Iff.rfl
  obtain ⟨φ, hφf, hφe⟩ := Canon.exists_diffeomorph_of_coreCompl (e' := fun i => b (σ i))
    (f := lift R) (f' := lift R') hb hbd (fun i => hb _) (hbd.comp_of_injective σ.injective) hf
    (hσc.symm ▸ hf') (hσc.symm ▸ hfm) (hσc.symm ▸ hfm') (hinvs R R' hl hfv)
    (hσc.symm ▸ hinvs R' R hr hfv') η' hδ
    fun i x u hu hu' => hδb (by simpa using hu') i (abs_pos.1 hu) x
  set e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := (d.trans φ).trans d.symm
  have he : ∀ y, e y = d.symm (φ (d y)) := fun y => rfl
  have hnear : e =ᶠ[𝓝 w] id := by
    filter_upwards [d.continuous.continuousAt.eventually
      (hfn.and ((Canon.isOpen_coreCompl hb).mem_nhds hdw))] with y hy
    rw [he, hφf hy.2, hy.1]
    exact d.symm_apply_apply y
  have hP : ∀ s y, e y ∈ P s ↔ y ∈ P s := fun s => by
    -- the map keeps the part off the cores in each set, and so does its inverse
    have hCP : ∀ s, ∀ z ∈ U, z ∈ O s ↔ d.symm (F z) ∈ P s := fun s z hz =>
      ⟨fun h => h.elim (fun h' => h'.2) fun ⟨t, ht⟩ => absurd hz (ht ▸ hpU _), fun h => Or.inl ⟨hz, h⟩⟩
    have hRO : ∀ s, ∀ z, R z ∈ O s ↔ z ∈ O s := hRmem
    have hkey : ∀ y, d y ∈ coreCompl b → (e y ∈ P s ↔ y ∈ P s) := fun y hy => by
      rw [he, hφf hy]
      rcases eq_or_ne (d y) (d w) with hw' | hne
      · rw [show lift R (d y) = d y from if_pos hw', d.symm_apply_apply]
      · obtain ⟨hGU, hFG⟩ := hGm _ hy hne
        rw [show lift R (d y) = F (R (G (d y))) from if_neg hne, ← hCP s _ (hRU _ hGU), hRO,
          hCP s _ hGU, hFG, d.symm_apply_apply]
    intro y
    by_cases hy : d y ∈ coreCompl b
    · exact hkey y hy
    · simp only [coreCompl, mem_ofPred_eq, not_forall, not_not] at hy
      obtain ⟨i, x, hx⟩ := hy
      have hy' : y = b₀ i (x, 0) := d.injective hx.symm
      rw [he, ← hx, hφe i x 0 (by simpa using hδ), hy']
      refine iff_of_false ?_ (hPγ s i x)
      simpa [hbdef] using hPγ s (σ i) (((η' i : ℤ) : ℝ) * x)
  refine ⟨e, η, δ, hδ, det_mfderiv_pos_of_eventuallyEq_id hnear, hnear, fun y hy hy' => ?_, hP,
    fun t x u hu => ?_⟩
  · by_cases hyc : d y ∈ coreCompl b
    · rw [he, hφf hyc]
      rcases eq_or_ne (d y) (d w) with hw' | hne
      · rw [show lift R (d y) = d y from if_pos hw', d.symm_apply_apply]
      · obtain ⟨hGU, hFG⟩ := hGm _ hyc hne
        have hnot : G (d y) ∉ C := fun h => by
          rcases hCO h with (h' | ⟨t, ht⟩) | (h' | ⟨t, ht⟩)
          · exact hy true (by simpa [hV, hFG] using h'.2)
          · exact hpU _ (ht ▸ hGU)
          · exact hy false (by simpa [hV, hFG] using h'.2)
          · exact hpU _ (ht ▸ hGU)
        rw [show lift R (d y) = F (R (G (d y))) from if_neg hne, (hid _ hnot).1, hFG]
        exact d.symm_apply_apply y
    · simp only [coreCompl, mem_ofPred_eq, not_forall, not_not] at hyc
      obtain ⟨i, x, hx⟩ := hyc
      have hxy : b₀ i (x, 0) = y := d.injective hx
      have hi : ∀ t, i ≠ ix t := fun t ht => hy' t x (ht ▸ hxy)
      have hη : η' i = 1 := if_neg (by simp [hi true, hi false])
      rw [he, ← hx, hφe i x 0 (by simpa using hδ), hσo i hi, hη]
      simp [hbdef, hxy]
  · have hη : η' (ix t) = η := if_pos (by cases t <;> simp)
    have hd : d (b₀ (ix t) (x, u)) = b (ix t) (x, u) := rfl
    rw [he, hd, hφe (ix t) x u hu, hσt, hη]
    exact d.symm_apply_apply _

end FloerTheory.AbsoluteGrading
