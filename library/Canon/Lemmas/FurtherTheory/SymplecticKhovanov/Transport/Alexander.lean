/-
Exact symplectomorphisms that are the identity on a large ball.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.LiouvilleFlow
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Natural

/-!
# Alexander's trick for Liouville flows

Let `f` be an exact symplectomorphism of a member of a tame family that is the identity on a ball
around all critical points of the norm.  Conjugation by the Liouville flow for the times from `∞` to
`0` is an isotopy from the identity to `f`, and it is Hamiltonian.  So two exact symplectomorphisms
that are isotopic on every compact subset are isotopic on the whole member.

## Main results

* `SeidelSmith.Transport.IsTameFamily.exists_isExactHamiltonianIsotopy`: the isotopy.
* `SeidelSmith.Transport.IsTameFamily.areHamiltonianIsotopicMaps_iff`: isotopies of compact support
  on the compact subsets and isotopies of any support on the whole member.
-/

open EmbeddedKahler Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

/-- A family that becomes constant for large times, locally uniformly, closes up smoothly at the
time `∞`. -/
theorem contDiffOn_closeUp {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Set E} {f : ℝ → E → V} {f₀ : E → V}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Y))
    (h : ∀ M, ∃ T, ∀ t ≥ T, ∀ y ∈ Y, ‖y‖ ≤ M → f t y = f₀ y) :
    ContDiffOn ℝ ∞ (uncurry fun r y => if r ≤ 0 then f₀ y else f (r⁻¹ - 1) y) (univ ×ˢ Y) := by
  rintro ⟨r, y⟩ ⟨-, hy⟩
  rcases le_or_gt r 0 with hr | hr
  · obtain ⟨T, hT⟩ := h (‖y‖ + 1)
    have h1 : ∀ᶠ p : ℝ × E in 𝓝 (r, y), p.1 < (|T| + 2)⁻¹ ∧ ‖p.2‖ < ‖y‖ + 1 :=
      ((continuous_fst.tendsto (r, y)).eventually
        (eventually_lt_nhds (hr.trans_lt (by positivity)))).and
          ((continuous_snd.norm.tendsto (r, y)).eventually (eventually_lt_nhds (by simp)))
    refine (hf₀.comp contDiff_snd).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_
      (if_pos hr)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with p hp hp'
    by_cases hp0 : p.1 ≤ 0
    · exact if_pos hp0
    · refine (if_neg hp0).trans (hT _ ?_ p.2 hp.2 hp'.2.le)
      have h2 := (lt_inv_comm₀ (not_le.1 hp0) (by positivity)).1 hp'.1
      have h3 := le_abs_self T
      simp only [ge_iff_le]
      linarith
  · have h1 : ∀ᶠ p : ℝ × E in 𝓝 (r, y), 0 < p.1 :=
      (continuous_fst.tendsto (r, y)).eventually (eventually_gt_nhds hr)
    have h2 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => f (p.1⁻¹ - 1) p.2) (univ ×ˢ Y) (r, y) := by
      refine (hf (r⁻¹ - 1, y) ⟨mem_univ _, hy⟩).comp (r, y)
        (f := fun p : ℝ × E => (p.1⁻¹ - 1, p.2)) ?_ fun p hp => ⟨mem_univ _, hp.2⟩
      exact (((contDiffAt_fst.inv hr.ne').sub contDiffAt_const).prodMk
        contDiffAt_snd).contDiffWithinAt
    refine h2.congr_of_eventuallyEq ?_ (if_neg (not_le.2 hr))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with p hp
    exact if_neg (not_le.2 hp)

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {b : B}

/-- **Alexander's trick.**  An exact symplectomorphism that is the identity on a large ball is the
time one map of a Hamiltonian isotopy. -/
theorem IsTameFamily.exists_isExactHamiltonianIsotopy (h : IsTameFamily G O) (hb : b ∈ O) :
    ∃ R₀, ∀ R > R₀, ∀ f, IsExactSymplectomorphism (level G b) f →
      (∀ y ∈ level G b, ‖y‖ < R → f y = y) → ∃ (H : ℝ → E → ℝ) (Φ : ℝ → E → E),
        IsExactHamiltonianIsotopy (level G b) H Φ ∧ EqOn (Φ 1) f (level G b) := by
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := b)) (singleton_subset_iff.2 hb)
    (b := fun _ : ℝ × ℝ => b) contDiff_const (σ := fun _ => -1) contDiff_const
    (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  obtain ⟨R₀, hR₀⟩ := h.exists_norm_flow_lt hb hl 0
  refine ⟨R₀, fun R hR f hf hfR => ?_⟩
  choose T hT using hR₀ R hR
  have hY := h.isRegularFibre hb
  obtain ⟨-, hfs, ⟨g, hgf, hgs⟩, -, ⟨k, hk, hkf⟩, hfb⟩ := hf
  have hgY : MapsTo g (level G b) (level G b) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hfb.surjOn hz
    rwa [hgf.1 hy]
  obtain ⟨F, hF, hFf⟩ := hY.exists_contDiff_extension hfs
  obtain ⟨κ, hκ, hκk⟩ := hY.exists_contDiff_extension hk
  have hFd := hF.differentiable (by simp)
  have hκd := hκ.differentiable (by simp)
  -- the backward flow and its inverse
  let a : ℝ → E → E := fun t => l 0 0 (-t)
  let a' : ℝ → E → E := fun t => l 0 (-t) 0
  have ha : ContDiff ℝ ∞ (uncurry a) :=
    hl.contDiff.comp (f := fun p : ℝ × E => (0, 0, -p.1, p.2)) (by fun_prop)
  have ha' : ContDiff ℝ ∞ (uncurry a') :=
    hl.contDiff.comp (f := fun p : ℝ × E => (0, -p.1, 0, p.2)) (by fun_prop)
  have haY : ∀ t, MapsTo (a t) (level G b) (level G b) := fun t y hy =>
    hl.mem 0 (mem_univ _) 0 (mem_univ _) _ (mem_univ _) y hy
  have ha'Y : ∀ t, MapsTo (a' t) (level G b) (level G b) := fun t y hy =>
    hl.mem 0 (mem_univ _) _ (mem_univ _) 0 (mem_univ _) y hy
  have haa' : ∀ t y, a t (a' t y) = y := fun t y => by simp only [a, a', hl.comp, hl.self]
  have ha'a : ∀ t y, a' t (a t y) = y := fun t y => by simp only [a, a', hl.comp, hl.self]
  have had : ∀ t, Differentiable ℝ (a t) := fun t =>
    (ha.comp (contDiff_prodMk_right t)).differentiable (by simp)
  have ha'd : ∀ t, Differentiable ℝ (a' t) := fun t =>
    (ha'.comp (contDiff_prodMk_right t)).differentiable (by simp)
  -- the differential of the primitive vanishes on the ball
  have hκ0 : ∀ y ∈ level G b, ‖y‖ < R → ∀ v, slope G (b, y) v = 0 → fderiv ℝ κ y v = 0 :=
    fun y hy hyR v hv => by
      have h1 := hkf y hy v ((h.mem_tangent_iff hb hy v).2 hv)
      have h2 : ∀ᶠ z in 𝓝[level G b] y, id z = f z := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (continuous_norm.continuousAt.eventually (eventually_lt_nhds hyR))] with z hz hz'
        exact (hfR z hz hz').symm
      rw [hY.fderivWithin_apply differentiableAt_id h2 hy hv, hfR y hy hyR, fderiv_id,
        hY.fderivWithin_apply (hκd y) (eventually_nhdsWithin_of_forall hκk) hy hv] at h1
      exact h1.symm.trans (sub_self _)
  -- the primitive is constant along the ends of the lines
  have hκc : ∀ y ∈ level G b, ∀ t, (∀ s ≥ t, ‖a s y‖ < R) → ∀ s ≥ t, κ (a s y) = κ (a t y) :=
    fun y hy t ht s hs => by
      have h1 : ∀ x ∈ Ici t, HasDerivWithinAt (fun x => κ (a x y)) 0 (Ici t) x := fun x hx => by
        obtain ⟨-, V, hV, hVd, -⟩ := h.isLiouvilleLine hb hl 0 0 hy univ (-x) (mem_univ _)
        have h2 := (hκd (a x y)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivWithinAt_univ.1 hVd).scomp x (hasDerivAt_neg x))
        refine (h2.congr_deriv ?_).hasDerivWithinAt
        rw [map_smul, hκ0 _ (haY x hy) (ht x hx) V ((h.mem_tangent_iff hb (haY x hy) V).1 hV),
          smul_zero]
      have h3 := (convex_Ici t).norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0)
        (fun _ _ => norm_zero.le) self_mem_Ici hs
      rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h3
  let c : E → ℝ := fun y => κ (a (T ‖y‖) y)
  have hc : ∀ M, ∀ t ≥ T M, ∀ y ∈ level G b, ‖y‖ ≤ M → κ (a t y) = c y := fun M t ht y hy hyM => by
    have h1 := hκc y hy t (fun s hs => hT M s (ht.trans hs) y hy hyM) (max t (T ‖y‖))
      (le_max_left _ _)
    have h2 := hκc y hy (T ‖y‖) (fun s hs => hT _ s hs y hy le_rfl) (max t (T ‖y‖))
      (le_max_right _ _)
    exact h1.symm.trans h2
  have hev : ∀ y ∈ level G b, ∀ᶠ z in 𝓝[level G b] y, κ (a (T (‖y‖ + 1)) z) = c z := fun y hy => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_add_one ‖y‖)))] with z hz hz'
    exact hc _ _ le_rfl z hz hz'.le
  have hκa : ∀ t, ContDiff ℝ ∞ fun y => κ (a t y) := fun t =>
    hκ.comp (ha.comp (contDiff_prodMk_right t))
  have hcs : ContDiffOn ℝ ∞ c (level G b) := fun y hy =>
    (hκa _).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ((hev y hy).mono fun _ hz => hz.symm)
      ((hev y hy).self_of_nhdsWithin hy).symm
  have hat : ∀ t, ∀ y ∈ level G b, ∀ v, slope G (b, y) v = 0 →
      slope G (b, a t y) (fderiv ℝ (a t) y v) = 0 := fun t y hy v hv =>
    (hl.slope_fderiv 0 (mem_univ _) 0 (mem_univ _) _ (mem_univ _) y hy v).trans hv
  have hcd : ∀ y ∈ level G b, ∀ v, slope G (b, y) v = 0 → fderivWithin ℝ c (level G b) y v = 0 :=
    fun y hy v hv => by
      rw [hY.fderivWithin_apply ((hκa _).differentiable (by simp) y) (hev y hy) hy hv,
        fderiv_fun_comp y (hκd _) (had _ y)]
      exact hκ0 _ (haY _ hy) (hT _ _ le_rfl y hy (by linarith)) _ (hat _ y hy v hv)
  obtain ⟨C, hC, hCc⟩ := hY.exists_contDiff_extension hcs
  obtain ⟨Γ, hΓ, hΓg⟩ := hY.exists_contDiff_extension hgs
  have hCd := hC.differentiable (by simp)
  have hFY : MapsTo F (level G b) (level G b) := fun y hy => by
    rw [hFf y hy]
    exact hfb.mapsTo hy
  have hΓY : MapsTo Γ (level G b) (level G b) := fun y hy => by
    rw [hΓg y hy]
    exact hgY hy
  have hΓF : ∀ y ∈ level G b, Γ (F y) = y := fun y hy => by
    rw [hΓg _ (hFY hy), hFf y hy, hgf.1 hy]
  have hFΓ : ∀ y ∈ level G b, F (Γ y) = y := fun y hy => by
    rw [hFf _ (hΓY hy), hΓg y hy, hgf.2 hy]
  have key := hY.exists_isExactHamiltonianIsotopy
    (f := fun r y => if r ≤ 0 then y else a' (r⁻¹ - 1) (F (a (r⁻¹ - 1) y)))
    (g := fun r y => if r ≤ 0 then y else a' (r⁻¹ - 1) (Γ (a (r⁻¹ - 1) y)))
    (K := fun r y => if r ≤ 0 then 0 else Real.exp (r⁻¹ - 1) * (κ (a (r⁻¹ - 1) y) - C y))
    (contDiffOn_closeUp (f := fun t y => a' t (F (a t y))) contDiff_id
      (ha'.comp (contDiff_fst.prodMk (hF.comp ha))).contDiffOn fun M =>
        ⟨T M, fun t ht y hy hyM => ?_⟩)
    (contDiffOn_closeUp (f := fun t y => a' t (Γ (a t y))) contDiff_id
      (ha'.comp (contDiff_fst.prodMk (hΓ.comp ha))).contDiffOn fun M =>
        ⟨T M, fun t ht y hy hyM => ?_⟩)
    (contDiffOn_closeUp (f := fun t y => Real.exp t * (κ (a t y) - C y)) contDiff_const
      ((Real.contDiff_exp.comp contDiff_fst).mul ((hκ.comp ha).sub
        (hC.comp contDiff_snd))).contDiffOn fun M => ⟨T M, fun t ht y hy hyM => ?_⟩)
    (fun r _ y hy => ?_) (fun r _ y hy => ?_) (fun r _ => ⟨fun y hy => ?_, fun y hy => ?_⟩)
    fun r _ y hy v hv => ?_
  · obtain ⟨H, hH⟩ := key
    refine ⟨H, _, hH, fun y hy => ?_⟩
    simp only [le_refl, if_true, not_le.2 zero_lt_one, if_false, inv_one, sub_self, a, a', neg_zero,
      hl.self, hFf y hy]
  · rw [hFf _ (haY t hy), hfR _ (haY t hy) (hT M t ht y hy hyM), ha'a]
  · have h1 := hΓF _ (haY t hy)
    rw [hFf _ (haY t hy), hfR _ (haY t hy) (hT M t ht y hy hyM)] at h1
    rw [h1, ha'a]
  · rw [hCc y hy, hc M t ht y hy hyM, sub_self, mul_zero]
  · split_ifs
    exacts [hy, ha'Y _ (hFY (haY _ hy))]
  · split_ifs
    exacts [hy, ha'Y _ (hΓY (haY _ hy))]
  · split_ifs
    exacts [rfl, by simp only [haa', hΓF _ (haY _ hy), ha'a]]
  · split_ifs
    exacts [rfl, by simp only [haa', hFΓ _ (haY _ hy), ha'a]]
  rw [h.mem_tangent_iff hb hy] at hv
  by_cases hr : r ≤ 0
  · simp only [if_pos hr]
    rw [hY.fderivWithin_apply (F := fun y => y) differentiableAt_fun_id
      (Eventually.of_forall fun _ => rfl) hy hv, fderiv_fun_id, fderivWithin_const_apply]
    exact sub_self _
  · simp only [if_neg hr]
    set t := r⁻¹ - 1
    have h1 : HasFDerivAt (fun y => a' t (F (a t y))) _ y :=
      (ha'd t _).hasFDerivAt.comp y ((hFd _).hasFDerivAt.comp y (had t y).hasFDerivAt)
    have h2 : HasFDerivAt (fun y => Real.exp t * (κ (a t y) - C y)) _ y :=
      ((((hκd _).hasFDerivAt.comp y (had t y).hasFDerivAt).sub (hCd y).hasFDerivAt).const_mul
        (Real.exp t))
    rw [hY.fderivWithin_apply h1.differentiableAt (Eventually.of_forall fun _ => rfl) hy hv,
      hY.fderivWithin_apply h2.differentiableAt (Eventually.of_forall fun _ => rfl) hy hv,
      h1.fderiv, h2.fderiv]
    have hw := hat t y hy v hv
    have hFw : slope G (b, F (a t y)) (fderiv ℝ F (a t y) (fderiv ℝ (a t) y v)) = 0 :=
      hY.fderiv_map_eq_zero hY (hFd _) (eventually_nhdsWithin_of_forall hFY) (haY t hy) hw
    have e1 := h.liouvilleForm_flow hb hl 0 0 (-t) hy hv
    have e2 := h.liouvilleForm_flow hb hl 0 (-t) 0 (hFY (haY t hy)) hFw
    have e3 := hkf _ (haY t hy) _ ((h.mem_tangent_iff hb (haY t hy) _).2 hw)
    rw [hY.fderivWithin_apply (hFd _) (eventually_nhdsWithin_of_forall hFf) (haY t hy) hw,
      hY.fderivWithin_apply (hκd _) (eventually_nhdsWithin_of_forall hκk) (haY t hy) hw,
      ← hFf _ (haY t hy)] at e3
    have e4 := hcd y hy v hv
    rw [hY.fderivWithin_apply (hCd y) (eventually_nhdsWithin_of_forall hCc) hy hv] at e4
    have e5 : Real.exp t * Real.exp (-1 * (0 - -t)) = 1 := by
      rw [← Real.exp_add, show t + -1 * (0 - -t) = 0 by ring, Real.exp_zero]
    rw [show -1 * (-t - 0) = t by ring] at e1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, smul_eq_mul, e4, ← e3, ← e1,
      ← e2, a']
    linear_combination (-liouvilleForm (l 0 (-t) 0 (F (a t y))) (fderiv ℝ (l 0 (-t) 0) (F (a t y))
      (fderiv ℝ F (a t y) (fderiv ℝ (a t) y v)))) * e5

/-- **One isotopy for all compact subsets.**  The maps `f` and `f'` of a member of a tame family are
isotopic, on its compact subsets and by isotopies of compact support, exactly if `f'` is the exact
symplectomorphism `f` followed by one Hamiltonian isotopy of the whole member, the flow of a
function with any support. -/
theorem IsTameFamily.areHamiltonianIsotopicMaps_iff {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {G : B × E → W} (h : IsTameFamily G O)
    (hb : b ∈ O) {f f' : E → E} : AreHamiltonianIsotopicMaps (level G b) f f' ↔
      IsExactSymplectomorphism (level G b) f ∧ ∃ (H : ℝ → E → ℝ) (Φ : ℝ → E → E),
        IsExactHamiltonianIsotopy (level G b) H Φ ∧ ∀ y ∈ level G b, Φ 1 (f y) = f' y := by
  have hY := h.isRegularFibre hb
  refine ⟨fun ⟨hf, hf', hK⟩ => ⟨hf, ?_⟩, fun ⟨hf, H, Φ, hΦ, h1⟩ =>
    hY.areHamiltonianIsotopicMaps_of_flow hf hΦ h1⟩
  obtain ⟨R₀, hR₀⟩ := h.exists_isExactHamiltonianIsotopy hb
  obtain ⟨H, Φ, hΦ, h1⟩ := hK (level G b ∩ Metric.closedBall 0 (R₀ + 1)) inter_subset_left
    ((isCompact_closedBall _ _).inter_left hY.isClosed)
  replace hΦ := hΦ.toIsExactHamiltonianIsotopy
  have hΦf := (hY.isExactSymplectomorphism_flow hΦ (right_mem_Icc.2 zero_le_one)).comp hf
  obtain ⟨p, hp, hinv⟩ := hΦf.exists_symm
  -- the maps differ by a symplectomorphism that is the identity on a large ball
  obtain ⟨K, Ψ, hΨ, h2⟩ := hR₀ (R₀ + 1) (lt_add_one R₀) (p ∘ f') (hp.comp hf') fun y hy hyR => by
    rw [comp_apply, ← h1 y ⟨hy, mem_closedBall_zero_iff.2 hyR.le⟩]
    exact hinv.1 hy
  obtain ⟨K', hK', -⟩ := hY.exists_conj_flow hY hΦf.contDiffOn hp.contDiffOn hΦf.bijOn.mapsTo
    hp.bijOn.mapsTo hinv hΦf.symplecticForm_map hΨ
  obtain ⟨H', hH', -⟩ := exists_concat_flow hΦ hK'
  refine ⟨_, _, hH', fun y hy => ?_⟩
  have h3 : p (Φ 1 (f y)) = y := hinv.1 hy
  simp only [firstTime_one, secondTime_one, h3, h2 hy]
  exact hinv.2 (hf'.bijOn.mapsTo hy)

end SeidelSmith.Transport
