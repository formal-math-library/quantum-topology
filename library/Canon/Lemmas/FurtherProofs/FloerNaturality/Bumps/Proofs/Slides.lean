/-
Slides of the ball of a bend along the boundary of a side.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FurtherTheory.FloerNaturality.BasedIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism

/-!
# Slides of balls along a side

A slide of a side off a set is a diffeomorphism joined to the identity by diffeomorphisms which keep
the side and are at rest near the set. When the set meets the boundary of the side in finitely many
points, the ball of a bend off the set is slid into every open set which holds another point of the
boundary.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSlide`

## Main results

* `FurtherProofs.FloerNaturality.exists_isSlide_ball`
-/

noncomputable section

open Set Metric Filter Function FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon Canon.BirthModel Bridge.Stable FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {K U : Set X.carrier} {d e : BasedDiffeomorphism X X}

/-- The diffeomorphism is joined to the identity by diffeomorphisms which keep `U` and are at rest
near `K`. -/
def IsSlide (K U : Set X.carrier) (d : BasedDiffeomorphism X X) : Prop :=
  ∃ Ψ : ℝ → BasedDiffeomorphism X X,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × X.carrier => Ψ q.1 q.2) ∧
      (∀ x, Ψ 0 x = x) ∧ Ψ 1 = d ∧
        ∀ t, (Ψ t).toDiffeomorph '' U = U ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Ψ t y = y

/-- Slides are isotopic to the identity. -/
theorem IsSlide.isIsotopicToId (h : IsSlide K U d) : d.IsIsotopicToId :=
  let ⟨Ψ, hΨ, h0, h1, _⟩ := h
  ⟨Ψ 0, h0, Ψ, hΨ, fun _ => rfl, fun _ => h1 ▸ rfl⟩

/-- Slides keep the side. -/
theorem IsSlide.image_eq (h : IsSlide K U d) : d.toDiffeomorph '' U = U :=
  let ⟨_, _, _, h1, hU⟩ := h
  h1 ▸ (hU 1).1

/-- Slides are at rest near the set. -/
theorem IsSlide.eventually_eq (h : IsSlide K U d) : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y :=
  let ⟨_, _, _, h1, hU⟩ := h
  h1 ▸ (hU 1).2

/-- One slide after another is a slide. -/
theorem IsSlide.comp (h : IsSlide K U d) (h' : IsSlide K U e) : IsSlide K U (e.comp d) := by
  obtain ⟨Ψ, hΨ, h0, rfl, hU⟩ := h
  obtain ⟨Φ, hΦ, k0, rfl, kU⟩ := h'
  refine ⟨fun t => (Φ t).comp (Ψ t), hΦ.comp (contMDiff_fst.prodMk hΨ), fun x => by
    rw [BasedDiffeomorphism.comp_apply, h0, k0], rfl, fun t => ⟨?_, fun x hx => ?_⟩⟩
  · refine (image_comp (Φ t) (Ψ t) U).trans ?_
    exact (congrArg _ (hU t).1).trans (kU t).1
  · filter_upwards [(hU t).2 x hx, (kU t).2 x hx] with y hy hy'
    rw [BasedDiffeomorphism.comp_apply, hy, hy']

/-- The inverse of a slide is a slide. -/
theorem IsSlide.inv (h : IsSlide K U d) : IsSlide K U d.inv := by
  obtain ⟨Ψ, hΨ, h0, rfl, hU⟩ := h
  have hinv : (Ψ 1).inv.toDiffeomorph '' U = U := by
    conv_lhs => rw [← (hU 1).1]
    exact (image_image _ _ _).trans ((image_congr fun x _ => (Ψ 1).inv_apply_apply x).trans
      (image_id' U))
  refine ⟨fun t => (Ψ (1 - t)).comp (Ψ 1).inv, hΨ.comp ((ContDiff.contMDiff
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).comp contMDiff_fst |>.prodMk
    ((Ψ 1).inv.toDiffeomorph.contMDiff.comp contMDiff_snd)), fun x => ?_,
    BasedDiffeomorphism.ext fun x => ?_, fun t => ⟨?_, fun x hx => ?_⟩⟩
  · rw [BasedDiffeomorphism.comp_apply, sub_zero, BasedDiffeomorphism.apply_inv_apply]
  · rw [BasedDiffeomorphism.comp_apply, sub_self, h0]
  · refine (image_comp (Ψ (1 - t)) (Ψ 1).inv U).trans ?_
    exact (congrArg _ hinv).trans (hU _).1
  · filter_upwards [(hU (1 - t)).2 x hx, (hU 1).2 x hx] with y hy hy'
    rw [BasedDiffeomorphism.comp_apply]
    conv_lhs => rw [← hy', BasedDiffeomorphism.inv_apply_apply, hy]

/-! ### Slides from fields -/

/-- A compactly supported field in a chart off `K`, changing a function which is negative exactly on
`U` by a multiple of itself, gives a slide. -/
theorem exists_isSlide_of_field (hw : X.basepoint ∈ K)
    {e : OpenPartialHomeomorph X.carrier Space} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier)
    (hK : Disjoint e.source K) {v : Space → Space} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hve : tsupport v ⊆ e.target) {g : ℝ → (Space ≃ₘ[ℝ] Space)}
    (hg : ContDiff ℝ ∞ fun p : ℝ × Space => g p.1 p.2) (hg0 : ∀ y, g 0 y = y)
    (hgd : ∀ y t, HasDerivAt (fun r => g r y) (v (g t y)) t)
    (hgfix : ∀ t, ∀ y ∉ tsupport v, g t y = y) {L a : Space → ℝ} (hL : Differentiable ℝ L)
    (ha : Continuous a) (hLv : ∀ y, fderiv ℝ L y (v y) = a y * L y)
    (hUe : ∀ x ∈ e.source, x ∈ U ↔ L (e x) < 0) :
    ∃ d, IsSlide K U d ∧ ∀ y ∈ e.target, d (e.symm y) = e.symm (g 1 y) := by
  have hts : ∀ t : ℝ, tsupport (t • v) ⊆ tsupport v := fun t =>
    closure_mono (support_const_smul_subset t v)
  choose h hh hhe hfix using fun t : ℝ => exists_isMove_of_field (U := U) he
    (w := t • v) (hv.const_smul t) (hvc.of_isClosed_subset (isClosed_tsupport _) (hts t))
    ((hts t).trans hve) (g := fun r => g (t * r)) (fun y => by simp only [mul_zero, hg0])
    (fun y r => by
      have := (hgd y (t * r)).scomp r ((hasDerivAt_id r).const_mul t)
      simpa [comp_def] using this)
    (fun r y hy => by
      rcases eq_or_ne t 0 with rfl | ht
      · simp only [zero_mul, hg0]
      · exact hgfix _ y (by rwa [tsupport, support_const_smul_of_ne_zero t v ht] at hy)) hL
    (a := fun y => t * a y) (ha.const_mul t)
    (fun y => by rw [Pi.smul_apply, map_smul, hLv, smul_eq_mul, mul_assoc]) hUe
  simp only [mul_one] at hhe
  have hC : IsClosed (e.symm '' tsupport v) :=
    (hvc.image_of_continuousOn (e.continuousOn_symm.mono hve)).isClosed
  have hrest : ∀ t, ∀ x ∉ e.symm '' tsupport v, h t x = x := fun t x hx => by
    by_cases hxe : x ∈ e.source
    · have h1 := hhe t (e x) (e.map_source hxe)
      rwa [e.left_inv hxe, hgfix t (e x) fun h => hx ⟨_, h, e.left_inv hxe⟩, e.left_inv hxe] at h1
    · exact hfix t x hxe
  have hΨ : IsIsotopyOn univ {X.basepoint} h := by
    refine ⟨fun q => ?_, fun x => ?_, fun _ x hx => (hx (mem_univ x)).elim, fun t x hx => ?_⟩
    · by_cases hq : q.2 ∈ e.source
      · have h1 : ∀ᶠ p in 𝓝 q, e.symm (g p.1 (e p.2)) = h p.1 p.2 := by
          filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hq] with p hp
          have h1 := hhe p.1 (e p.2) (e.map_source hp)
          rwa [e.left_inv hp, eq_comm] at h1
        have hmem : g q.1 (e q.2) ∈ e.target := by
          by_contra hn
          have h2 := hgfix q.1 _ fun h => hn (hve h)
          rw [(g q.1).injective h2] at hn
          exact hn (e.map_source hq)
        refine ContMDiffAt.congr_of_eventuallyEq ?_ (h1.mono fun _ h => h.symm)
        exact (contMDiffAt_symm_of_mem_maximalAtlas he hmem).comp q
          (hg.contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space
            ((contMDiffAt_of_mem_maximalAtlas he hq).comp q contMDiffAt_snd)))
      · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [(hC.isOpen_compl.preimage continuous_snd).mem_nhds (x := q) (by
          rintro ⟨y, hy, hyx⟩
          exact hq (hyx ▸ e.map_target (hve hy)))] with p hp using hrest _ _ hp
    · by_cases hx : x ∈ e.source
      · have h1 := hhe 0 (e x) (e.map_source hx)
        rwa [hg0, e.left_inv hx] at h1
      · exact hfix 0 x hx
    · exact hfix t x fun h => disjoint_left.1 hK h (mem_singleton_iff.1 hx ▸ hw)
  refine ⟨hΨ.based 1, ⟨hΨ.based, hΨ.contMDiff, hΨ.apply_zero, rfl, fun t => ⟨(hh t).1, fun x hx =>
    ?_⟩⟩, hhe 1⟩
  filter_upwards [hC.isOpen_compl.mem_nhds (x := x) (by
    rintro ⟨y, hy, rfl⟩
    exact disjoint_left.1 hK (e.map_target (hve hy)) hx)] with y hy using hrest t y hy

/-- The ball of a chart off `K` in which `U` is the negative side of the model without critical
points is slid into any neighbourhood of its centre. -/
theorem exists_isSlide_shrink (hw : X.basepoint ∈ K) {ψ : OpenPartialHomeomorph X.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) (hK : Disjoint ψ.source K) {r : ℝ}
    (hr : 0 ≤ r) (hball : closedBall 0 r ⊆ ψ.target)
    (hUψ : ∀ x ∈ ψ.source, x ∈ U ↔ flat 1 (-1) (ψ x) < 0) {N : Set X.carrier}
    (hN : N ∈ 𝓝 (ψ.symm 0)) :
    ∃ d, IsSlide K U d ∧ d.toDiffeomorph '' (ψ.symm '' closedBall 0 r) ⊆ N := by
  obtain ⟨ε, hε, hεN⟩ :=
    Metric.mem_nhds_iff.1 ((ψ.symm.continuousAt (hball (mem_closedBall_self hr))) hN)
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs⟩ := exists_cutoff_ball ψ.open_target hball
  set T : ℝ := (r ^ 2 + 1) / ε ^ 2
  have hT : 0 ≤ T := by positivity
  set v : Space → Space := fun p => (T * χ p) • contraction p
  have hv : ContDiff ℝ ∞ v := (contDiff_const.mul hχ).smul contDiff_contraction
  have hvs : tsupport v ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [v, h])
  have hvc : HasCompactSupport v := hχc.of_isClosed_subset (isClosed_tsupport v) hvs
  obtain ⟨g, hg, hg0, -, hgd, hgfix, -⟩ :=
    FurtherProofs.SmallFacts.exists_fieldFlow hv hvc
  obtain ⟨d, hd, hde⟩ := exists_isSlide_of_field hw hψ hK hv hvc (hvs.trans hχs) hg hg0 hgd hgfix
    (L := flat 1 (-1)) (a := fun p => -2 * (T * χ p))
    ((contDiff_flat 1 (-1)).differentiable (by simp))
    (continuous_const.mul (continuous_const.mul hχ.continuous))
    (fun p => by simp only [v, map_smul, fderiv_flat_contraction, smul_eq_mul]; ring) hUψ
  refine ⟨d, hd, ?_⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [show d.toDiffeomorph (ψ.symm y) = _ from hde y (hball hy)]
  refine hεN (mem_ball_zero_iff.2 (not_le.1 fun hge => ?_))
  -- the squared norm decreases, and at a definite rate as long as it is not small
  have hder : ∀ s, HasDerivAt (fun s => ‖g s y‖ ^ 2) (2 * inner ℝ (g s y) (v (g s y))) s :=
    fun s => (hgd y s).norm_sq
  have hrate : ∀ s, inner ℝ (g s y) (v (g s y)) ≤ -(2 / 3) * (T * χ (g s y) * ‖g s y‖ ^ 2) :=
    fun s => by
      rw [show inner ℝ (g s y) (v (g s y)) = _ from real_inner_smul_right _ _ _]
      nlinarith [mul_le_mul_of_nonneg_left (inner_contraction_le (g s y))
        (mul_nonneg hT (hχ0 (g s y)))]
  have hanti : Antitone fun s => ‖g s y‖ ^ 2 := antitone_of_hasDerivAt_nonpos hder fun s => by
    have : 0 ≤ T * χ (g s y) * ‖g s y‖ ^ 2 := by
      have := mul_nonneg hT (hχ0 (g s y)); positivity
    show 2 * inner ℝ (g s y) (v (g s y)) ≤ 0
    linarith [hrate s]
  have hy2 : ‖g 0 y‖ ^ 2 ≤ r ^ 2 := by
    rw [hg0]
    exact pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy) 2
  obtain ⟨s, hs, h1⟩ := exists_hasDerivAt_eq_slope (fun s => ‖g s y‖ ^ 2) _ zero_lt_one
    (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s _ => hder s
  have hin : χ (g s y) = 1 := hχ1 _ (mem_closedBall_zero_iff.2
    (le_of_pow_le_pow_left₀ two_ne_zero hr ((hanti hs.1.le).trans hy2)))
  have h2 : ε ^ 2 ≤ ‖g s y‖ ^ 2 := (pow_le_pow_left₀ hε.le hge 2).trans (hanti hs.2.le)
  have h3 := hrate s
  have h4 : T * ε ^ 2 = r ^ 2 + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')
  rw [hin, mul_one] at h3
  rw [sub_zero, div_one] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hT, sq_nonneg ‖g 1 y‖]

/-! ### Slides of points -/

/-- A point of the frontier off a closed set is slid to every nearby point of the frontier. -/
theorem eventually_exists_isSlide (hK : IsClosed K) (hw : X.basepoint ∈ K) (hU : IsLocallyFlat U)
    {x : X.carrier} (hx : x ∈ frontier U) (hxK : x ∉ K) :
    ∀ᶠ y in 𝓝[frontier U] x, ∃ d, IsSlide K U d ∧ d x = y := by
  obtain ⟨e₀, he₀, hxe₀, hex, hside₀⟩ := hU x hx
  set e := e₀.restrOpen Kᶜ hK.isOpen_compl
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier := e.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas he₀).mono inter_subset_left)
    ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono inter_subset_left)
  have hxe : x ∈ e.source := ⟨hxe₀, hxK⟩
  have hex' : e x = 0 := hex
  have hside : ∀ y ∈ e.source, y ∈ U ↔ e y 0 < 0 := fun y hy => hside₀ y hy.1
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (hex' ▸ e.map_source hxe))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
    (e.open_source.mem_nhds hxe) ((e.continuousAt hxe).preimage_mem_nhds
      (show closedBall (0 : Space) r ∈ 𝓝 (e x) from hex' ▸ closedBall_mem_nhds _ hr)))]
    with y hyU hy
  set q := e y
  have hq0 : q 0 = 0 :=
    apply_eq_zero_of_mem_frontier (L := fun p : Space => p 0) (by fun_prop) hside hy.1 hyU
  obtain ⟨χ, hχ, hχc, -, hχ1, hχs⟩ := exists_cutoff_ball e.open_target hball
  set v : Space → Space := fun p => χ p • q
  have hv : ContDiff ℝ ∞ v := hχ.smul contDiff_const
  have hvs : tsupport v ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [v, h])
  have hvc : HasCompactSupport v := hχc.of_isClosed_subset (isClosed_tsupport v) hvs
  obtain ⟨g, hg, hg0, -, hgd, hgfix, hguniq⟩ :=
    FurtherProofs.SmallFacts.exists_fieldFlow hv hvc
  obtain ⟨d, hd, hde⟩ := exists_isSlide_of_field hw he (disjoint_left.2 fun z hz => hz.2) hv hvc
    (hvs.trans hχs) hg hg0 hgd hgfix (L := fun p => p 0) (a := fun _ => 0)
    ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable) continuous_const (fun p => by
      rw [show (fun p : Space => p 0) = (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) from rfl,
        ContinuousLinearMap.fderiv]
      simp [v, hq0]) hside
  refine ⟨d, hd, ?_⟩
  have hc := hguniq (fun s => s • q) 1 zero_le_one fun s hs => by
    have h1 : χ (s • q) = 1 := hχ1 _ (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg q) hs.2).trans (mem_closedBall_zero_iff.1 hy.2)))
    simpa [v, h1] using (hasDerivAt_id s).smul_const q
  simp only [zero_smul, one_smul] at hc
  have h2 := hde _ (e.map_source hxe)
  rwa [e.left_inv hxe, hex', hc, e.left_inv hy.1] at h2

/-- Any two points of the frontier off a closed set which meets it in finitely many points are
joined by a slide. -/
theorem exists_isSlide_apply_eq (hK : IsClosed K) (hw : X.basepoint ∈ K) (hU : IsFlatSide U)
    (hfin : (frontier U ∩ K).Finite) {p q : X.carrier} (hp : p ∈ frontier U \ K)
    (hq : q ∈ frontier U \ K) : ∃ d, IsSlide K U d ∧ d p = q := by
  let M : ClosedOrientedManifold 3 := { carrier := X.carrier, orientation := X.orientation.toOther }
  have hc := (MOV.isPreconnected_frontier_sdiff (M := M) hU hfin).1
  rw [sdiff_self_inter] at hc
  refine hc.induction₂ (fun x y => ∃ d, IsSlide K U d ∧ d x = y) (fun x hx =>
    (eventually_exists_isSlide hK hw hU.2 hx.1 hx.2).filter_mono (nhdsWithin_mono x sdiff_subset))
    ?_ ?_ hp hq
  · rintro x y z - - - ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩
    exact ⟨e.comp d, hd.comp he, rfl⟩
  · rintro x y - - ⟨d, hd, rfl⟩
    exact ⟨d.inv, hd.inv, d.inv_apply_apply x⟩

/-- **The ball of a chart is slid** into every open set which holds a point of the frontier. -/
theorem exists_isSlide_ball (hK : IsClosed K) (hw : X.basepoint ∈ K) (hU : IsFlatSide U)
    (hfin : (frontier U ∩ K).Finite) {ψ : OpenPartialHomeomorph X.carrier Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) (hψK : Disjoint ψ.source K) {r : ℝ}
    (hr : 0 ≤ r) (hball : closedBall 0 r ⊆ ψ.target)
    (hUψ : ∀ x ∈ ψ.source, x ∈ U ↔ flat 1 (-1) (ψ x) < 0) {N : Set X.carrier} (hN : IsOpen N)
    {q : X.carrier} (hq : q ∈ frontier U \ K) (hqN : q ∈ N) :
    ∃ d, IsSlide K U d ∧ d.toDiffeomorph '' (ψ.symm '' closedBall 0 r) ⊆ N := by
  have h0 : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self hr)
  obtain ⟨e, he, heq⟩ := exists_isSlide_apply_eq hK hw hU hfin (p := ψ.symm 0)
    ⟨(mem_frontier_iff_flat hψ hUψ (ψ.map_target h0)).2 (by rw [ψ.right_inv h0]; simp [flat]),
      disjoint_left.1 hψK (ψ.map_target h0)⟩ hq
  obtain ⟨d, hd, hdN⟩ := exists_isSlide_shrink hw hψ hψK hr hball hUψ (N := e ⁻¹' N)
    ((hN.preimage e.toDiffeomorph.continuous).mem_nhds (show e (ψ.symm 0) ∈ N from heq.symm ▸ hqN))
  refine ⟨e.comp d, hd.comp he, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hdN ⟨x, hx, rfl⟩

end FurtherProofs.FloerNaturality

end
