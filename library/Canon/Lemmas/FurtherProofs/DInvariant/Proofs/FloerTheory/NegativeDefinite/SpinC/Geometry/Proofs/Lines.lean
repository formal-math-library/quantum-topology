import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.ArcUnion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.SaddleTube

/-!
# Lines of a saddle flow

A whole orbit, closed by its two ends, is an arc: with `s / (1 - s)` as the coordinate of the
incoming collar and a multiple of its inverse as that of the outgoing one it is smooth up to both
ends.  So is the closed orbit from the saddle to the outgoing end, linear in the box near the
saddle.  Finitely many of them make a one-manifold.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.exists_isEmbeddedOneManifold_orbits`:
  the lines. -/

open Set Filter Function Topology Manifold Canon FloerAnalysis

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint)

open HandleCalculus (crossing)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The coordinate of the incoming collar along an arc. -/
theorem hasDerivAt_arcUp {s : ℝ} (hs : s ≠ 1) :
    HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - s) ^ 2) s :=
  ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_sub 1)
    (sub_ne_zero.2 hs.symm)).congr_deriv (by ring)

/-- The coordinate of the outgoing collar along an arc. -/
theorem hasDerivAt_arcDown {s : ℝ} (a : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun u : ℝ => a * ((1 - u) / u)) (a * (-1 / s ^ 2)) s :=
  ((((hasDerivAt_id' s).const_sub 1).div (hasDerivAt_id' s) hs).const_mul a).congr_deriv (by ring)

/-- The coordinate of the incoming collar is smooth on the first half. -/
theorem contDiffOn_arcUp : ContDiffOn ℝ ∞ (fun u : ℝ => u / (1 - u)) (Icc 0 (1 / 2)) :=
  (contDiff_id (𝕜 := ℝ) (E := ℝ)).contDiffOn.div
    (contDiffOn_const.sub (contDiff_id (𝕜 := ℝ) (E := ℝ)).contDiffOn) fun u hu =>
    sub_ne_zero.2 (show u < 1 by linarith [hu.2]).ne'

/-- An arc in a collar, timed by a function which is not negative. -/
theorem collarArc_spec {A Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 4) A] {Cl : EuclideanHalfSpace 1 × Z → A}
    (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ Cl) (z : Z) {r : ℝ → ℝ} {S : Set ℝ}
    (hr : ContDiffOn ℝ ∞ r S) (h0 : ∀ u ∈ S, 0 ≤ r u) {s c : ℝ} (hs : s ∈ S)
    (hS : UniqueDiffWithinAt ℝ S s) (hd : HasDerivAt r c s) (hc : c ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (fun u => Cl (halfLineMk (r u), z)) S s ∧
      Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => Cl (halfLineMk (r u), z)) S s) := by
  have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 3)) ∞
      (fun u => (halfLineMk (r u), z)) S s :=
    ((contMDiffOn_iff_halfLineCoord_comp.2 ((hr.contMDiffOn).congr fun u hu =>
      halfLineCoord_mk_of_nonneg (h0 u hu))) s hs).prodMk contMDiffWithinAt_const
  refine ⟨(hC.contMDiff _).comp_contMDiffWithinAt s hp, ?_⟩
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => Cl (halfLineMk (r u), z)) S s =
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) Cl (halfLineMk (r s), z)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 3)) (fun u => (halfLineMk (r u), z)) S s) :=
    mfderiv_comp_mfderivWithin (f := fun u => (halfLineMk (r u), z)) s
      ((hC.contMDiff _).mdifferentiableAt (by simp)) (hp.mdifferentiableWithinAt (by simp))
      hS.uniqueMDiffWithinAt
  rw [h1]
  refine (((hC _).mfderivToContinuousLinearEquiv (by simp)).injective).comp ?_
  exact injective_mfderivWithin_of_comp (L := fun q : EuclideanHalfSpace 1 × Z =>
      halfLineCoord q.1) hS (hp.mdifferentiableWithinAt (by simp))
    (((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_fst) _ |>.mdifferentiableAt (by simp))
    (eventually_of_mem self_mem_nhdsWithin fun u hu => halfLineCoord_mk_of_nonneg (h0 u hu))
    hs hd hc

/-- An arc of two smooth pieces which agree on the first half off the start. -/
theorem arc_spec {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 4) A]
    {f g : ℝ → A}
    (hf : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ f (Icc 0 (1 / 2)) s ∧
        Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) f (Icc 0 (1 / 2)) s))
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ g (Ioc 0 1) s ∧
      Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) g (Ioc 0 1) s))
    (he : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), f s = g s) :
    let γ := fun s => if s ≤ 0 then f s else g s
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc 0 1) s) := by
  intro γ
  suffices ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc 0 1) s ∧
      Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc 0 1) s) from
    ⟨fun s hs => (this s hs).1, fun s hs => (this s hs).2⟩
  intro s hs
  rcases hs.1.eq_or_lt with rfl | h0
  · have hset : Icc (0 : ℝ) 1 =ᶠ[𝓝 (0 : ℝ)] Icc 0 (1 / 2) := by
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
      exact propext ⟨fun h => ⟨h.1, hu.le⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩
    have hγ : ∀ u ∈ Icc (0 : ℝ) (1 / 2), γ u = f u := fun u hu => by
      by_cases h : u ≤ 0
      · exact if_pos h
      · exact (if_neg h).trans (he u ⟨not_le.1 h, hu.2⟩).symm
    have hm : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    obtain ⟨h1, h2⟩ := hf 0 hm
    have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc 0 (1 / 2)) 0 := h1.congr hγ (hγ 0 hm)
    refine ⟨(contMDiffWithinAt_congr_set hset).2 hc, ?_⟩
    rw [mfderivWithin_congr_set hset, mfderivWithin_congr hγ (hγ 0 hm)]
    exact h2
  · have hset : Icc (0 : ℝ) 1 =ᶠ[𝓝 s] Ioc 0 1 := by
      filter_upwards [eventually_gt_nhds h0] with u hu
      exact propext ⟨fun h => ⟨hu, h.2⟩, fun h => ⟨hu.le, h.2⟩⟩
    have hγ : ∀ u ∈ Ioc (0 : ℝ) 1, γ u = g u := fun u hu => if_neg (not_le.2 hu.1)
    obtain ⟨h1, h2⟩ := hg s ⟨h0, hs.2⟩
    have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Ioc 0 1) s :=
      h1.congr hγ (hγ s ⟨h0, hs.2⟩)
    refine ⟨(contMDiffWithinAt_congr_set hset).2 hc, ?_⟩
    rw [mfderivWithin_congr_set hset, mfderivWithin_congr hγ (hγ s ⟨h0, hs.2⟩)]
    exact h2

/-- The end piece of an arc in the outgoing collar. -/
theorem endArc_spec {A Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 4) A] {Cl : EuclideanHalfSpace 1 × Z → A}
    (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ Cl) (z : Z) {a : ℝ} (ha : 0 < a)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (fun u => Cl (halfLineMk (a * ((1 - u) / u)), z))
        (Ioc 0 1) s ∧
      Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4)
        (fun u => Cl (halfLineMk (a * ((1 - u) / u)), z)) (Ioc 0 1) s) :=
  collarArc_spec hC z
    (contDiffOn_const.mul ((contDiffOn_const.sub contDiffOn_id).div contDiffOn_id
      fun u hu => hu.1.ne'))
    (fun u hu => mul_nonneg ha.le (div_nonneg (sub_nonneg.2 hu.2) hu.1.le)) hs
    (uniqueDiffOn_Ioc 0 1 s hs) (hasDerivAt_arcDown a hs.1.ne')
    (mul_ne_zero ha.ne' (div_ne_zero (by norm_num) (pow_ne_zero 2 hs.1.ne')))

namespace IsSaddleFlow

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

/-- An inner point of an arc in the outgoing collar. -/
theorem outCollar_arc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (d : ℝ) (z : N.carrier) :
    C' (halfLineMk (Real.exp (-d) * ((1 - s) / s)), z) =
      ι (orbitPoint φ κ' (Real.log (s / (1 - s)) + d, z)) := by
  have h1 : 0 < (1 - s) / s := div_pos (sub_pos.2 hs.2) hs.1
  rw [S.outCollar_mk (by positivity), Real.log_mul (Real.exp_ne_zero _) h1.ne', Real.log_exp,
    show (1 - s) / s = (s / (1 - s))⁻¹ from (inv_div _ _).symm, Real.log_inv]
  congr 3
  ring

/-- The arc of a whole orbit, closed by its ends. -/
theorem exists_orbitArc {y : M.carrier} {τ : ℝ} {z : N.carrier}
    (h : orbitPoint φ κ' (τ, z) = κ y) :
    ∃ γ : ℝ → W.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc 0 1) s)) ∧
      γ 0 = W.inEnd y ∧ γ 1 = W.outEnd z ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, γ s = ι (orbitPoint φ κ (Real.log (s / (1 - s)), y)) := by
  have hmid : ∀ s ∈ Ioo (0 : ℝ) 1, C' (halfLineMk (Real.exp (-τ) * ((1 - s) / s)), z) =
      ι (orbitPoint φ κ (Real.log (s / (1 - s)), y)) := fun s hs => by
    rw [S.outCollar_arc hs, ← S.flow_high, h]
    rfl
  have hlow : ∀ s ∈ Ioo (0 : ℝ) 1, C (halfLineMk (s / (1 - s)), y) =
      ι (orbitPoint φ κ (Real.log (s / (1 - s)), y)) := fun s hs =>
    S.inCollar_mk (div_pos hs.1 (sub_pos.2 hs.2)) y
  obtain ⟨h1, h2⟩ := arc_spec (f := fun s => C (halfLineMk (s / (1 - s)), y))
    (g := fun s => C' (halfLineMk (Real.exp (-τ) * ((1 - s) / s)), z))
    (fun s hs => collarArc_spec S.isLocalDiffeomorph_inCollar y
      contDiffOn_arcUp
      (fun u hu => div_nonneg hu.1 (by linarith [hu.2])) hs
      (uniqueDiffOn_Icc (by norm_num) s hs) (hasDerivAt_arcUp (show s < 1 by linarith [hs.2]).ne)
      (div_ne_zero one_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 (show s < 1 by linarith [hs.2]).ne'))))
    (fun s hs => endArc_spec S.isLocalDiffeomorph_outCollar z (Real.exp_pos _) hs)
    fun s hs => (hlow s ⟨hs.1, by linarith [hs.2]⟩).trans
      (hmid s ⟨hs.1, by linarith [hs.2]⟩).symm
  refine ⟨_, h1, h2, ?_, ?_, fun s hs => (if_neg (not_le.2 hs.1)).trans (hmid s hs)⟩
  · simp [S.inCollar_zero]
  · simp [S.outCollar_zero]

/-- The arc from the saddle to the end of an ascending orbit. -/
theorem exists_ascendingArc {z : N.carrier} (hz : κ' z ∉ range (orbitPoint φ κ)) :
    ∃ (γ : ℝ → W.carrier) (d : ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc 0 1) s)) ∧
      γ 0 = ι p ∧ γ 1 = W.outEnd z ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, γ s = ι (orbitPoint φ κ' (Real.log (s / (1 - s)) + d, z)) := by
  obtain ⟨d, ⟨u, w⟩, hq, hu, he⟩ :=
    (S.isNarrowBox.tendsto_atBot_iff S.isFlow).1
      (not_not.1 ((not_congr (S.mem_range_low (κ' z))).1 hz))
  obtain rfl : u = 0 := hu
  have hw : w ≠ 0 := by
    rintro rfl
    refine (S.mem_range_high _).1 ⟨(d, z), rfl⟩ ?_
    show Tendsto (fun t => φ t (φ d (κ' z))) atTop (𝓝 p)
    rw [he, show ((0, 0) : ℂ × ℂ) = 0 from rfl, S.isNarrowBox.center]
    exact (S.isNarrowBox.tendsto_atTop_iff S.isFlow).2
      ⟨0, 0, HandleCalculus.zero_mem_boxDomain, rfl, by
        rw [S.isFlow.map_zero, S.isNarrowBox.center]⟩
  -- in the box the orbit is linear in the coordinate
  have hk : ∀ s ∈ Icc (0 : ℝ) (1 / 2), s / (1 - s) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg hs.1 (by linarith [hs.2]), (div_le_one (by linarith [hs.2])).2 (by linarith [hs.2])⟩
  have hdom : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ((0, (s / (1 - s)) • w) : ℂ × ℂ) ∈ Canon.FlowHandle.boxDomain := fun s hs =>
    ⟨by simp, by
      rw [norm_smul, Real.norm_of_nonneg (hk s hs).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk s hs).2).trans_lt hq.2⟩
  have hbox : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), b (0, (s / (1 - s)) • w) =
      orbitPoint φ κ' (Real.log (s / (1 - s)) + d, z) := fun s hs => by
    have hpos : 0 < s / (1 - s) := div_pos hs.1 (by linarith [hs.2])
    have e : Canon.FlowHandle.boxFlow (Real.log (s / (1 - s))) ((0, w) : ℂ × ℂ) =
        (0, (s / (1 - s)) • w) := by
      simp [Real.exp_log hpos]
    rw [← e, ← S.isNarrowBox.isFlowBox.flow_eq _ hq _ (by rw [e]; exact hdom s ⟨hs.1.le, hs.2⟩),
      ← he, ← S.flow_high]
    rfl
  have hmid : ∀ s ∈ Ioo (0 : ℝ) 1, C' (halfLineMk (Real.exp (-d) * ((1 - s) / s)), z) =
      ι (orbitPoint φ κ' (Real.log (s / (1 - s)) + d, z)) := fun s hs => S.outCollar_arc hs d z
  have hfirst : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (fun u => ι (b (0, (u / (1 - u)) • w))) (Icc 0 (1 / 2)) s ∧
        Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => ι (b (0, (u / (1 - u)) • w)))
          (Icc 0 (1 / 2)) s) := fun s hs => by
    have hS := uniqueDiffOn_Icc (show (0 : ℝ) < 1 / 2 by norm_num) s hs
    have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun u : ℝ => ((0, (u / (1 - u)) • w) : ℂ × ℂ)) (Icc 0 (1 / 2)) s :=
      (((contDiffOn_const (c := (0 : ℂ))).prodMk (contDiffOn_arcUp.smul
        contDiffOn_const)).contMDiffOn) s hs
    have hb := S.isNarrowBox.isFlowBox.isLocalDiffeomorphAt _ (hdom s hs)
    have hι := S.isLocalDiffeomorph_incl (b (0, (s / (1 - s)) • w))
    have hιb : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (ι ∘ b) (0, (s / (1 - s)) • w) :=
      hι.contMDiffAt.comp _ hb.contMDiffAt
    refine ⟨hιb.comp_contMDiffWithinAt (g := ι ∘ b)
      (f := fun u : ℝ => ((0, (u / (1 - u)) • w) : ℂ × ℂ)) s hp, ?_⟩
    rw [show (fun u => ι (b (0, (u / (1 - u)) • w))) =
      (ι ∘ b) ∘ fun u : ℝ => ((0, (u / (1 - u)) • w) : ℂ × ℂ) from rfl,
      mfderiv_comp_mfderivWithin s (hιb.mdifferentiableAt (by simp))
        (hp.mdifferentiableWithinAt (by simp)) hS.uniqueMDiffWithinAt,
      mfderiv_comp _ (hι.contMDiffAt.mdifferentiableAt (by simp))
        (hb.contMDiffAt.mdifferentiableAt (by simp))]
    refine (((hι.mfderivToContinuousLinearEquiv (by simp)).injective).comp
      ((hb.mfderivToContinuousLinearEquiv (by simp)).injective)).comp ?_
    exact injective_mfderivWithin_of_comp (L := fun q : ℂ × ℂ => inner ℝ q.2 w)
      (r := fun u => u / (1 - u) * ‖w‖ ^ 2) hS (hp.mdifferentiableWithinAt (by simp))
      (by
        exact ((contDiff_snd.inner ℝ contDiff_const).contMDiff (n := ∞) _).mdifferentiableAt
          (by simp))
      (Eventually.of_forall fun u => by
        simp only [comp_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]) hs
      ((hasDerivAt_arcUp (show s < 1 by linarith [hs.2]).ne).mul_const _)
      (mul_ne_zero (div_ne_zero one_ne_zero
          (pow_ne_zero 2 (sub_ne_zero.2 (show s < 1 by linarith [hs.2]).ne')))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hw)))
  obtain ⟨h1, h2⟩ := arc_spec (f := fun u => ι (b (0, (u / (1 - u)) • w)))
    (g := fun s => C' (halfLineMk (Real.exp (-d) * ((1 - s) / s)), z)) hfirst
    (fun s hs => endArc_spec S.isLocalDiffeomorph_outCollar z (Real.exp_pos _) hs)
    fun s hs => (congrArg ι (hbox s hs)).trans (hmid s ⟨hs.1, by linarith [hs.2]⟩).symm
  refine ⟨_, d, h1, h2, ?_, ?_, fun s hs => (if_neg (not_le.2 hs.1)).trans (hmid s hs)⟩
  · simp [show ((0, 0) : ℂ × ℂ) = 0 from rfl, S.isNarrowBox.center]
  · simp [S.outCollar_zero]

/-- **The lines.**  Finitely many whole orbits, the saddle and one ascending orbit, with their
ends, lie on a one-manifold. -/
theorem exists_isEmbeddedOneManifold_orbits [Nonempty N.carrier] (F : Finset M.carrier)
    (hF : ∀ y ∈ F, κ y ∈ range (orbitPoint φ κ')) {z₀ : N.carrier}
    (hz₀ : κ' z₀ ∉ range (orbitPoint φ κ)) :
    ∃ C₀ : Set W.carrier, IsEmbeddedOneManifold C₀ ∧ ι p ∈ C₀ ∧
      (∀ y ∈ F, W.inEnd y ∈ C₀ ∧ W.outEnd (crossMap φ κ κ' y) ∈ C₀ ∧
        ∀ t, ι (orbitPoint φ κ (t, y)) ∈ C₀) ∧
      W.outEnd z₀ ∈ C₀ ∧ ∀ t, ι (orbitPoint φ κ' (t, z₀)) ∈ C₀ := by
  classical
  have harc : ∀ y : F, ∃ γ : ℝ → W.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ γ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) γ (Icc 0 1) s)) ∧
      γ 0 = W.inEnd y.1 ∧ γ 1 = W.outEnd (crossMap φ κ κ' y.1) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, γ s = ι (orbitPoint φ κ (Real.log (s / (1 - s)), y.1)) := fun y => by
    obtain ⟨τ, hτ⟩ := HandleCalculus.exists_eq_crossing (hF y.1 y.2)
    exact S.exists_orbitArc hτ
  choose α hαs hαi hα0 hα1 hαm using harc
  obtain ⟨β, d, hβs, hβi, hβ0, hβ1, hβm⟩ := S.exists_ascendingArc hz₀
  let γ : Option F → ℝ → W.carrier := fun i => i.elim β α
  have hι : Injective ι := S.isOpenEmbedding_incl.injective
  have hinner : ∀ u, (𝓡∂ 4).IsInteriorPoint (ι u) := fun u =>
    S.range_incl.subset (mem_range_self u)
  -- the logarithm of the coordinate is injective
  have hlog : ∀ {s u : ℝ}, s ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
      Real.log (s / (1 - s)) = Real.log (u / (1 - u)) → s = u := fun {s u} hs hu h => by
    have h' := Real.log_injOn_pos (div_pos hs.1 (sub_pos.2 hs.2))
      (div_pos hu.1 (sub_pos.2 hu.2)) h
    rw [div_eq_div_iff (sub_pos.2 hs.2).ne' (sub_pos.2 hu.2).ne'] at h'
    linarith
  have hcross : ∀ y y' : F, crossMap φ κ κ' y.1 = crossMap φ κ κ' y'.1 → y = y' := by
    intro y y' h
    obtain ⟨τ, hτ⟩ := HandleCalculus.exists_eq_crossing (hF y.1 y.2)
    obtain ⟨τ', hτ'⟩ := HandleCalculus.exists_eq_crossing (hF y'.1 y'.2)
    change orbitPoint φ κ' (τ, crossMap φ κ κ' y.1) = κ y.1 at hτ
    change orbitPoint φ κ' (τ', crossMap φ κ κ' y'.1) = κ y'.1 at hτ'
    have e : orbitPoint φ κ (τ' - τ, y.1) = orbitPoint φ κ (0, y'.1) := by
      show φ _ (κ y.1) = φ 0 (κ y'.1)
      rw [S.isFlow.map_zero, ← hτ', ← hτ, S.flow_high, sub_add_cancel, h]
    exact Subtype.ext (congrArg Prod.snd (S.injective_low e))
  have hsep : ∀ (y : F) (t t' : ℝ),
      orbitPoint φ κ (t, y.1) ≠ orbitPoint φ κ' (t', z₀) := fun y t t' h => hz₀
    ⟨(-t' + t, y.1), by
      rw [← S.flow_low, h, S.flow_high, neg_add_cancel]
      exact S.isFlow.map_zero _⟩
  have hp : ∀ {A : Type} {f : A → U}, (∀ a, f a ∈ range (orbitPoint φ κ) ∨
      f a ∈ range (orbitPoint φ κ')) → ∀ a, f a ≠ p := fun {A f} hf a h => by
    have hfix : ∀ t, φ t p = p := fun t => by
      conv_rhs => rw [← S.isNarrowBox.center]
      conv_lhs => rw [← S.isNarrowBox.center]
      rw [S.isNarrowBox.isFlowBox.flow_eq _ HandleCalculus.zero_mem_boxDomain t
        (by simp [Canon.FlowHandle.boxDomain]), map_zero]
    have ht : ∀ l : Filter ℝ, Tendsto (fun t => φ t p) l (𝓝 p) := fun l => by
      simp only [hfix]
      exact tendsto_const_nhds
    rcases hf a with h' | h'
    · exact (S.mem_range_low _).1 (h ▸ h') (ht _)
    · exact (S.mem_range_high _).1 (h ▸ h') (ht _)
  have hout : ∀ {z z' : N.carrier}, W.outEnd z = W.outEnd z' → z = z' := fun {z z'} h => by
    rw [← S.outCollar_zero, ← S.outCollar_zero] at h
    exact (Prod.ext_iff.1 (S.injective_outCollar h)).2
  have hin : ∀ {y y' : M.carrier}, W.inEnd y = W.inEnd y' → y = y' := fun {y y'} h => by
    rw [← S.inCollar_zero, ← S.inCollar_zero] at h
    exact (Prod.ext_iff.1 (S.injective_inCollar h)).2
  have hcases : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := fun {s} hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact .inl h.symm
    rcases hs.2.eq_or_lt with h' | h'
    exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]
  have hint : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (𝓡∂ 4).IsInteriorPoint (γ i s) := by
    rintro (_ | y) s hs
    · show (𝓡∂ 4).IsInteriorPoint (β s)
      rw [hβm s hs]
      exact hinner _
    · show (𝓡∂ 4).IsInteriorPoint (α y s)
      rw [hαm y s hs]
      exact hinner _
  have hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, γ i s = γ j u → i = j ∧ s = u := by
    have hne : ∀ (y : F) {s u : ℝ}, s ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → α y s ≠ β u := by
      intro y s u hs hu h
      rcases hcases hs with rfl | rfl | hs <;> rcases hcases hu with rfl | rfl | hu
      all_goals try simp only [hα0, hα1, hβ0, hβ1] at h
      all_goals try rw [hαm y s hs] at h
      all_goals try rw [hβm u hu] at h
      · exact S.inEnd_ne_incl _ _ h
      · exact inEnd_ne_outEnd _ _ h
      · exact S.inEnd_ne_incl _ _ h
      · exact S.outEnd_ne_incl _ _ h
      · obtain ⟨τ, hτ⟩ := HandleCalculus.exists_eq_crossing (hF y.1 y.2)
        refine hsep y 0 τ ?_
        change orbitPoint φ κ' (τ, crossMap φ κ κ' y.1) = κ y.1 at hτ
        rw [← hout h, hτ]
        exact S.isFlow.map_zero _
      · exact S.outEnd_ne_incl _ _ h
      · exact hp (f := orbitPoint φ κ) (fun a => .inl (mem_range_self a)) _ (hι h)
      · exact S.outEnd_ne_incl _ _ h.symm
      · exact hsep y _ _ (hι h)
    rintro (_ | y) (_ | y') s hs u hu h
    · refine ⟨rfl, ?_⟩
      change β s = β u at h
      rcases hcases hs with rfl | rfl | hs <;> rcases hcases hu with rfl | rfl | hu
      all_goals try simp only [hβ0, hβ1] at h
      all_goals try rw [hβm s hs] at h
      all_goals try rw [hβm u hu] at h
      · rfl
      · exact (S.outEnd_ne_incl _ _ h.symm).elim
      · exact (hp (f := orbitPoint φ κ') (fun a => .inr (mem_range_self a)) _ (hι h).symm).elim
      · exact (S.outEnd_ne_incl _ _ h).elim
      · rfl
      · exact (S.outEnd_ne_incl _ _ h).elim
      · exact (hp (f := orbitPoint φ κ') (fun a => .inr (mem_range_self a)) _ (hι h)).elim
      · exact (S.outEnd_ne_incl _ _ h.symm).elim
      · have e := congrArg Prod.fst (S.injective_high (hι h))
        exact hlog hs hu (add_right_cancel e)
    · exact (hne y' hu hs h.symm).elim
    · exact (hne y hs hu h).elim
    · change α y s = α y' u at h
      rcases hcases hs with rfl | rfl | hs <;> rcases hcases hu with rfl | rfl | hu
      all_goals try simp only [hα0, hα1] at h
      all_goals try rw [hαm y s hs] at h
      all_goals try rw [hαm y' u hu] at h
      · exact ⟨congrArg some (Subtype.ext (hin h)), rfl⟩
      · exact (inEnd_ne_outEnd _ _ h).elim
      · exact (S.inEnd_ne_incl _ _ h).elim
      · exact (inEnd_ne_outEnd _ _ h.symm).elim
      · exact ⟨congrArg some (hcross _ _ (hout h)), rfl⟩
      · exact (S.outEnd_ne_incl _ _ h).elim
      · exact (S.inEnd_ne_incl _ _ h.symm).elim
      · exact (S.outEnd_ne_incl _ _ h.symm).elim
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (S.injective_low (hι h))
        exact ⟨congrArg some (Subtype.ext e₂), hlog hs hu e₁⟩
  have hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, γ i s ∈ ⋃ i, γ i '' Icc 0 1 := fun i s hs =>
    mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩
  have hsol : ∀ t : ℝ, ∃ s ∈ Ioo (0 : ℝ) 1, Real.log (s / (1 - s)) = t := fun t => by
    have h := Real.exp_pos t
    refine ⟨Real.exp t / (1 + Real.exp t),
      ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
    rw [show Real.exp t / (1 + Real.exp t) / (1 - Real.exp t / (1 + Real.exp t)) = Real.exp t by
      field_simp; ring, Real.log_exp]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  refine ⟨_, SpinC.isEmbeddedOneManifold_range γ (by rintro (_ | y) <;> [exact hβs; exact hαs y])
    (by rintro (_ | y) <;> [exact hβi; exact hαi y]) hint hinj, hβ0 ▸ hmem none 0 h01.1,
    fun y hy => ⟨hα0 ⟨y, hy⟩ ▸ hmem (some ⟨y, hy⟩) 0 h01.1,
      hα1 ⟨y, hy⟩ ▸ hmem (some ⟨y, hy⟩) 1 h01.2, fun t => ?_⟩,
    hβ1 ▸ hmem none 1 h01.2, fun t => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := hsol t
    exact hαm ⟨y, hy⟩ s hs ▸ hmem (some ⟨y, hy⟩) s (Ioo_subset_Icc_self hs)
  · obtain ⟨s, hs, hst⟩ := hsol (t - d)
    have h := hmem none s (Ioo_subset_Icc_self hs)
    rw [show γ none s = β s from rfl, hβm s hs, hst, sub_add_cancel] at h
    exact h

end IsSaddleFlow

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
