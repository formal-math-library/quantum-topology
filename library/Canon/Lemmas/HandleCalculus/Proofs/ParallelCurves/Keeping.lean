/-
Isotopy extension which keeps a curve crossed once by every member of the family.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopyFixing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# Isotopy extension along a crossing curve

A smooth family of curves each of which crosses a given curve once is followed by maps isotopic
to the identity which carry that curve to itself: near a time the members are graphs in a band
one of whose fibres runs along the given curve, and the points of this fibre move inside it.

## Main results

* `HandleCalculus.eventually_exists_isotopy_fibre`: the motion near one time.
* `HandleCalculus.exists_isIsotopicToIdIn_of_family_keeping`: the whole family.
-/

open Set Function Filter Module Canon
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- A curve near the core of a band in a smooth family is carried to by a map isotopic to the
identity inside the band.  If the curve starts on the fibre over zero, this map keeps the
fibre. -/
theorem eventually_exists_isotopy_fibre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] {e : ℝ × ℝ → M} (hE : finrank ℝ E = 2) (he : IsAnnularBand I e)
    {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Φ) (hper : ∀ u t, Φ (u, t + 1) = Φ (u, t))
    {u₀ : ℝ} (hmid : ∀ t, Φ (u₀, t) = e (t, 0)) :
    ∀ᶠ u in 𝓝 u₀, Φ (u, 0) ∈ range (fun s => e (0, s)) →
      ∃ h, IsIsotopicToIdIn I (range e) h ∧ (∀ t, h (Φ (u₀, t)) = Φ (u, t)) ∧
        h '' range (fun s => e (0, s)) = range fun s => e (0, s) := by
  obtain ⟨U, l, hU, hu₀, hl, hprop, hl₀⟩ :=
    (he.isSmoothBand one_pos).exists_lift hE hΦ hper hmid
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let D : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => χ z.2.2 • (l (z.1, z.2.1) - (z.2.1, 0))
  have hopen : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ univ) :=
    (χ.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.smul
      ((hl.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn)
        fun z hz => ⟨hz.1, trivial⟩).sub
        ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffOn)
  have hd : ∀ u ∈ U, ∀ x, HasFDerivAt (fun y => D (u, y))
      ((fderiv ℝ D (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x := fun u hu x =>
    ((hD.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨hu, trivial⟩)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right u x)
  have hzero : ∀ u (q : ℝ × ℝ), 1 / 2 ≤ |q.2| → D (u, q) = 0 := fun u q hq => by
    show χ q.2 • _ = _
    rw [χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_smul]
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ‖(fderiv ℝ D (u, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖ < 1 / 2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 : (fderiv ℝ D (u₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) = 0 :=
      (hd u₀ hu₀ x).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
        (.of_forall fun y => by simp [D, hl₀]))
    exact ((((hD.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
      (hopen.mem_nhds ⟨hu₀, trivial⟩))).clm_comp continuousAt_const).norm.eventually_lt
      continuousAt_const (by show ‖_‖ < (1 / 2 : ℝ); rw [h0, norm_zero]; norm_num)
  have hlift : ∀ᶠ u in 𝓝 u₀, |(l (u, 0)).1| < 1 :=
    ((hl.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds
      (show ((u₀, 0) : ℝ × ℝ) ∈ U ×ˢ univ from ⟨hu₀, trivial⟩))).fst.abs.comp
        (f := fun u : ℝ => (u, (0 : ℝ))) (x := u₀)
        (continuous_id.prodMk continuous_const).continuousAt).eventually_lt
      continuousAt_const (by simp [hl₀])
  filter_upwards [hev, hlift, hU.mem_nhds hu₀] with u hsmall hclose hu ⟨c, hc⟩
  have hper' : ∀ q, D (u, q + (1, 0)) = D (u, q) := fun q => by
    show χ (q + ((1 : ℝ), 0)).2 • _ = χ q.2 • _
    simp only [Prod.fst_add, Prod.snd_add, add_zero, (hprop u hu q.1).2.2]
    congr 1
    ext <;> simp
  have hint : ∀ (m : ℤ) q, D (u, q + ((m : ℝ), 0)) = D (u, q) := fun m q => by
    simpa using (show Periodic (fun y => D (u, y)) ((1 : ℝ), (0 : ℝ)) from hper').zsmul m q
  have hbound : ∀ q, ‖fderiv ℝ (fun y => D (u, y)) q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    rcases le_or_gt |q.2| 1 with hq | hq
    · have hq' := hsmall (q + (((-⌊q.1⌋ : ℤ) : ℝ), 0)) ⟨by
        rw [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg q.1, (Int.fract_lt_one q.1).le⟩, by simpa using abs_le.1 hq⟩
      rw [← (hd u hu _).fderiv, ← fderiv_comp_add_right, funext (hint _)] at hq'
      exact hq'.le
    · have : (fun y => D (u, y)) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(continuous_snd.abs.tendsto q).eventually_const_lt
          (show (1 / 2 : ℝ) < |q.2| by linarith)] with y hy
        exact hzero u y hy.le
      rw [this.fderiv_eq, fderiv_fun_const]
      simp
  obtain ⟨g, hg, hge⟩ := he.exists_isIsotopicToIdIn_apply_eq_add hper' (hzero u)
    (exists_displacement_isotopy (X := fun y => D (u, y)) (hD.comp_contDiff
      (contDiff_const.prodMk contDiff_id) fun x => ⟨hu, trivial⟩) hbound)
    (V := range e) fun x s _ => mem_range_self _
  have hl0 : l (u, 0) = (0, c) := by
    obtain ⟨h₂, m, h₁⟩ := he.injective_mod (0, c) (l (u, 0)) (hc.trans (hprop u hu 0).2.1.symm)
    simp only [zero_add] at h₁ h₂
    rw [h₁] at hclose
    exact Prod.ext (by rw [h₁, int_eq_zero_of_abs_lt hclose, Int.cast_zero]) h₂.symm
  have hfib : ∀ s, g (e (0, s)) = e (0, s + χ s * c) := fun s => by
    rw [hge]
    congr 1
    show ((0 : ℝ), s) + χ s • (l (u, 0) - (0, 0)) = _
    rw [hl0]
    ext <;> simp
  refine ⟨g, hg, fun t => ?_, ?_⟩
  · rw [hmid, hge]
    show e ((t, 0) + χ 0 • (l (u, t) - (t, 0))) = _
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul,
      add_sub_cancel, (hprop u hu t).2.1]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, (hfib s).symm⟩
    · rintro _ ⟨s, rfl⟩
      have hb : ∀ s, |χ s * c| ≤ |c| := fun s => by
        rw [abs_mul, abs_of_nonneg (χ.nonneg' s)]
        exact mul_le_of_le_one_left (abs_nonneg c) χ.le_one
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show s - |c| ≤ s + |c| by
        linarith [abs_nonneg c]) (f := fun s => s + χ s * c)
        (continuous_id.add (χ.continuous.mul continuous_const)).continuousOn
        (show s ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (s - |c|))).2],
          by linarith [(abs_le.1 (hb (s + |c|))).1]⟩)
      exact ⟨_, ⟨t, rfl⟩, (hfib t).trans (congrArg (fun r => e (0, r)) ht)⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A smooth family of curves in an open set, each of which crosses a curve `y` once, at its
parameter zero, is followed by maps isotopic to the identity inside the set which keep `y`. -/
theorem exists_isIsotopicToIdIn_of_family_keeping (o : ManifoldOrientation (𝓡 2) F)
    {H : ℝ × ℝ → F} (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H)
    (hper : ∀ u t, H (u, t + 1) = H (u, t)) {U : Set F} (hU : IsOpen U)
    {y : SimpleClosedCurve (𝓡 2) F} (h0 : ∀ u ∈ Icc (0 : ℝ) 1, H (u, 0) ∈ y.range)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ γ : SimpleClosedCurve (𝓡 2) F, (∀ t, γ t = H (u, t)) ∧
      γ.range ⊆ U ∧ y.IsTransverse γ ∧ ∀ s t, y s = γ t → ∃ m : ℤ, t = m) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ (∀ t, h (H (0, t)) = H (1, t)) ∧
      h '' y.range = y.range := by
  refine isPreconnected_Icc.induction₂'
    (fun a b => ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ (∀ t, h (H (a, t)) = H (b, t)) ∧
      h '' y.range = y.range)
    (fun a ha => ?_)
    (fun a b c _ _ _ ⟨g, hg, hab, hgy⟩ ⟨g', hg', hbc, hgy'⟩ => ⟨g' ∘ g, hg'.comp hg,
      fun t => by simp [hab, hbc], by rw [image_comp, hgy, hgy']⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨γ, hγ, hγU, hyγ, hone⟩ := hfam a ha
  obtain ⟨s₀, hs₀⟩ := h0 a ha
  obtain ⟨y₁, hy₁, hr₁, -⟩ := y.exists_shift s₀
  have h₁ : y₁ 0 = γ 0 := by rw [hy₁, zero_add, hγ]; exact hs₀
  have hone₁ : ∀ s t, y₁ s = γ t → ∃ m : ℤ, s = m := fun s t hst => by
    obtain ⟨m, rfl⟩ := hone (s + s₀) t (by rw [← hy₁, hst])
    have hm : γ m = γ 0 := by simpa using γ.periodic.int_mul m 0
    obtain ⟨k, hk⟩ := y₁.injective_mod 0 s (h₁.trans (hm.symm.trans hst.symm))
    exact ⟨k, by rw [hk, zero_add]⟩
  obtain ⟨e, w, -, hb, hcore, heU⟩ :=
    exists_isFibredBand o h₁ (hyγ.of_range_eq hr₁ rfl) hone₁ hU hγU
  obtain ⟨he', hrange⟩ := hb.band.isBand_squeezeLine
  set e' : ℝ × ℝ → F := fun q => e (q.1, squeezeLine w q.2)
  have hfib : y.range ∩ range e' = range fun s => e' (0, s) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hz, hz'⟩
      rw [← hr₁] at hz
      obtain ⟨t, rfl⟩ := hz
      obtain ⟨s, hs, hse⟩ := hb.exists_of_mem_strip (hrange ▸ hz')
      exact ⟨_, (congrArg (fun r => e (0, r)) (squeezeLine_tan hb.band.pos hs)).trans hse.symm⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨hr₁ ▸ ⟨_, (hb.fibre _ (abs_squeezeLine_lt hb.band.pos s)).symm⟩, mem_range_self _⟩
  have hnear : ∀ᶠ b in 𝓝[Icc 0 1] a, H (b, 0) ∈ range e' :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hH.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        ((Band.isOpenMap_band he').isOpen_range.mem_nhds ⟨(0, 0), by
          simp [e', squeezeLine, hcore, hγ]⟩))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_exists_isotopy_fibre finrank_euclideanSpace_fin he' hH hper fun t => by
      simp [e', squeezeLine, hcore, hγ]), self_mem_nhdsWithin, hnear] with b hb' hbI hbe
  obtain ⟨h, hh, hab, hfix⟩ := hb' (hfib ▸ ⟨h0 b hbI, hbe⟩)
  have hy : h '' y.range = y.range := by
    rw [← inter_union_sdiff y.range (range e'), image_union, hfib, hfix]
    congr 1
    exact (image_congr fun z hz => hh.apply_of_notMem hz.2).trans (image_id' _)
  obtain ⟨g, hg, hl, -⟩ := hh.exists_inverse
  exact ⟨⟨h, hh.mono (hrange ▸ heU), hab, hy⟩, g, hg.mono (hrange ▸ heU),
    fun t => by rw [← hab t]; exact hl _, by conv_lhs => rw [← hy]; exact hl.image_image _⟩

end HandleCalculus

end
