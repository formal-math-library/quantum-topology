/-
The functional along a part of a neck where the equation has another term.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SliceBound

/-!
# The functional along a slab

The slices of a monopole follow the gradient of the functional, and the functional decreases.  If
the equation has another term for some time, which grows linearly in the spinor, then the functional
may increase, but by no more than a multiple of this time.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_fieldInner_le`: the slope, for all terms of linear
  growth.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_functional_add`: the derivative.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.functional_sub_le`: the increase.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (contMDiff_direction isFiniteMeasure_frameVolume)

/-- **The gradient against a term of linear growth.** -/
theorem SliceDatum.exists_fieldInner_le (D : SliceDatum) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x r, IsSmoothField x → IsSmoothField r →
      fieldNorm D.frame 0 r ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) →
      -fieldInner D.frame (gradient D.isLocalFrameOn D.field D.perturbation x)
        (gradient D.isLocalFrameOn D.field D.perturbation x + r) ≤ C := by
  obtain ⟨B', hB'⟩ := D.isTame.linear_bound
  have he := D.isLocalFrameOn
  have hdir := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have := isFiniteMeasure_frameVolume he
  obtain ⟨K, hK0, hK⟩ := exists_sliceEnergy_le_of_linear he D.field D.contMDiff_field
    D.field_ne_zero B'
  set S := (frameVolume D.frame).real univ
  have hS : 0 ≤ S := measureReal_nonneg
  set ε : ℝ := 1 / (8 * K * B ^ 2 + 1) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨B ^ 2 * (1 + S / (4 * ε) + ε * K), by positivity, fun x r hx hr hB => ?_⟩
  set g := gradient he D.field D.perturbation x
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have hq : IsSmoothField (D.perturbation x) := isSmoothField_apply D.isTame.smooth hx
  have hg : IsSmoothField g := isSmoothField_apply (isSmoothMap_gradient hdir D.isTame.smooth) hx
  have h1 : sliceEnergy he D.field x ≤ K * (1 + 4 * fieldInner D.frame g g) :=
    (hK x _ hx hq (hB' x hx)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (fieldNorm_zero_sq_le_fieldInner he hg) 1) hK0)
  have h2 : N ≤ ε * sliceEnergy he D.field x + S / (4 * ε) := integral_norm_sq_le he hdir hx hε0
  have h3 : fieldInner D.frame r r ≤ 2 * B ^ 2 * (1 + N) := by
    have h3 : fieldNorm D.frame 0 r ^ 2 ≤ (B * (√N + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
    have h4 := fieldInner_le_half_add he hr hr
    rw [mul_pow] at h3
    have h5 : (√N + 1) ^ 2 ≤ 2 * (1 + N) := by
      nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg B)
    linarith
  have h4 : 0 ≤ fieldInner D.frame (g + r) (g + r) := fieldInner_self_nonneg _ _
  have hgr : IsSmoothField (g + r) := ⟨hg.1.add hr.1, hg.2.add hr.2⟩
  have hsymm : fieldInner D.frame r g = fieldInner D.frame g r := by
    simp only [fieldInner, real_inner_comm, mul_comm]
  rw [fieldInner_add_left he hg hr hgr, fieldInner_add_right he hg hg hr,
    fieldInner_add_right he hr hg hr, hsymm] at h4
  rw [fieldInner_add_right he hg hg hr]
  have h5 : 8 * K * B ^ 2 * ε ≤ 1 := by
    rw [hε, mul_one_div, div_le_one (by positivity)]
    linarith
  have h6 : 0 ≤ fieldInner D.frame g g := fieldInner_self_nonneg _ _
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  have h8 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left h1 hε0.le) _)) (sq_nonneg B)
  linarith

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {v : M → PairSpace}

/-- **The functional of a monopole along a neck**, if the equation has the further term `r`. -/
theorem hasDerivAt_functional_add (N : S.Neck) (hv : S.pairs.IsSmooth v) {t : ℝ}
    (ht : t ∈ N.times) {r : ℝ → MonopoleFloer.Field N.datum.Slice}
    (h : ∀ y, S.equation v (N.map (t, y)) +
      N.datum.pathEquiv (0, fun s => N.datum.perturbation (N.slice v s) + r s) (t, y) = 0) :
    let g := gradient N.datum.isLocalFrameOn N.datum.field N.datum.perturbation (N.slice v t)
    HasDerivAt (fun s => N.datum.functional (N.slice v s))
      (-fieldInner N.datum.frame g (g + r t)) t := by
  intro g
  rcases isEmpty_or_nonempty N.datum.Slice with hY | hY
  · have h1 : (fun s => N.datum.functional (N.slice v s)) = fun _ => N.datum.functional 0 :=
      funext fun s => congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    rw [h1, fieldInner, Measure.eq_zero_of_isEmpty (frameVolume _), integral_zero_measure, neg_zero]
    exact hasDerivAt_const t _
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hdir := contMDiff_direction he N.datum.field hu h0
  have hq := isSmoothMap_gradient hdir N.datum.isTame.smooth
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c t) :=
    (contDiff_fst.comp_contMDiff hz).comp (contMDiff_const.prodMk contMDiff_id)
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have hzv : z t = N.slice v t := hcz.self_of_nhds.2
  have hzt : IsSmoothField (z t) := MonopoleKnot.isSmoothField_slice hzs t
  have hg : IsSmoothField g := isSmoothField_apply hq (hzv ▸ hzt)
  have hgz : gradient he N.datum.field N.datum.perturbation (z t) = g := by rw [hzv]
  refine ((N.datum.isGradientOf_functional.hasDerivAt_comp he hq hzs t).congr_deriv ?_)
    |>.congr_of_eventuallyEq (hcz.mono fun s hs => congrArg _ hs.2.symm)
  have h1 := N.timeDeriv_add_gradient_add hv ht
    (q := fun _ => N.datum.perturbation (N.slice v t) + r t) h hz hcz
  rw [gradient_eq_add, ← hzv, ← add_assoc (gradient _ _ _ _), ← gradient_eq_add he N.datum.field
    N.datum.perturbation, hgz, add_right_comm, ← eq_neg_iff_add_eq_zero] at h1
  have h2 := fieldInner_add_right he hg (MonopoleKnot.isSmoothField_slice
    (isSmoothFamily_timeDeriv hzs 1) t) (isSmoothField_orbitDirection hc hdir hzt)
  have h3 : fieldInner N.datum.frame g (orbitDirection he N.datum.field (z t) (c t)) = 0 :=
    hgz ▸ fieldInner_gradient_orbitDirection hc hu h0 N.datum.isTame hzt
  rw [h1, h3, add_zero] at h2
  rw [hgz, ← h2]
  simp only [fieldInner, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inner_neg_right, mul_neg,
    Finset.sum_neg_distrib]
  rw [← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- **The functional along a slab**: the further term is zero but for the times between `a'` and
`b'`, and there it makes the functional grow at most with the slope `C`. -/
theorem functional_sub_le (N : S.Neck) (hv : S.pairs.IsSmooth v)
    {r : ℝ → MonopoleFloer.Field N.datum.Slice} {a a' b' b : ℝ} (ha : a ≤ a') (hab : a' ≤ b')
    (hb : b' ≤ b) (ht : Icc a b ⊆ N.times) (h : ∀ t ∈ Icc a b, ∀ y, S.equation v (N.map (t, y)) +
      N.datum.pathEquiv (0, fun s => N.datum.perturbation (N.slice v s) + r s) (t, y) = 0)
    (hr : ∀ t ∉ Icc a' b', r t = 0) {C : ℝ} (hC : ∀ t ∈ Icc a' b', -fieldInner N.datum.frame
      (gradient N.datum.isLocalFrameOn N.datum.field N.datum.perturbation (N.slice v t))
      (gradient N.datum.isLocalFrameOn N.datum.field N.datum.perturbation (N.slice v t) +
        r t) ≤ C) :
    N.datum.functional (N.slice v b) - N.datum.functional (N.slice v a) ≤ C * (b' - a') := by
  have h1 (t : ℝ) (hab : t ∈ Icc a b) := N.hasDerivAt_functional_add hv (ht hab) (h t hab)
  have key {s t c : ℝ} (hs : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hc : ∀ u ∈ Ioo s t,
      deriv (fun s => N.datum.functional (N.slice v s)) u ≤ c) :
      N.datum.functional (N.slice v t) - N.datum.functional (N.slice v s) ≤ c * (t - s) := by
    have h1 (u : ℝ) (hu : u ∈ Icc s t) := h1 u ⟨hs.trans hu.1, hu.2.trans htb⟩
    exact (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le
      (f := fun u => N.datum.functional (N.slice v u))
      (fun u hu => (h1 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (h1 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => hc u (interior_Icc (a := s) ▸ hu)) s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  have h0 (t : ℝ) (hab : t ∈ Icc a b) (ht : t ∉ Icc a' b') :
      deriv (fun s => N.datum.functional (N.slice v s)) t ≤ 0 := by
    rw [(h1 t hab).deriv, hr t ht, add_zero]
    exact neg_nonpos.2 (fieldInner_self_nonneg _ _)
  have h2 := key le_rfl ha (hab.trans hb) fun u hu =>
    h0 u ⟨hu.1.le, hu.2.le.trans (hab.trans hb)⟩ fun h => h.1.not_gt hu.2
  have h3 := key ha hab hb fun u hu =>
    (h1 u ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩).deriv.trans_le (hC u (Ioo_subset_Icc_self hu))
  have h4 := key (ha.trans hab) hb le_rfl fun u hu =>
    h0 u ⟨(ha.trans hab).trans hu.1.le, hu.2.le⟩ fun h => h.2.not_gt hu.1
  linarith

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
