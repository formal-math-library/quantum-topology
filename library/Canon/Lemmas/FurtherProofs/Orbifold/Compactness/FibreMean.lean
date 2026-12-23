/-
Means of nearly parallel sections over the fibres of the manifold over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.SquareLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Means over the fibres

A section on the manifold over an orbifold which is nearly parallel near a point has a mean over the
fibres, which is nearly parallel too.  If the moves which keep the point nearly keep the value
there, then the mean has no zeros near the point, on a neighbourhood which does not depend on the
section and the bundle.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_fibreMean`
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Inequalities between continuous functions hold if they hold at the regular points. -/
private theorem le_of_regular {W : Set (Cover I X)} (hW : IsOpen W) {φ : X → ℝ} {c : ℝ}
    (h : ∀ u ∈ W, u ∈ regular → φ (proj u) ≤ c) {u : Cover I X} (hu : u ∈ W)
    (hφ : ContinuousAt φ (proj u)) : φ (proj u) ≤ c := by
  by_contra! hn
  obtain ⟨v, hv, hvc, hvW⟩ := dense_regular.inter_nhds_nonempty
    ((continuous_proj.continuousAt.eventually (hφ.eventually_const_lt hn)).and (hW.mem_nhds hu))
  exact (h v hvW hv).not_gt hvc

omit [FiniteDimensional ℝ V] in
private theorem norm_mean_le {ι : Type*} {a : Finset ι} (ha : (0 : ℝ) < a.card) {v : ι → V} {c : ℝ}
    (h : ∀ m ∈ a, ‖v m‖ ≤ c) : ‖(a.card : ℝ)⁻¹ • ∑ m ∈ a, v m‖ ≤ c := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
  refine (norm_sum_le_of_le a h).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

variable [T2Space X] [MeasurableSpace E] [BorelSpace E]

/-- **Means over the fibres** of nearly parallel sections. -/
theorem MetricFrame.exists_fibreMean (T : MetricFrame I X n) (x₀ : X) {O : Set (Cover I X)}
    (hO : O ∈ 𝓝 (lift x₀)) (δ : ℝ) : ∃ U, IsOpen U ∧ x₀ ∈ U ∧
      ∀ (F : MetricBundle T V) (s : Cover I X → V),
        (∀ u ∈ O, F.cover.IsSmoothAt s u ∧ ‖s u‖ = 1 ∧ ‖F.cover.gradient s u‖ ≤ δ) →
        (∀ m : Move I X, lift x₀ ∈ (move m).source → move m (lift x₀) = lift x₀ →
          ‖F.along m s (lift x₀) - s (lift x₀)‖ ≤ 1 / 4) →
        ∃ f, F.IsSmooth f ∧ ∀ x ∈ U, 1 / 2 ≤ ‖f x‖ ∧ ‖F.gradient f x‖ ≤ δ := by
  set y : Cover I X := lift x₀ with hy
  obtain ⟨W, a, hyW, hWO, hW, hfix⟩ := exists_isUniformized_centred hO
  have := locallyCompactSpace_quotient I X
  obtain ⟨C, hC, hxC, hCP⟩ := exists_compact_subset (isOpenMap_proj W hW.isOpen)
    ⟨y, hyW, proj_lift x₀⟩
  -- a cutoff
  obtain ⟨θ, hθ, hθ1, hθ0, -⟩ := exists_isSmoothFunction_one_nhds I isClosed_singleton
    (singleton_subset_iff.2 hxC)
  rw [nhdsSet_singleton] at hθ1
  obtain ⟨U₀, hθU, hU₀, hxU₀⟩ := eventually_nhds_iff.1 hθ1
  have hθc : HasCompactSupport θ := HasCompactSupport.intro hC fun x hx => hθ0 x hx
  have hθW : tsupport θ ⊆ proj '' W := (closure_minimal (fun x hx => by
    by_contra h
    exact hx (hθ0 x h)) hC.isClosed).trans hCP
  have hUW {x : X} (hx : x ∈ U₀) : ∃ u ∈ W ∩ proj ⁻¹' U₀, proj u = x := by
    obtain ⟨u, hu, rfl⟩ := hθW (subset_tsupport θ (by simp [hθU x hx] : θ x ≠ 0))
    exact ⟨u, ⟨hu, hx⟩, rfl⟩
  have hWo : IsOpen (W ∩ proj ⁻¹' U₀) := hW.isOpen.inter (hU₀.preimage continuous_proj)
  have hyU₀ : y ∈ W ∩ proj ⁻¹' U₀ := ⟨hyW, by rwa [mem_preimage, hy, proj_lift]⟩
  have hb : IsUniformized (W ∩ proj ⁻¹' U₀) a := hW.inter_preimage hU₀
  have ha : (0 : ℝ) < a.card := by
    obtain ⟨m, hm, -⟩ := hW.surjOn hyW ⟨hyW, rfl⟩
    exact_mod_cast Finset.card_pos.2 ⟨m, hm⟩
  -- a neighbourhood on which functions with small derivatives vary little
  obtain ⟨N, hN, hNfin⟩ := T.cover.volume.finiteAt_nhds y
  obtain ⟨Q, hQs, hQo, hyQ⟩ := mem_nhds_iff.1 (inter_mem hN (hWo.mem_nhds hyU₀))
  set K : ℝ≥0∞ := 1 + (T.cover.volume.restrict Q) univ ^ (n + 2 : ℝ≥0∞).toReal⁻¹ *
    ENNReal.ofReal (2 * δ) with hK
  have hK' : K ≠ ⊤ := by
    have h1 : (T.cover.volume.restrict Q) univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact ((measure_mono fun u hu => (hQs hu).1).trans_lt hNfin).ne
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) h1) ENNReal.ofReal_ne_top⟩
  obtain ⟨P, hP, hPK⟩ := (InstantonKnot.MetricBundle.trivial T.cover ℝ
    ).exists_nhds_enorm_read_sub_le y (p := n + 2) (by exact_mod_cast (by lia : 1 < n + 2))
    (by exact_mod_cast (by lia : n < n + 2)) (by norm_num) (hQo.mem_nhds hyQ) hK'
    (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨P', hP's, hP'o, hyP'⟩ := mem_nhds_iff.1 (inter_mem hP (hWo.mem_nhds hyU₀))
  refine ⟨proj '' P', isOpenMap_proj P' hP'o, ⟨y, hyP', proj_lift x₀⟩, fun F s hs hsy => ?_⟩
  have hsW {u : Cover I X} (hu : u ∈ W) := hs u (hWO hu)
  -- the section with small support and its sum over the fibres
  set χ : Cover I X → ℝ := W.indicator (θ ∘ proj) with hχ
  have hχW : tsupport χ ⊆ W :=
    (hW.tsupport_indicator_comp_proj_subset hθc hθW).trans inter_subset_left
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := InstantonKnot.MetricBundle.isSmooth_trivial.1
    (((MetricBundle.isSmooth_trivial (T := T)).2 hθ).indicator_comp_proj hθc hW hθW)
  have h1 : tsupport (fun u => χ u • s u) ⊆ tsupport χ := tsupport_smul_subset_left χ s
  have h2 : F.cover.IsSmooth fun u => χ u • s u :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun u => by
      by_cases hu : u ∈ W
      · exact (hsW hu).1.smul (hχs u)
      · exact (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt u).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hu (hχW (h1 h)))
  obtain ⟨g, hg, -, hgW⟩ := F.exists_push hW h2
    (hW.hasCompactSupport_indicator_comp_proj hθc hθW).smul_right (h1.trans hχW)
  have h3 {u : Cover I X} (hu : u ∈ W ∩ proj ⁻¹' U₀) {m : Move I X} (hm : m ∈ a) :
      (fun u => χ u • s u) =ᶠ[𝓝 (move m u)] s := by
    filter_upwards [hWo.mem_nhds (hb.mapsTo hm hu)] with v hv
    simp [hχ, hv.1, hθU _ hv.2]
  set f : X → V := fun x => (a.card : ℝ)⁻¹ • g x with hf
  have hfs : F.IsSmooth f := hg.const_smul _
  have h4 {u : Cover I X} (hu : u ∈ W ∩ proj ⁻¹' U₀) (hur : u ∈ regular) :
      f (proj u) = (a.card : ℝ)⁻¹ • ∑ m ∈ a, s (move m u) := by
    rw [hf]
    dsimp only
    rw [(hgW u hu.1 hur).1]
    exact congrArg _ (Finset.sum_congr rfl fun m hm => (h3 hu hm).eq_of_nhds)
  have h5 {u : Cover I X} (hu : u ∈ W ∩ proj ⁻¹' U₀) (hur : u ∈ regular) :
      F.gradient f (proj u) = (a.card : ℝ)⁻¹ • ∑ m ∈ a, F.cover.gradient s (move m u) := by
    ext i : 1
    rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine (MetricBundle.deriv_const_smul (hg.isDiffAt _) _).trans ?_
    rw [(hgW u hu.1 hur).2 i]
    exact congrArg _ (Finset.sum_congr rfl fun m hm =>
      InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq (h3 hu hm) i)
  have h6 {x : X} (hx : x ∈ U₀) : ‖f x‖ ≤ 1 ∧ ‖F.gradient f x‖ ≤ δ := by
    obtain ⟨u, hu, rfl⟩ := hUW hx
    refine ⟨le_of_regular hWo (φ := fun x => ‖f x‖) (fun v hv hvr => ?_) hu
      (hfs.isSmoothAt _).continuousAt_norm, le_of_regular hWo (φ := fun x => ‖F.gradient f x‖)
        (fun v hv hvr => ?_) hu (hfs.isSmoothAt _).gradient.continuousAt_norm⟩
    · rw [h4 hv hvr]
      exact norm_mean_le ha fun m hm => (hsW (hb.mapsTo hm hv).1).2.1.le
    · rw [h5 hv hvr]
      exact norm_mean_le ha fun m hm => (hsW (hb.mapsTo hm hv).1).2.2
  -- the value at the point
  have h7 : f x₀ = (a.card : ℝ)⁻¹ • ∑ m ∈ a, F.along m s y := by
    set k := T.cover.index y
    have h8 {m : Move I X} (hm : m ∈ a) : F.cover.IsSmoothAt (F.along m s) y :=
      F.isSmoothAt_along (hsW (hW.mapsTo hm hyW)).1 (hW.subset_source hm hyW)
    refine (F.cover.turn k y).injective ?_
    have h9 := eq_of_eventually_regular (f := F.cover.read k (f ∘ proj))
      (g := fun u => (a.card : ℝ)⁻¹ • ∑ m ∈ a, F.cover.read k (F.along m s) u) (u := y)
      (ContMDiffAt.continuousAt (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hfs y))
      ((tendsto_finsetSum _ fun m hm => ContMDiffAt.continuousAt (h8 hm)).const_smul _) (by
        filter_upwards [hWo.mem_nhds hyU₀] with u hu hur
        simp only [InstantonKnot.MetricBundle.read, Function.comp_apply, h4 hu hur, map_smul,
          map_sum]
        refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
        rw [F.along_eq ⟨hW.subset_source hm hu.1, .inl hur⟩])
    simpa only [InstantonKnot.MetricBundle.read, Function.comp_apply, hy, proj_lift, map_smul,
      map_sum] using h9
  have h8 : 3 / 4 ≤ ‖f x₀‖ := by
    have h9 : ‖f x₀ - s y‖ ≤ 1 / 4 := by
      have h10 : s y = (a.card : ℝ)⁻¹ • ∑ _m ∈ a, s y := by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ ha.ne',
          one_smul]
      rw [h7, h10, ← smul_sub, ← Finset.sum_sub_distrib]
      exact norm_mean_le ha fun m hm => hsy m (hW.subset_source hm hyW) (hfix m hm)
    have h10 := norm_sub_norm_le (s y) (f x₀)
    rw [norm_sub_rev, (hsW hyW).2.1] at h10
    linarith
  -- the length varies little
  have hφ (v : Cover I X) (hv : v ∈ Q) : (InstantonKnot.MetricBundle.trivial T.cover ℝ).IsSmoothAt
      (fun u => ‖f (proj u)‖ ^ 2) v ∧ ‖‖f (proj v)‖ ^ 2‖ₑ ≤ K := by
    refine ⟨?_, le_trans ?_ le_self_add⟩
    · have h9 := hfs.contMDiff_inner hfs
      simp only [real_inner_self_eq_norm_sq] at h9
      exact ContMDiff.contMDiffAt h9
    · rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (norm_nonneg _) (h6 (hQs hv).2.2).1)
  have hφ' : eLpNorm ((InstantonKnot.MetricBundle.trivial T.cover ℝ).gradient
      fun u => ‖f (proj u)‖ ^ 2) (n + 2) (T.cover.volume.restrict Q) ≤ K := by
    refine (eLpNorm_le_of_ae_bound ?_).trans le_add_self
    filter_upwards [ae_restrict_mem hQo.measurableSet] with v hv
    obtain ⟨h9, h10⟩ := h6 (hQs hv).2.2
    refine (InstantonKnot.norm_gradient_norm_sq_le (G := F.cover) (w := f ∘ proj)
      (InstantonKnot.MetricBundle.IsSmooth.isDiffAt hfs v)).trans ?_
    have h11 : ‖F.cover.gradient (f ∘ proj) v‖ ≤ δ := by rwa [← hfs.gradient_comp_proj]
    have h12 := mul_le_mul h9 h11 (norm_nonneg _) zero_le_one
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h12.trans_eq (one_mul δ)) zero_le_two
  refine ⟨f, hfs, fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨?_, (h6 (hP's hu).2.2).2⟩
  have h9 := hPK _ hφ hφ' u (hP's hu).1
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h9
  have h10 : |‖f (proj u)‖ ^ 2 - ‖f (proj y)‖ ^ 2| ≤ 1 / 4 := h9
  rw [hy, proj_lift] at h10
  nlinarith [(abs_le.1 h10).1, norm_nonneg (f (proj u))]

end FurtherProofs.Orbifold
