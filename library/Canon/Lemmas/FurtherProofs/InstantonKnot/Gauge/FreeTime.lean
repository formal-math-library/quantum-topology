/-
The time on some of the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The time on some of the ends

The closures of two cylindrical ends do not meet, since the exhaustion grows from their common
boundary in one direction only.  So it can be changed to a function which is the time on some of
the ends alone.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.disjoint_closure`,
  `FurtherProofs.InstantonKnot.IsEndSystem.exists_time`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The places near a zero of a submersion where it is positive are joined to one place. -/
theorem exists_isPreconnected_of_hasStrictFDerivAt {f : E → ℝ} {f' : E →L[ℝ] ℝ} {a : E}
    (hf : HasStrictFDerivAt f f' a) (h0 : f a = 0) (h : f' ≠ 0) {U : Set E} (hU : U ∈ 𝓝 a) :
    ∃ z, ∀ᶠ y in 𝓝 a, 0 < f y → ∃ C ⊆ U ∩ {y | 0 < f y}, IsPreconnected C ∧ y ∈ C ∧ z ∈ C := by
  obtain ⟨v, hv⟩ : ∃ v, f' v = 1 := by
    obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero h
    exact ⟨(f' w)⁻¹ • w, by simp [hw]⟩
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h1 => by simp [h1] at hv
  obtain ⟨s, hs, hfs⟩ := hf.approximates_deriv_on_nhds (c := (2 * ‖v‖₊)⁻¹)
    (.inr (inv_pos.2 (mul_pos two_pos hv0)))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs hU)
  set t₀ := r / 2 / ‖v‖
  have ht₀ : 0 < t₀ := by positivity
  have hgrow {y : E} (hy : y ∈ ball a (r / 2)) {t : ℝ} (ht : t ∈ Icc 0 t₀) :
      y + t • v ∈ s ∩ U ∧ f y + t / 2 ≤ f (y + t • v) := by
    have h1 : ‖t • v‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, ← le_div_iff₀ hv0]
      exact ht.2
    have h2 : y + t • v ∈ s ∩ U := hrs <| by
      rw [mem_ball_iff_norm] at hy ⊢
      have := norm_add_le (y - a) (t • v)
      rw [sub_add_eq_add_sub] at this
      linarith
    refine ⟨h2, ?_⟩
    have h3 := hfs _ h2.1 y (hrs (ball_subset_ball (by linarith) hy)).1
    rw [add_sub_cancel_left, map_smul, hv, smul_eq_mul, mul_one, norm_smul,
      Real.norm_of_nonneg ht.1] at h3
    have h4 : ((2 * ‖v‖₊)⁻¹ : NNReal) * (t * ‖v‖) = t / 2 := by
      push_cast
      field_simp
    have h5 := (abs_le.1 (h3.trans_eq h4)).1
    linarith
  have hcont : ∀ᶠ y in 𝓝 a, -(t₀ / 2) < f y :=
    hf.continuousAt.eventually_const_lt (by rw [h0]; linarith)
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.and (ball_mem_nhds a (half_pos hr)))
  refine ⟨a + t₀ • v, ?_⟩
  filter_upwards [ball_mem_nhds a hδ] with y hy hfy
  refine ⟨segment ℝ y (y + t₀ • v) ∪ segment ℝ (y + t₀ • v) (a + t₀ • v), ?_,
    (convex_segment _ _).isPreconnected.union _ (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected, .inl (left_mem_segment ℝ _ _),
    .inr (right_mem_segment ℝ _ _)⟩
  rintro p (hp | hp)
  · rw [segment_eq_image'] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have h1 : θ * t₀ ∈ Icc 0 t₀ := ⟨mul_nonneg hθ.1 ht₀.le, mul_le_of_le_one_left ht₀.le hθ.2⟩
    have h2 := hgrow (hδf y hy).2 h1
    simp only [add_sub_cancel_left, smul_smul]
    exact ⟨h2.1.2, (hfy.trans_le (by linarith [h1.1])).trans_le h2.2⟩
  · rw [segment_eq_image'] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have h1 : y + θ • (a - y) ∈ ball a δ :=
      (convex_ball a δ).segment_subset hy (mem_ball_self hδ) (by
        rw [segment_eq_image']
        exact mem_image_of_mem _ hθ)
    have h2 := hgrow (hδf _ h1).2 (right_mem_Icc.2 ht₀.le)
    have h3 : y + t₀ • v + θ • (a + t₀ • v - (y + t₀ • v)) = y + θ • (a - y) + t₀ • v := by
      rw [add_sub_add_right_eq_sub]
      abel
    simp only [h3]
    exact ⟨h2.1.2, (by linarith [(hδf _ h1).1] : (0 : ℝ) < _ + t₀ / 2).trans_le h2.2⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]

/-- The places near a regular zero of a function where it is positive are joined to one place. -/
theorem exists_isPreconnected_of_mfderiv_ne_zero {τ : M → ℝ} {x : M}
    (hτ : ContMDiffAt I 𝓘(ℝ) 1 τ x) (h0 : τ x = 0) (h : mfderiv I 𝓘(ℝ) τ x ≠ 0) :
    ∃ z, ∀ᶠ y in 𝓝 x, 0 < τ y → ∃ C ⊆ {y | 0 < τ y}, IsPreconnected C ∧ y ∈ C ∧ z ∈ C := by
  set φ := extChartAt I x
  have hr : range I ∈ 𝓝 (φ x) :=
    mem_interior_iff_mem_nhds.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  have hφ : φ.target ∈ 𝓝 (φ x) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.2 hr] at this
  have h1 : ContDiffAt ℝ 1 (τ ∘ φ.symm) (φ x) := (contMDiffAt_iff.1 hτ).2.contDiffAt hr
  have h2 : fderiv ℝ (τ ∘ φ.symm) (φ x) ≠ 0 := by
    rw [(hτ.mdifferentiableAt one_ne_zero).mfderiv, fderivWithin_of_mem_nhds hr] at h
    exact h
  obtain ⟨z, hz⟩ := exists_isPreconnected_of_hasStrictFDerivAt
    (h1.hasStrictFDerivAt one_ne_zero) (by simp [φ, h0]) h2 hφ
  refine ⟨φ.symm z, ?_⟩
  filter_upwards [(continuousAt_extChartAt (I := I) x).eventually hz,
    extChartAt_source_mem_nhds (I := I) x] with y hy hyφ hy0
  have h4 : φ.symm (φ y) = y := φ.left_inv hyφ
  obtain ⟨C, hC, hC1, hC2, hC3⟩ := hy (by rwa [Function.comp_apply, h4])
  exact ⟨φ.symm '' C, image_subset_iff.2 fun p hp => (hC hp).2, hC1.image _
    ((continuousOn_extChartAt_symm x).mono fun p hp => (hC hp).1), ⟨_, hC2, h4⟩, ⟨_, hC3, rfl⟩⟩

end Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
include h

/-- The exhaustion has no critical points on the closures of the ends. -/
theorem IsEndSystem.mfderiv_ne_zero {k : κ} {x : M} (hx : x ∈ closure (Φ k).map.target) :
    mfderiv I 𝓘(ℝ) τ x ≠ 0 := by
  have h1 (y : M) (hy : y ∈ (Φ k).map.target) : 1 ≤ ∑ i, ‖frameDeriv T.frame i τ y‖ ^ 2 := by
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = y :=
      ⟨_, (Φ k).map.map_target hy, (Φ k).map.right_inv hy⟩
    have h1 : τ ∘ (Φ k).map =ᶠ[𝓝 p] fun q => (Φ k).sign * q.1 := by
      filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq using h.apply_map k q hq
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × (Φ k).Slice =>
        (Φ k).sign * q.1) p :=
      (contMDiffAt_const.mul contMDiffAt_fst).mdifferentiableAt (n := 1) one_ne_zero
    have h3 : frameDeriv T.frame 0 τ ((Φ k).map p) =
        frameDeriv (cylinderFrame (Φ k).frame.frame) 0 (fun q => (Φ k).sign * q.1) p := by
      rw [← (Φ k).isIdentification.frameDeriv_comp hp 0 (h.contMDiff.mdifferentiableAt (by simp)),
        frameDeriv, h1.mfderiv_eq]
      rfl
    refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
      ‖frameDeriv T.frame i τ ((Φ k).map p)‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0))
    rw [h3, frameDeriv_cylinderFrame_zero h2]
    simpa using (Φ k).abs_sign.ge
  have h2 : Continuous fun y => ∑ i, ‖frameDeriv T.frame i τ y‖ ^ 2 := by
    simpa [MetricBundle.deriv_trivial] using
      (MetricBundle.isSmooth_trivial (T := T).2 h.contMDiff).continuous_sum_sq_norm_deriv
  have h3 : 1 ≤ ∑ i, ‖frameDeriv T.frame i τ x‖ ^ 2 :=
    closure_minimal h1 (isClosed_le continuous_const h2) hx
  intro h4
  have h5 (i : Fin (n + 1)) : frameDeriv T.frame i τ x = 0 := by
    rw [frameDeriv, h4]
    rfl
  simp only [h5, norm_zero] at h3
  norm_num at h3

omit [FiniteDimensional ℝ E] in
/-- Only finitely many ends have points. -/
theorem IsEndSystem.finite_nonempty : {k | (Φ k).map.target.Nonempty}.Finite := by
  have h1 : IsCompact {x | τ x = 1} := (h.isCompact_le 1).of_isClosed_subset
    (isClosed_eq h.contMDiff.continuous continuous_const) fun x hx => le_of_eq hx
  obtain ⟨t, ht⟩ := h1.elim_finite_subcover (fun k => (Φ k).map.target)
    (fun k => (Φ k).map.open_target) fun x hx => h.iUnion_target.ge (hx.ge.trans_lt' one_pos)
  refine t.finite_toSet.subset fun k ⟨x, _⟩ => ?_
  have h2 : ((Φ k).sign, ((Φ k).map.symm x).2) ∈ (Φ k).map.source :=
    ((Φ k).mem_source_map _).2 ((Φ k).sign_mul_self.ge.trans_lt' one_pos)
  obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 (ht ((h.apply_map k _ h2).trans (Φ k).sign_mul_self))
  by_contra hk
  exact disjoint_left.1 (h.disjoint fun e : k = l => hk (Finset.mem_coe.2 (e ▸ hl)))
    ((Φ k).map.map_source h2) hl'

variable [BoundarylessManifold I M]

/-- **The ends do not touch.** -/
theorem IsEndSystem.disjoint_closure {k l : κ} (hkl : k ≠ l) :
    Disjoint (closure (Φ k).map.target) (closure (Φ l).map.target) := by
  have hpos (k : κ) : (Φ k).map.target ⊆ {x | 0 < τ x} :=
    h.iUnion_target ▸ subset_iUnion (fun k => (Φ k).map.target) k
  have hsub (k : κ) {C : Set M} (hC : IsPreconnected C) (hC' : C ⊆ {x | 0 < τ x})
      (hk : (C ∩ (Φ k).map.target).Nonempty) : C ⊆ (Φ k).map.target := by
    refine hC.subset_left_of_subset_union (Φ k).map.open_target
      (isOpen_biUnion fun l (_ : l ∈ {l | l ≠ k}) => (Φ l).map.open_target)
      (disjoint_iUnion₂_right.2 fun l hl => h.disjoint (Ne.symm hl)) (fun x hx => ?_) hk
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hC' hx : x ∈ ⋃ k, (Φ k).map.target)
    by_cases hlk : l = k
    · exact .inl (hlk ▸ hl)
    · exact .inr (mem_biUnion (show l ∈ {l | l ≠ k} from hlk) hl)
  refine disjoint_left.2 fun x hk hl => ?_
  rcases lt_or_ge 0 (τ x) with hx | hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hx : x ∈ ⋃ k, (Φ k).map.target)
    have h1 (k : κ) (hk : x ∈ closure (Φ k).map.target) : j = k := by
      obtain ⟨y, hy, hyk⟩ := mem_closure_iff.1 hk _ (Φ j).map.open_target hj
      by_contra hjk
      exact disjoint_left.1 (h.disjoint hjk) hy hyk
    exact hkl ((h1 k hk).symm.trans (h1 l hl))
  · have h0 : τ x = 0 := le_antisymm hx (closure_minimal (fun y hy => (hpos k hy).le)
      (isClosed_le continuous_const h.contMDiff.continuous) hk)
    obtain ⟨z, hz⟩ := exists_isPreconnected_of_mfderiv_ne_zero
      ((h.contMDiff x).of_le (by norm_cast)) h0 (h.mfderiv_ne_zero hk)
    have h1 (k : κ) (hk : x ∈ closure (Φ k).map.target) : z ∈ (Φ k).map.target := by
      obtain ⟨y, hy, hyk⟩ := (mem_closure_iff_frequently.1 hk).and_eventually hz |>.exists
      obtain ⟨C, hC, hC1, hC2, hC3⟩ := hyk (hpos k hy)
      exact hsub k hC1 hC ⟨y, hC2, hy⟩ hC3
    exact disjoint_left.1 (h.disjoint hkl) (h1 k hk) (h1 l hl)

/-- **The time on some of the ends.** -/
theorem IsEndSystem.exists_time [T2Space M] (s : Set κ) :
    ∃ σ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ σ ∧
    (∀ k ∈ s, ∀ p ∈ (Φ k).map.source, σ ((Φ k).map p) = (Φ k).sign * p.1) ∧
    (∀ x, (∀ k ∈ s, x ∉ (Φ k).map.target) → σ x ≤ 0) ∧
    ∀ k ∉ s, ∀ x ∈ (Φ k).map.target, σ x = -1 := by
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | τ x ≤ m}, fun m => h.isCompact_le m,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (τ x))⟩⟩
  have hc (s : Set κ) : IsClosed (⋃ k ∈ s, closure (Φ k).map.target) := by
    have h1 : ⋃ k ∈ s, closure (Φ k).map.target =
        ⋃ k ∈ s ∩ {k | (Φ k).map.target.Nonempty}, closure (Φ k).map.target :=
      Subset.antisymm (iUnion₂_subset fun k hk x hx => mem_biUnion (x := k)
        ⟨hk, closure_nonempty_iff.1 ⟨x, hx⟩⟩ hx) (biUnion_subset_biUnion_left inter_subset_left)
    exact h1 ▸ (h.finite_nonempty.inter_of_right s).isClosed_biUnion fun _ _ => isClosed_closure
  obtain ⟨χ, h0, h1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I (hc s) (hc sᶜ)
    (disjoint_iUnion₂_left.2 fun k hk => disjoint_iUnion₂_right.2 fun l hl =>
      h.disjoint_closure fun e => hl (e ▸ hk))
  replace h0 (k : κ) (hk : k ∈ s) {x : M} (hx : x ∈ (Φ k).map.target) : χ x = 0 :=
    h0 (mem_biUnion hk (subset_closure hx))
  replace h1 (k : κ) (hk : k ∉ s) {x : M} (hx : x ∈ (Φ k).map.target) : χ x = 1 :=
    h1 (mem_biUnion (show k ∈ sᶜ from hk) (subset_closure hx))
  refine ⟨fun x => (1 - χ x) * τ x - χ x,
    ((contMDiff_const.sub χ.contMDiff).mul h.contMDiff).sub χ.contMDiff, fun k hk p hp => ?_,
    fun x hx => ?_, fun k hk x hx => by simp [h1 k hk hx]⟩
  · simp [h0 k hk ((Φ k).map.map_source hp), h.apply_map k p hp]
  · rcases le_or_gt (τ x) 0 with hx0 | hx0
    · have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχ x).2) hx0
      linarith [(hχ x).1]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx0
      have hk : k ∉ s := fun hk => hx k hk ((Φ k).map.map_source hp)
      simp [h1 k hk ((Φ k).map.map_source hp)]

end FurtherProofs.InstantonKnot
