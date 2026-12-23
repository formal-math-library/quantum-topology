/-
The size of the terms of the equation in a family of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Term

/-!
# The terms of a family

The equation of a family of metrics and perturbations has terms on finitely many necks, whose
coefficients depend on the parameter, and the terms of the ends.  Integrated against a function of
the time they are bounded by the volume and the size of the spinor, uniformly over compact sets of
parameters.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.integrable_mul_term_sq`: the term of a neck is
  square integrable over compact parts.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_integral_mul_term_sq_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

namespace SpincBundle.Neck

variable {N : S.Neck} {v : M → PairSpace}

/-- The length of the term along the neck is continuous. -/
private theorem continuousOn_norm_term (hv : S.pairs.IsSmooth v) :
    ContinuousOn (fun x => ‖N.term 1 v x‖) N.map.target := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ N.map.source, N.map p = x :=
    ⟨_, N.map.map_target hx, N.map.right_inv hx⟩
  have : Nonempty N.datum.Slice := ⟨p.2⟩
  have hpt : p.1 ∈ N.times := by
    rw [N.source_map] at hp
    exact hp.1
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds hpt)
  have hw := IsSmoothMap.isSmoothFamily (q := N.datum.perturbation) N.datum.isTame.smooth (z := z)
    ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have h1 := (isSmooth_toPath N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
    (c := 0) (z := fun t => N.datum.perturbation (z t))).2
      (contMDiff_const.prodMk_space (hw.1.prodMk_space hw.2))
  have h2 := (h1.isSmoothAt p).continuousAt_norm
  have h3 : ContinuousAt N.map.symm (N.map p) := N.map.continuousAt_symm hx
  rw [← N.map.left_inv hp] at h2
  refine (h2.comp h3).congr ?_
  have h4 := h3.eventually (N.map.left_inv hp ▸ (continuousAt_fst.eventually hcz))
  filter_upwards [N.map.open_target.mem_nhds hx, h4] with x hx h5
  have h6 : N.term 1 v x = toPath N.datum.isLocalFrameOn N.datum.contMDiff_field
      N.datum.field_ne_zero 0 (fun t => N.datum.perturbation (N.slice v t)) (N.map.symm x) := by
    rw [term, if_pos hx, Pi.one_apply, one_smul]
    rfl
  simp only [h6, Function.comp_apply, toPath, h5.2]

/-- The terms for two weights. -/
theorem term_eq_smul (β : ℝ → ℝ) (v : M → PairSpace) (x : M) :
    N.term β v x = β (N.map.symm x).1 • N.term 1 v x := by
  by_cases hx : x ∈ N.map.target <;> simp [term, hx]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- The term on a compact part of the neck is square integrable. -/
theorem integrable_mul_term_sq (hv : S.pairs.IsSmooth v) {J : Set ℝ} (hJ : IsCompact J)
    (hJt : J ⊆ N.times) {β : ℝ → ℝ} (hβ : ContinuousOn β J) {χ : M → ℝ} (hχ : Continuous χ) :
    Integrable (fun x => χ x ^ 4 * ‖N.term (J.indicator β) v x‖ ^ 2) T.volume := by
  set C := N.map '' (J ×ˢ univ)
  have h1 : J ×ˢ univ ⊆ N.map.source := N.source_map ▸ prod_mono_left hJt
  have hC : IsCompact C :=
    (hJ.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono h1)
  have h2 : C ⊆ N.map.target := (image_mono h1).trans N.map.image_source_eq_target.subset
  have h3 : ContinuousOn (fun x => χ x ^ 4 * (β (N.map.symm x).1 ^ 2 * ‖N.term 1 v x‖ ^ 2)) C := by
    refine (hχ.pow 4).continuousOn.mul (ContinuousOn.mul (ContinuousOn.pow (hβ.comp
      (continuous_fst.comp_continuousOn (N.map.continuousOn_symm.mono h2)) fun x hx => ?_) 2)
        (((continuousOn_norm_term hv).mono h2).pow 2))
    obtain ⟨p, hp, rfl⟩ := hx
    rw [Function.comp_apply, N.map.left_inv (h1 hp)]
    exact hp.1
  refine ((h3.integrableOn_compact hC).integrable_indicator hC.measurableSet).congr
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ C
  · have h4 : (N.map.symm x).1 ∈ J := by
      obtain ⟨p, hp, rfl⟩ := hx
      exact (N.map.left_inv (h1 hp)).symm ▸ hp.1
    simp only [indicator_of_mem hx, term_eq_smul (J.indicator β), indicator_of_mem h4, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
  · have h4 : N.term (J.indicator β) v x = 0 := by
      rw [term_eq_smul]
      by_cases hx' : x ∈ N.map.target
      · rw [indicator_of_notMem fun h => hx ⟨_, ⟨h, mem_univ _⟩, N.map.right_inv hx'⟩, zero_smul]
      · rw [show N.term 1 v x = 0 from if_neg hx', smul_zero]
    simp [indicator_of_notMem hx, h4]

end SpincBundle.Neck

/-- The times of a neck at which the perturbation acts on a compact set. -/
theorem SpincBundle.NeckTerm.exists_isCompact_times (N : S.NeckTerm) {L : Set M}
    (hL : IsCompact L) :
    ∃ J, IsCompact J ∧ J ⊆ N.times ∧
      ∀ x ∈ L ∩ N.map.target, N.weight (N.map.symm x).1 ≠ 0 → (N.map.symm x).1 ∈ J := by
  have h1 : N.map '' (tsupport N.weight ×ˢ univ) ⊆ N.map.target :=
    (image_mono (N.source_map ▸ prod_mono_left N.tsupport_weight_subset)).trans
      N.map.image_source_eq_target.subset
  refine ⟨(fun x => (N.map.symm x).1) '' (L ∩ N.map '' (tsupport N.weight ×ˢ univ)),
    (hL.inter_right N.isClosed_image).image_of_continuousOn (continuous_fst.comp_continuousOn
      (N.map.continuousOn_symm.mono (inter_subset_right.trans h1))), ?_, fun x hx h2 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h2 := N.map.map_target (h1 hx.2)
    rw [N.source_map] at h2
    exact h2.1
  · exact ⟨x, ⟨hx.1, _, ⟨subset_tsupport _ h2, mem_univ _⟩, N.map.right_inv hx.2⟩, rfl⟩

namespace SpincBundle.Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)

/-- The forms of a family are bounded. -/
theorem exists_norm_form_le {K : Set Λ} (hK : IsCompact K) :
    ∃ F, ∀ l ∈ K, ∀ x, ‖P.form l x‖ ≤ F := by
  have h1 : Continuous fun z : Λ × M => ‖P.form z.1 z.2‖ := by
    refine continuous_iff_continuousAt.2 fun z => (((P.contMDiffOn_form (T.index z.2)).contMDiffAt
      (prod_mem_nhds univ_mem ((T.isOpen_source _).mem_nhds
        (T.mem_source_index _)))).continuousAt.norm).congr (.of_forall fun w => ?_)
    exact LinearIsometryEquiv.norm_map _ _
  obtain ⟨F, hF⟩ := (hK.prod P.isCompact_core).bddAbove_image h1.continuousOn
  refine ⟨max F 0, fun l hl x => ?_⟩
  by_cases hx : x ∈ P.core
  · exact (hF (mem_image_of_mem _ (show (l, x) ∈ K ×ˢ P.core from ⟨hl, hx⟩))).trans
      (le_max_left _ _)
  · rw [P.form_eq_zero l hx, norm_zero]
    exact le_max_right _ _

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **The size of the terms of a family.** -/
theorem exists_integral_mul_term_sq_le {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hP : P.IsAdapted Φ) {K : Set Λ}
    (hK : IsCompact K) : ∃ R₁ C, ∀ {η : ℝ → ℝ} {R : ℝ}, Continuous η → (∀ s ≤ R₁, η s = 1) →
      (∀ s, R ≤ s → η s = 0) → ∀ l ∈ K, ∀ v, S.pairs.IsSmooth v →
        ∫ x, η (τ x) ^ 4 * ‖P.term l v x‖ ^ 2 ∂T.volume ≤
          C * ∫ x, η (τ x) ^ 4 * (1 + ‖(v x).snd‖ ^ 2) ∂T.volume := by
  have hτ := h.contMDiff.continuous
  obtain ⟨r, hr⟩ := hP
  obtain ⟨r', hr'⟩ := P.isCompact_core.bddAbove_image hτ.continuousOn
  set R₀ := max (max r r') 1
  have hR₀ : 0 < R₀ := by positivity
  choose J hJ hJt hJw using fun m => (P.neckTerm m).exists_isCompact_times (h.isCompact_le R₀)
  have h1 (m : P.Index) : ∃ r, ∀ t ∈ J m, ∀ y, τ ((P.neckTerm m).map (t, y)) ≤ r := by
    obtain ⟨r, hr⟩ := (((hJ m).prod isCompact_univ).image_of_continuousOn
      ((P.neckTerm m).map.continuousOn.mono ((P.neckTerm m).source_map ▸
        prod_mono_left (hJt m)))).bddAbove_image hτ.continuousOn
    exact ⟨r, fun t ht y => hr (mem_image_of_mem _ ⟨(t, y), ⟨ht, mem_univ _⟩, rfl⟩)⟩
  have h2 (m : P.Index) : ∃ W > 0, ∀ t ∈ J m, |(P.neckTerm m).weight t| ≤ W := by
    obtain ⟨W, hW⟩ := (hJ m).exists_bound_of_continuousOn
      (P.neckTerm m).contDiff_weight.continuous.continuousOn
    exact ⟨max W 1, by positivity, fun t ht => (hW t ht).trans (le_max_left _ _)⟩
  choose ρ hρ using h1
  choose W hW0 hW using h2
  choose c hc using fun m => hK.exists_bound_of_continuousOn
    (P.contDiff_coefficient m).continuous.continuousOn
  obtain ⟨F, hF⟩ := P.exists_norm_form_le hK
  choose C hC using fun m => (P.neckTerm m).toNeck.exists_integral_mul_term_sq_le
  choose D hD using fun k => (Φ k).toNeck.exists_integral_mul_term_sq_le
  set A : ℝ := 2 * Fintype.card P.Index
  refine ⟨R₀ + ∑ m, |ρ m|, 2 * F ^ 2 + ∑ m, A * (c m * W m) ^ 2 * C m + ∑ k, D k,
    fun {η R} hη h1 h0 l hl v hv => ?_⟩
  set χ : M → ℝ := fun x => η (τ x)
  have hχ : Continuous χ := hη.comp hτ
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro (h.isCompact_le R) fun x hx => h0 _ (not_le.1 hx).le
  set f₀ : M → ℝ := fun x => χ x ^ 4 * (1 + ‖(v x).snd‖ ^ 2)
  set f₁ : P.Index → M → ℝ := fun m x => χ x ^ 4 *
    ‖(P.neckTerm m).term ((J m).indicator fun t => (P.neckTerm m).weight t / W m) v x‖ ^ 2
  set f₂ : κ → M → ℝ := fun k x => χ x ^ 4 *
    ‖(Φ k).term (((fun s => (Φ k).sign * s) '' Icc R₀ R).indicator 1) v x‖ ^ 2
  have hf₀ : Integrable f₀ T.volume := by
    have h3 : Continuous fun x => ‖(v x).snd‖ := continuous_iff_continuousAt.2 fun x =>
      ((MetricBundle.isSmooth_prod.1 hv).2.isSmoothAt x).continuousAt_norm
    refine ((hχ.pow 4).mul (continuous_const.add (h3.pow 2))).integrable_of_hasCompactSupport
      (hχc.mono fun x hx h4 => hx ?_)
    simp [h4]
  have hf₁ (m : P.Index) : Integrable (f₁ m) T.volume ∧ ∫ x, f₁ m x ∂T.volume ≤
      C m * ∫ x, f₀ x ∂T.volume := by
    refine ⟨Neck.integrable_mul_term_sq hv (hJ m) (hJt m)
      ((P.neckTerm m).contDiff_weight.continuous.div_const _).continuousOn hχ,
        hC m χ _ v hχ hχc hv (fun t => ?_) fun t _ ht y y' => ?_⟩
    · by_cases ht : t ∈ J m
      · rw [indicator_of_mem ht, abs_div, abs_of_pos (hW0 m)]
        exact (div_le_one (hW0 m)).2 (hW m t ht)
      · simp [indicator_of_notMem ht]
    · have h3 (y) : χ ((P.neckTerm m).map (t, y)) = 1 := by
        refine h1 _ ((hρ m t (mem_of_indicator_ne_zero ht) y).trans ((le_abs_self _).trans ?_))
        exact (Finset.single_le_sum (f := fun m => |ρ m|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ m)).trans (le_add_of_nonneg_left hR₀.le)
      exact (h3 y).trans (h3 y').symm
  have hf₂ (k : κ) : Integrable (f₂ k) T.volume ∧ ∫ x, f₂ k x ∂T.volume ≤
      D k * ∫ x, f₀ x ∂T.volume := by
    refine ⟨Neck.integrable_mul_term_sq hv (isCompact_Icc.image (by fun_prop)) ?_
      continuousOn_const hχ, hD k χ _ v hχ hχc hv (fun t => ?_) fun t ht _ y y' => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [(Φ k).mem_times, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
      exact hR₀.trans_le hs.1
    · by_cases ht : t ∈ (fun s => (Φ k).sign * s) '' Icc R₀ R
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    · have h3 (y) : χ ((Φ k).map (t, y)) = η ((Φ k).sign * t) :=
        congrArg η (h.apply_map k (t, y) ((Φ k).source_map ▸ ⟨ht, mem_univ _⟩))
      exact (h3 y).trans (h3 y').symm
  have h3 (x : M) : χ x ^ 4 * ‖P.term l v x‖ ^ 2 ≤
      2 * F ^ 2 * f₀ x + ∑ m, A * (c m * W m) ^ 2 * f₁ m x + ∑ k, f₂ k x := by
    have h4 : 0 ≤ ∑ m, A * (c m * W m) ^ 2 * f₁ m x := Finset.sum_nonneg fun m _ => by positivity
    have h5 : 0 ≤ 2 * F ^ 2 * f₀ x := by positivity
    rcases le_or_gt (τ x) R₀ with hx | hx
    · set b : P.Index → ℝ := fun m => c m * (W m *
        ‖(P.neckTerm m).term ((J m).indicator fun t => (P.neckTerm m).weight t / W m) v x‖)
      have h6 (m : P.Index) :
          ‖P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight v x‖ ≤ b m := by
        rw [norm_smul]
        refine mul_le_mul (hc m l hl) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hc m l hl))
        rw [Neck.term_eq_smul, Neck.term_eq_smul ((J m).indicator _), norm_smul, norm_smul]
        by_cases h7 : x ∈ (P.neckTerm m).map.target
        · by_cases h8 : (P.neckTerm m).weight ((P.neckTerm m).map.symm x).1 = 0
          · rw [h8, norm_zero, zero_mul]
            have := hW0 m
            positivity
          · rw [indicator_of_mem (hJw m x ⟨hx, h7⟩ h8), norm_div, Real.norm_of_nonneg (hW0 m).le,
              ← mul_assoc, mul_div_cancel₀ _ (hW0 m).ne']
        · rw [show (P.neckTerm m).term 1 v x = 0 from if_neg h7]
          simp
      have h7 : ‖P.term l v x‖ ≤ F + ∑ m, b m := (norm_add_le _ _).trans (add_le_add (hF l hl x)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => h6 m)))
      have h8 : (∑ m, b m) ^ 2 ≤ Fintype.card P.Index * ∑ m, b m ^ 2 := sq_sum_le_card_mul_sum_sq
      have h9 : ‖P.term l v x‖ ^ 2 ≤ 2 * F ^ 2 + A * ∑ m, b m ^ 2 := by
        have h10 := pow_le_pow_left₀ (norm_nonneg _) h7 2
        nlinarith [sq_nonneg (F - ∑ m, b m)]
      have h10 : ∑ m, A * (c m * W m) ^ 2 * f₁ m x = χ x ^ 4 * (A * ∑ m, b m ^ 2) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      have h11 : 0 ≤ 2 * F ^ 2 * (χ x ^ 4 * ‖(v x).snd‖ ^ 2) := by positivity
      have h12 : 0 ≤ ∑ k, f₂ k x := Finset.sum_nonneg fun k _ => by positivity
      have h13 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ χ x ^ 4 by positivity)
      rw [h10]
      simp only [f₀]
      linarith
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (hR₀.trans hx)
      have h6 : τ ((Φ k).map p) = (Φ k).sign * p.1 := h.apply_map k p hp
      have h7 : χ ((Φ k).map p) ^ 4 * ‖P.term l v ((Φ k).map p)‖ ^ 2 ≤ f₂ k ((Φ k).map p) := by
        rcases le_or_gt R (τ ((Φ k).map p)) with h8 | h8
        · simp [f₂, χ, h0 _ h8]
        have h9 : p.1 ∈ (fun s => (Φ k).sign * s) '' Icc R₀ R :=
          ⟨(Φ k).sign * p.1, h6 ▸ ⟨hx.le, h8.le⟩, by
            simp only [← mul_assoc, (Φ k).sign_mul_self, one_mul]⟩
        have h10 : (Φ k).map.symm ((Φ k).map p) = p := (Φ k).map.left_inv hp
        have h11 : P.term l v ((Φ k).map p) = (Φ k).term 1 v ((Φ k).map p) :=
          hr k l v p.1 p.2 (h6 ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)
        simp only [f₂]
        rw [Neck.term_eq_smul (_ : ℝ → ℝ), h10, indicator_of_mem h9, Pi.one_apply, one_smul, h11]
      refine h7.trans ((Finset.single_le_sum (f := fun k' => f₂ k' ((Φ k).map p))
        (fun _ _ => by positivity) (Finset.mem_univ k)).trans ?_)
      exact le_add_of_nonneg_left (add_nonneg h5 h4)
  have hg₁ := integrable_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) =>
    (hf₁ m).1.const_mul (A * (c m * W m) ^ 2)
  have hg₂ := integrable_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => (hf₂ k).1
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
    (((hf₀.const_mul _).add hg₁).add hg₂) (ae_of_all _ h3)).trans ?_
  refine ((integral_add ((hf₀.const_mul _).add hg₁) hg₂).trans
    (congrArg (· + _) (integral_add (hf₀.const_mul _) hg₁))).trans_le ?_
  rw [integral_const_mul, integral_finsetSum _ fun m _ => (hf₁ m).1.const_mul _,
    integral_finsetSum _ fun k _ => (hf₂ k).1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_))
    (Finset.sum_le_sum fun k _ => (hf₂ k).2)
  rw [integral_const_mul, mul_assoc _ (C m)]
  exact mul_le_mul_of_nonneg_left (hf₁ m).2 (by positivity)

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
