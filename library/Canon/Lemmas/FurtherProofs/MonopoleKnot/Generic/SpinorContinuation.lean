/-
The spinor of a monopole does not vanish on open sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.LocalVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Products
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection

/-!
# Unique continuation for the spinor of a monopole

The spinor of a solution of perturbed Seiberg-Witten equations solves the Dirac equation, with terms
on the necks which are bounded by the spinor, slice by slice.  So on each component it is zero
everywhere, or on no open set outside the necks and on no slab of a neck.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_integral_snd_le`: the bound.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.exists_ne_zero` and
  `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.exists_ne_zero_of_slices`: the
  theorem, outside the necks and on a neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace MonopoleKnot.SpincBundle

open InstantonKnot

variable {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace}

/-- The spinor of the perturbation on the slices of a neck is continuous. -/
private theorem Neck.continuousOn_norm_perturbation (N : S.Neck) (hu : S.pairs.IsSmooth u) :
    ContinuousOn (fun p : ℝ × N.datum.Slice => ‖(N.datum.perturbation (N.slice u p.1)).2 p.2‖)
      N.map.source := by
  rintro ⟨t, y⟩ hp
  rw [N.source_map] at hp
  obtain ⟨c, z, hz, hcz⟩ := exists_path hu (N.isOpen_times.mem_nhds hp.1)
  have h1 := IsSmoothMap.isSmoothFamily (q := N.datum.perturbation) N.datum.isTame.smooth (z := z)
    ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  refine (h1.2.continuous.norm.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_fst.eventually hcz] with p h2
  rw [h2.2]

/-- The bound on the slices, for all times in a compact set. -/
private theorem Neck.exists_integral_slice_le (N : S.Neck) (hu : S.pairs.IsSmooth u) {K : Set ℝ}
    (hK : IsCompact K) (hKN : K ⊆ N.times) : ∃ C, 0 ≤ C ∧ ∀ t ∈ K,
      ∫ y, ‖(N.datum.perturbation (N.slice u t)).2 y‖ ^ 2 ∂frameVolume N.datum.frame ≤
        C * ∫ y, ‖(N.slice u t).2 y‖ ^ 2 ∂frameVolume N.datum.frame := by
  have h0 (t : ℝ) : 0 ≤ ∫ y, ‖(N.slice u t).2 y‖ ^ 2 ∂frameVolume N.datum.frame :=
    integral_nonneg fun y => sq_nonneg _
  refine hK.induction_on ⟨0, le_rfl, by simp⟩ (fun s s' h ⟨C, hC0, hC⟩ =>
    ⟨C, hC0, fun t ht => hC t (h ht)⟩) (fun s s' ⟨C, hC0, hC⟩ ⟨C', hC0', hC'⟩ =>
      ⟨C + C', add_nonneg hC0 hC0', fun t ht => ?_⟩) fun t ht => ?_
  · rw [add_mul]
    exact ht.elim (fun h => (hC t h).trans (le_add_of_nonneg_right (mul_nonneg hC0' (h0 t))))
      fun h => (hC' t h).trans (le_add_of_nonneg_left (mul_nonneg hC0 (h0 t)))
  · obtain ⟨c, z, hz, hcz⟩ := exists_path hu (N.isOpen_times.mem_nhds (hKN ht))
    obtain ⟨C, hC⟩ := exists_integral_spinor_le N.datum.isTame N.datum.field_ne_zero
      (SeibergWitten.contMDiff_direction N.datum.isLocalFrameOn N.datum.field
        N.datum.contMDiff_field N.datum.field_ne_zero)
      (z := z) ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
        (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩ t
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hcz.and hC), max C 0, le_max_right _ _,
      fun s hs => ?_⟩
    rw [← hs.1.2]
    refine hs.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact integral_nonneg fun y => sq_nonneg _

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **The spinor of the perturbation** is bounded by the spinor, slice by slice. -/
theorem NeckTerm.exists_integral_snd_le (N : S.NeckTerm) (hu : S.pairs.IsSmooth u) {K : Set ℝ}
    (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ χ : ℝ → ℝ, Continuous χ → tsupport χ ⊆ K →
      Integrable (fun x => ‖χ (N.map.symm x).1 • (N.term N.weight u x).snd‖ ^ 2) T.volume ∧
        ∫ x, ‖χ (N.map.symm x).1 • (N.term N.weight u x).snd‖ ^ 2 ∂T.volume ≤
          C * ∫ x in N.support, ‖χ (N.map.symm x).1 • (u x).snd‖ ^ 2 ∂T.volume := by
  set K' := K ∩ tsupport N.weight
  have hK' : IsCompact K' := hK.inter_right (isClosed_tsupport _)
  have hKt : K' ⊆ N.times := inter_subset_right.trans N.tsupport_weight_subset
  obtain ⟨C, hC0, hC⟩ := N.toNeck.exists_integral_slice_le hu hK' hKt
  obtain ⟨W, hW⟩ := hK'.exists_bound_of_continuousOn N.contDiff_weight.continuous.continuousOn
  refine ⟨W ^ 2 * C, by positivity, fun χ hχ hχK => ?_⟩
  set A := N.map '' (K' ×ˢ univ)
  have hA1 : K' ×ˢ univ ⊆ N.map.source := N.source_map ▸ prod_mono_left hKt
  have hA : IsCompact A :=
    (hK'.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono hA1)
  have hA2 : A ⊆ N.map.target := (image_mono hA1).trans N.map.image_source_eq_target.subset
  have h0 {t : ℝ} (ht : t ∉ K') : χ t = 0 ∨ N.weight t = 0 := by
    rcases not_and_or.1 ht with h | h
    · exact .inl (image_eq_zero_of_notMem_tsupport fun h' => h (hχK h'))
    · exact .inr (image_eq_zero_of_notMem_tsupport h)
  set f : M → ℝ := fun x => ‖χ (N.map.symm x).1 • (N.term N.weight u x).snd‖ ^ 2
  set g : M → ℝ := fun x => ‖χ (N.map.symm x).1 • (u x).snd‖ ^ 2
  have hf (t : ℝ) (ht : t ∈ N.times) (y : N.datum.Slice) : f (N.map (t, y)) =
      (χ t * N.weight t) ^ 2 * ‖(N.datum.perturbation (N.slice u t)).2 y‖ ^ 2 := by
    have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, mem_univ _⟩
    have h1 : ‖(N.datum.pathEquiv (0, fun t => N.datum.perturbation (N.slice u t)) (t, y)).snd‖ =
        ‖(N.datum.perturbation (N.slice u t)).2 y‖ :=
      norm_toSpinor N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
    simp only [f, Neck.term, if_pos (N.map.map_source hy), N.map.left_inv hy, WithLp.smul_snd,
      norm_smul, h1, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  have hg (t : ℝ) (ht : t ∈ N.times) (y : N.datum.Slice) :
      g (N.map (t, y)) = χ t ^ 2 * ‖(N.slice u t).2 y‖ ^ 2 := by
    have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, mem_univ _⟩
    have h1 : ‖(u (N.map (t, y))).snd‖ = ‖(N.slice u t).2 y‖ :=
      (congrArg (fun p : PairSpace => ‖p.snd‖) (N.toPath_time_slice u (t, y)).symm).trans
        (norm_toSpinor N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero)
    simp only [g, N.map.left_inv hy, norm_smul, h1, mul_pow, Real.norm_eq_abs, sq_abs]
  have hs : ContinuousOn N.map.symm A := N.map.continuousOn_symm.mono hA2
  have hgi : IntegrableOn g A T.volume := by
    refine ContinuousOn.integrableOn_compact hA ?_
    simp only [g, norm_smul]
    exact (((hχ.comp continuous_fst).comp_continuousOn hs).norm.mul
      (MetricBundle.isSmooth_prod.1 hu).2.continuous_norm.continuousOn).pow 2
  have hf0 (x : M) (hx : x ∉ A) : f x = 0 := by
    by_cases h : x ∈ N.map.target
    · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ N.map.source, N.map p = x :=
        ⟨_, N.map.map_target h, N.map.right_inv h⟩
      have h1 := N.source_map ▸ hp
      rw [hf p.1 h1.1 p.2]
      rcases h0 fun h => hx ⟨p, ⟨h, mem_univ _⟩, rfl⟩ with h | h <;> simp [h]
    · simp [f, Neck.term, h]
  have hfi : Integrable f T.volume := by
    have h1 : ContinuousOn f A := by
      refine ((((hχ.mul N.contDiff_weight.continuous).comp continuous_fst).comp_continuousOn
        hs).pow 2).mul (((N.continuousOn_norm_perturbation hu).comp hs
          fun x hx => N.map.map_target (hA2 hx)).pow 2) |>.congr fun x hx => ?_
      have h1 := N.source_map ▸ N.map.map_target (hA2 hx)
      conv_lhs => rw [← N.map.right_inv (hA2 hx)]
      exact hf _ h1.1 _
    refine ((h1.integrableOn_compact hA).integrable_indicator hA.measurableSet).congr
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hf0 x hx]
  have hAs : A ⊆ N.support := image_mono (prod_mono_left inter_subset_right)
  have hgA : ∫ x in N.support, g x ∂T.volume = ∫ x in A, g x ∂T.volume :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero N.isClosed_image.measurableSet hAs <| by
      rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
      have h1 : χ p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx ⟨p, ⟨⟨hχK h, hp.1⟩, mem_univ _⟩, rfl⟩
      rw [hg p.1 (N.tsupport_weight_subset hp.1) p.2, h1, zero_pow two_ne_zero, zero_mul]
  obtain ⟨hf1, hf2⟩ := N.setIntegral_target hfi
  obtain ⟨hg1, hg2⟩ := N.setIntegral_target (hgi.integrable_indicator hA.measurableSet)
  set ν := frameVolume N.datum.frame
  refine ⟨hfi, ?_⟩
  calc ∫ x, f x ∂T.volume = ∫ x in N.map.target, f x ∂T.volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          hf0 x fun h => hx (hA2 h)).symm
    _ = ∫ t in N.times, ∫ y, f (N.map (t, y)) ∂ν := hf2.symm
    _ ≤ ∫ t in N.times, W ^ 2 * C * ∫ y, A.indicator g (N.map (t, y)) ∂ν := by
        refine setIntegral_mono_on hf1 (hg1.const_mul _) N.isOpen_times.measurableSet fun t ht => ?_
        simp only [hf t ht, integral_const_mul]
        by_cases htK : t ∈ K'
        · have h1 (y : N.datum.Slice) : N.map (t, y) ∈ A := ⟨_, ⟨htK, mem_univ _⟩, rfl⟩
          simp only [indicator_of_mem (h1 _), hg t ht, integral_const_mul]
          have h2 : (χ t * N.weight t) ^ 2 ≤ χ t ^ 2 * W ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (sq_le_sq.2 ((hW t htK).trans (le_abs_self W)))
              (sq_nonneg _)
          refine (mul_le_mul h2 (hC t htK) (integral_nonneg fun y => sq_nonneg _)
            (by positivity)).trans_eq (by ring)
        · have h1 : χ t * N.weight t = 0 := mul_eq_zero.2 (h0 htK)
          rw [h1, zero_pow two_ne_zero, zero_mul]
          exact mul_nonneg (by positivity) (integral_nonneg fun y =>
            indicator_nonneg (fun x _ => sq_nonneg _) _)
    _ = W ^ 2 * C * ∫ x in N.support, g x ∂T.volume := by
        rw [integral_const_mul, hg2, setIntegral_indicator hA.measurableSet,
          inter_eq_right.2 hA2, hgA]

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {κ : Type*} {P : S.Family Λ} {l : Λ}
  {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M} {J : κ → Set ℝ}

/-- The bound for one of the perturbations of a family on a product. -/
private theorem Family.IsNeckSystem.exists_integral_term_le (hN : P.IsNeckSystem l Ω t N J)
    (hu : S.pairs.IsSmooth u) (k : κ) {K : Set ℝ} (hK : IsCompact K) (m : P.Index) :
    ∃ C, ∀ χ : ℝ → ℝ, Continuous χ → tsupport χ ⊆ K →
      IntegrableOn (fun x => ‖χ (t k x) • (u x).snd‖ ^ 2) (N k) T.volume →
      let q := fun x => ‖χ (t k x) •
        (P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight u x).snd‖ ^ 2
      IntegrableOn q (N k) T.volume ∧
        ∫ x in N k, q x ∂T.volume ≤ C * ∫ x in N k, ‖χ (t k x) • (u x).snd‖ ^ 2 ∂T.volume := by
  have hNm : MeasurableSet (N k) := (hN.isProductSystem.isProduct k).isOpen.measurableSet
  by_cases h : ∀ x ∈ N k, P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight u x = 0
  · refine ⟨0, fun χ _ _ _ => ?_⟩
    have h1 : EqOn (fun x => ‖χ (t k x) • (P.coefficient m l •
        (P.neckTerm m).term (P.neckTerm m).weight u x).snd‖ ^ 2) 0 (N k) := fun x hx => by
      simp [h x hx]
    refine ⟨(integrableOn_congr_fun h1 hNm).2 integrableOn_zero, ?_⟩
    rw [setIntegral_congr_fun hNm h1]
    simp
  · push Not at h
    obtain ⟨x, hx, h0⟩ := h
    obtain h1 | ⟨-, k', h1, -, h2⟩ := hN.coefficient_eq_zero_or m
    · rw [h1, zero_smul] at h0
      exact absurd rfl h0
    obtain rfl : k = k' := hN.isProductSystem.eq_of_mem k k' x hx (h1 (by
      by_contra h
      rw [(P.neckTerm m).term_eq_zero u h, smul_zero] at h0
      exact h0 rfl))
    obtain ⟨C, hC0, hC⟩ := (P.neckTerm m).exists_integral_snd_le hu hK
    refine ⟨P.coefficient m l ^ 2 * C, fun χ hχ hχK hχi => ?_⟩
    obtain ⟨h3, h4⟩ := hC χ hχ hχK
    have h5 : EqOn (fun x => P.coefficient m l ^ 2 * ‖χ ((P.neckTerm m).map.symm x).1 •
        ((P.neckTerm m).term (P.neckTerm m).weight u x).snd‖ ^ 2) (fun x => ‖χ (t k x) •
          (P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight u x).snd‖ ^ 2) (N k) :=
      fun x hx => by
        simp only [h2 x hx, WithLp.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
    refine ⟨(h3.const_mul _).integrableOn.congr_fun h5 hNm, ?_⟩
    rw [← setIntegral_congr_fun hNm h5, integral_const_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((setIntegral_le_integral h3 (ae_of_all _ fun x =>
      sq_nonneg _)).trans (h4.trans (mul_le_mul_of_nonneg_left ?_ hC0))) (sq_nonneg _)
    exact (setIntegral_congr_fun (P.neckTerm m).isClosed_image.measurableSet fun x hx =>
      congrArg (fun s => ‖χ s • (u x).snd‖ ^ 2) (h2 x (h1 hx))).trans_le (setIntegral_mono_set hχi
        (ae_of_all _ fun x => sq_nonneg _) h1.eventuallyLE)

omit [T2Space M] in
/-- Smooth sections which vanish almost everywhere on an open set vanish there. -/
private theorem eq_zero_of_ae {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T V} {φ : M → V} (hφ : F.IsSmooth φ) {C : Set M} (hC : IsOpen C)
    (h : ∀ᵐ x ∂T.volume, x ∈ C → φ x = 0) {x : M} (hx : x ∈ C) : φ x = 0 :=
  norm_eq_zero.1 (Measure.eqOn_open_of_ae_eq (μ := T.volume) (f := fun x => ‖φ x‖)
    (g := fun _ => 0) ((ae_restrict_iff' hC.measurableSet).2 (h.mono fun _ h hx =>
      (congrArg norm (h hx)).trans norm_zero)) hC hφ.continuous_norm.continuousOn
      continuousOn_const hx)

variable {Φ : Type*} {c : Λ → (M → PairSpace) → Φ}

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] in
/-- The Dirac equation of a solution. -/
private theorem dirac_add_term (h0 : (P.problem c).equation (l, u) = 0) (x : M) :
    ∑ i, cliffordSymbol i ((S.stretch (P.metric l)).plus.gradient (fun x => (u x).snd) x i) +
      clifford ((P.metric l).components (fun y => (u y).fst) x) (phase Complex.I (u x).snd) +
        ∑ m, (P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight u x).snd = 0 := by
  have h1 : (P.term l u x).snd = ∑ m, (P.coefficient m l •
      (P.neckTerm m).term (P.neckTerm m).weight u x).snd := by
    refine (congrArg (· + _) (P.isForm l x).2).trans ((zero_add _).trans ?_)
    exact map_sum (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) _ _
  have h2 : (S.stretch (P.metric l)).dirac ((P.metric l).components fun y => (u y).fst)
      (fun x => (u x).snd) x + (P.term l u x).snd = 0 := congrArg WithLp.snd (congrFun h0 x)
  rw [← h1, ← h2, clifford_eq_sum, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← map_smul, ← map_add]
  rfl

variable [SigmaCompactSpace M] (hN : P.IsNeckSystem l Ω t N J) (hu : S.pairs.IsSmooth u)
  (h0 : (P.problem c).equation (l, u) = 0)
include hN hu h0

/-- On a neck the principal part of the Dirac equation is bounded by the spinor, slice by slice. -/
private theorem Family.IsNeckSystem.exists_integral_gradient_le (k : κ) {K : Set ℝ} (hKJ : K ⊆ J k)
    (hK : IsCompact K) : ∃ C : ℝ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      ∫ x in N k, ‖χ (t k x) • ∑ i, cliffordSymbol i ((S.stretch (P.metric l)).plus.gradient
        (fun x => (u x).snd) x i)‖ ^ 2 ∂(T.stretch (P.metric l)).volume ≤
          C * ∫ x in N k, ‖χ (t k x) • (u x).snd‖ ^ 2 ∂(T.stretch (P.metric l)).volume := by
  set G := P.metric l
  set φ : M → ℍ[ℝ] := fun x => (u x).snd
  set a := G.components fun y => (u y).fst
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hu
  have ha' : (MetricBundle.trivial (T.stretch G) ℝ).forms.IsSmooth a :=
    ((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha
  have hP := hN.isProductSystem.isProduct k
  have hNm : MeasurableSet (N k) := hP.isOpen.measurableSet
  rw [G.restrict_volume hNm fun x hx => hN.metric_eq_one k hx]
  have hA := hP.isCompact_inter K hK hKJ
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn ha'.continuous_norm.continuousOn
  choose C hC using hN.exists_integral_term_le hu k hK
  refine ⟨2 * (B ^ 2 + Fintype.card P.Index * ∑ m, C m), fun χ hχ hχK => ?_⟩
  have hχ0 {x : M} (hx : x ∈ N k) (hxA : x ∉ N k ∩ t k ⁻¹' K) : χ (t k x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hxA ⟨hx, hχK h⟩
  have hi : IntegrableOn (fun x => ‖χ (t k x) • φ x‖ ^ 2) (N k) T.volume := by
    have h3 : ContinuousOn (fun x => ‖χ (t k x) • φ x‖ ^ 2) (N k ∩ t k ⁻¹' K) := by
      simp only [norm_smul]
      exact ((hχ.continuous.norm.comp_continuousOn (hP.contMDiffOn.continuousOn.mono
        inter_subset_left)).mul hφ.continuous_norm.continuousOn).pow 2
    refine (h3.integrableOn_compact hA).of_forall_sdiff_eq_zero hNm fun x hx => ?_
    simp [hχ0 hx.1 hx.2]
  have h3 := fun m => hC m χ hχ.continuous hχK hi
  have h4 := integrable_finsetSum Finset.univ fun m (_ : m ∈ Finset.univ) => (h3 m).1
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (((hi.const_mul (B ^ 2)).add (h4.const_mul (Fintype.card P.Index : ℝ))).const_mul 2)
    ((ae_restrict_mem hNm).mono fun x hx => ?_)).trans ?_
  · by_cases hxK : x ∈ N k ∩ t k ⁻¹' K
    · have h5 : ∑ i, cliffordSymbol i ((S.stretch G).plus.gradient φ x i) =
          -(clifford (a x) (phase Complex.I (φ x)) + ∑ m, (P.coefficient m l •
            (P.neckTerm m).term (P.neckTerm m).weight u x).snd) :=
        eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans (dirac_add_term h0 x))
      have h6 : ‖clifford (a x) (phase Complex.I (φ x))‖ = ‖a x‖ * ‖φ x‖ := by
        rw [clifford_apply, norm_mul, norm_star, norm_phase, Complex.norm_I, mul_one]
        exact congrArg (· * _) (LinearIsometryEquiv.norm_map _ _)
      have h7 := norm_add_le (χ (t k x) • clifford (a x) (phase Complex.I (φ x)))
        (χ (t k x) • ∑ m, (P.coefficient m l •
          (P.neckTerm m).term (P.neckTerm m).weight u x).snd)
      rw [← smul_add, ← norm_neg, ← smul_neg, ← h5, norm_smul (χ _) (clifford _ _), h6,
        mul_left_comm, ← norm_smul] at h7
      have h8 := h7.trans (add_le_add (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (hB x hxK)) (norm_nonneg _)) ((congrArg norm Finset.smul_sum).trans_le (norm_sum_le _ _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) h8 2).trans (add_sq_le.trans ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl sq_sum_le_card_mul_sum_sq) zero_le_two
    · simp [hχ0 hx hxK]
  · rw [integral_const_mul, mul_assoc, add_mul, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((integral_add (hi.const_mul _) (h4.const_mul _)).trans_le
      ?_) zero_le_two
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun m _ => (h3 m).1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => (h3 m).2)
      (Nat.cast_nonneg _))

variable {C : Set M} (hC : IsOpen C) (hCc : IsPreconnected C) {x : M} (hxC : x ∈ C)
  (hx : (u x).snd ≠ 0)
include hC hCc hxC hx

/-- **The spinor of a solution** is zero on a connected open set or on no open part of it. -/
theorem Family.IsNeckSystem.exists_ne_zero {O : Set M} (hO : IsOpen O)
    (hne : (C ∩ (Ω ∩ O)).Nonempty) : ∃ y ∈ C ∩ O, (u y).snd ≠ 0 := by
  by_contra! h
  set G := P.metric l
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hu
  have hφ' : (S.stretch G).plus.IsSmooth fun x => (u x).snd := hφ
  have ha' : (MetricBundle.trivial (T.stretch G) ℝ).forms.IsSmooth
      (G.components fun y => (u y).fst) := ((MetricBundle.trivial T ℝ).isSmooth_components G).2 ha
  refine hx (eq_zero_of_ae hφ' hC (hφ'.isLocalJet.ae_eq_zero_of_isPreconnected
    ((MetricFrame.isProductSystem_stretch G).2 hN.isProductSystem)
    (S.stretch G).isParallelSymbol_cliffordSymbol isDiracSymbol_cliffordSymbol
    (Y := fun x => (clifford (G.components (fun y => (u y).fst) x) ∘ₗ
      phase Complex.I).toContinuousLinearMap) (fun k p => ?_)
    (ae_of_all _ fun x hx => ?_) (fun k K hKJ hK => hN.exists_integral_gradient_le hu h0 k hKJ hK)
    (hC.inter hO) (ae_of_all _ h) hCc
    (hne.mono fun y hy => ⟨hy.1, hy.2.1, hy.1, hy.2.2⟩)) hxC)
  · refine ((clifford.flip (phase Complex.I p)).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      ((ha' k).mono inter_subset_left)).congr fun x hx => ?_
    have h3 := (S.stretch G).isParallelPairing_clifford.turn hx.1
      (G.components (fun y => (u y).fst) x)
      (phase Complex.I (((S.stretch G).plus.turn k x).symm p))
    rw [(S.stretch G).isParallel_plus.turn hx.1, LinearIsometryEquiv.apply_symm_apply] at h3
    exact h3
  · have h3 : ∑ m, (P.coefficient m l •
        (P.neckTerm m).term (P.neckTerm m).weight u x).snd = 0 := Finset.sum_eq_zero fun m _ => by
      obtain h4 | ⟨h4, -⟩ := hN.coefficient_eq_zero_or m
      · rw [h4, zero_smul, WithLp.zero_snd]
      · rw [(P.neckTerm m).term_eq_zero u (disjoint_left.1 h4 hx), smul_zero, WithLp.zero_snd]
    have h4 := dirac_add_term h0 x
    rwa [h3, add_zero] at h4

/-- **The spinor of a solution** is zero on a connected open set which meets a neck, or on no slices
of this neck. -/
theorem Family.IsNeckSystem.exists_ne_zero_of_slices {k : κ} (hk : (C ∩ N k).Nonempty) {O : Set ℝ}
    (hO : IsOpen O) (hne : (J k ∩ O).Nonempty) : ∃ y ∈ N k, t k y ∈ O ∧ (u y).snd ≠ 0 := by
  by_contra! h
  have hP := hN.isProductSystem
  have hφ : (S.stretch (P.metric l)).plus.IsSmooth fun x => (u x).snd :=
    (MetricBundle.isSmooth_prod.1 hu).2
  have h1 (y : M) (hy : y ∈ N k) : (u y).snd = 0 := eq_zero_of_ae hφ (hP.isProduct k).isOpen
    (hφ.isLocalJet.ae_eq_zero_of_isProduct ((MetricFrame.isProduct_stretch _).2 (hP.isProduct k))
      (S.stretch (P.metric l)).isParallelSymbol_cliffordSymbol isDiracSymbol_cliffordSymbol
        (fun K hKJ hK => hN.exists_integral_gradient_le hu h0 k hKJ hK) hO hne (ae_of_all _ h)) hy
  by_cases h2 : (C ∩ (Ω ∩ N k)).Nonempty
  · obtain ⟨y, hy, hy0⟩ := hN.exists_ne_zero hu h0 hC hCc hxC hx (hP.isProduct k).isOpen h2
    exact hy0 (h1 y hy.2)
  · have h3 (y : M) (hy : y ∉ N k) : y ∈ Ω ∪ ⋃ m : {m // m ≠ k}, N m :=
      (hP.mem_or_exists_mem y).imp_right fun ⟨m, hm⟩ =>
        mem_iUnion.2 ⟨⟨m, fun h => hy (h ▸ hm)⟩, hm⟩
    obtain ⟨y, hyC, hyk, hy | hy⟩ := hCc (N k) (Ω ∪ ⋃ m : {m // m ≠ k}, N m)
      (hP.isProduct k).isOpen (hP.isOpen.union (isOpen_iUnion fun m => (hP.isProduct m).isOpen))
        (fun y _ => or_iff_not_imp_left.2 (h3 y)) hk ⟨x, hxC, h3 x fun h => hx (h1 x h)⟩
    · exact h2 ⟨y, hyC, hy, hyk⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      exact m.2 (hP.eq_of_mem _ _ y hm hyk)

end MonopoleKnot.SpincBundle

end FurtherProofs
