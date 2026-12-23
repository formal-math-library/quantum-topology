/-
Images of codimension two are thin.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Cover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Union

/-!
# Images of codimension two

A closed subset of a manifold is thin if near each of its points it lies in the image, under a
continuously differentiable map, of an open part of a vector space whose dimension is less by two at
least.  Surfaces in a manifold of dimension four are an example.

## Main result

* `FurtherProofs.InstantonKnot.isThin_of_image`.
-/

open Set Module MeasureTheory Manifold Filter Topology Metric
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Balls in a space of dimension `d` are covered by about `r ^ (-d)` balls of radius `r`. -/
private theorem exists_cover_closedBall (v : F) (ρ : ℝ) : ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
    ∃ t : Finset F, t.card * r ^ finrank ℝ F ≤ C ∧ (∀ q ∈ t, q ∈ closedBall v ρ) ∧
      ∀ u ∈ closedBall v ρ, ∃ q ∈ t, ‖u - q‖ ≤ 2 * r := by
  borelize F
  let μ := (finBasis ℝ F).addHaar
  refine ⟨(2 * (|ρ| + 1)) ^ finrank ℝ F, fun r hr => ?_⟩
  obtain ⟨s, hs, hsv⟩ := (isCompact_closedBall v ρ).elim_nhds_subcover (fun p => ball p r)
    fun p _ => ball_mem_nhds p hr.1
  obtain ⟨t, hts, hsep, hst⟩ := exists_separated_subset hr.1.le s
  refine ⟨t, ?_, fun q hq => hs q (hts hq), fun u hu => ?_⟩
  · have h1 : ∑ p ∈ t, μ (ball p (r / 2)) ≤ μ (ball v (|ρ| + 1)) := by
      rw [← measure_biUnion_finset (fun p hp q hq hpq => ball_disjoint_ball (by
        rw [add_halves, dist_eq_norm]
        exact hsep p hp q hq hpq)) fun _ _ => measurableSet_ball]
      refine measure_mono (iUnion₂_subset fun p hp => ball_subset_ball' ?_)
      linarith [mem_closedBall.1 (hs p (hts hp)), le_abs_self ρ, hr.2]
    simp only [μ.addHaar_ball_of_pos _ (half_pos hr.1),
      μ.addHaar_ball_of_pos v (by positivity : 0 < |ρ| + 1),
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
    have h2 := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 one_pos).ne'
      measure_ball_lt_top.ne).1 h1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    calc t.card * r ^ finrank ℝ F = 2 ^ finrank ℝ F * (t.card * (r / 2) ^ finrank ℝ F) := by
          rw [div_pow]
          field_simp
      _ ≤ _ := by
          rw [mul_pow]
          gcongr
  · obtain ⟨p, hp, hup⟩ := mem_iUnion₂.1 (hsv hu)
    obtain ⟨q, hq, hpq⟩ := hst p hp
    refine ⟨q, hq, (norm_sub_le_norm_sub_add_norm_sub u p q).trans ?_⟩
    exact (add_le_add (mem_ball_iff_norm.1 hup).le hpq).trans_eq (two_mul _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}

/-- Images of small balls are thin. -/
private theorem exists_nhds_isThin (T : MetricFrame I M n) (hF : finrank ℝ F + 2 ≤ finrank ℝ E)
    {φ : F → M} {O : Set F} (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, F) I 1 φ O) {v : F}
    (hv : v ∈ O) : ∃ V ∈ 𝓝 v, IsThin T (φ '' V) := by
  classical
  have : Nonempty M := ⟨φ v⟩
  have hn : finrank ℝ F + 2 ≤ n := hF.trans_eq T.finrank_eq
  -- an immersion of a neighbourhood of the point in a vector space
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I (φ v)) := inferInstance
  let e (x : M) : E × ℝ := (f x • extChartAt I (φ v) x, f x)
  have he : ContMDiff I 𝓘(ℝ, E × ℝ) ∞ e :=
    (f.contMDiff_smul contMDiffOn_extChartAt).prodMk_space f.contMDiff
  have hd (x : M) (hx : f x ≠ 0) : Function.Injective (mfderiv I 𝓘(ℝ, E × ℝ) e x) := by
    let g (p : E × ℝ) : E := p.2⁻¹ • p.1
    have hg : MDifferentiableAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) g (e x) :=
      ((differentiableAt_snd.inv (show (e x).2 ≠ 0 from hx)).smul
        differentiableAt_fst).mdifferentiableAt
    have h1 : g ∘ e =ᶠ[𝓝 x] extChartAt I (φ v) := by
      filter_upwards [f.continuous.continuousAt.eventually_ne hx] with y hy
      exact inv_smul_smul₀ hy _
    have h2 := isInvertible_mfderiv_extChartAt (I := I) (x := φ v) (y := x)
      (by rw [extChartAt_source]; exact f.support_subset_source hx)
    rw [← h1.mfderiv_eq, mfderiv_comp x hg (he.mdifferentiableAt (by simp))] at h2
    exact .of_comp (f := mfderiv 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) g (e x)) h2.injective
  have hL : IsCompact {x | 1 / 2 ≤ f x} := f.hasCompactSupport.of_isClosed_subset
    (isClosed_le continuous_const f.continuous) fun x hx => subset_tsupport _
      (lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ f x from hx) : 0 < f x).ne'
  have h1 : O ∩ φ ⁻¹' {x | f x = 1} ∈ 𝓝 v := inter_mem (hO.mem_nhds hv)
    ((hφ.continuousOn.continuousAt (hO.mem_nhds hv)).preimage_mem_nhds f.eventuallyEq_one)
  obtain ⟨ρ, hρ, hρO⟩ := nhds_basis_closedBall.mem_iff.1 h1
  have hφρ : ContMDiffOn 𝓘(ℝ, F) I 1 φ (closedBall v ρ) := hφ.mono (hρO.trans inter_subset_left)
  obtain ⟨K, hK⟩ := (contMDiffOn_iff_contDiffOn.1 ((he.of_le (by simp)).comp_contMDiffOn
    hφρ)).exists_lipschitzOnWith one_ne_zero (convex_closedBall v ρ) (isCompact_closedBall v ρ)
  obtain ⟨C, hC⟩ := exists_cover_closedBall v ρ
  refine ⟨closedBall v ρ, closedBall_mem_nhds v hρ, isThin_of_cover_of_isCompact (by lia) he hL
    (fun x hx => hd x (lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ f x from hx) : 0 < f x).ne')
    ((isCompact_closedBall v ρ).image_of_continuousOn hφρ.continuousOn).isClosed
    (half_pos one_pos) ?_ (C := C * (2 * (K + 1)) ^ finrank ℝ F) fun r hr => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ y hy
    have h2 : f (φ u) = 1 := (hρO hu).2
    have h3 := (norm_snd_le (e y - e (φ u))).trans_lt (mem_ball_iff_norm.1 hy)
    have h4 : |f y - 1| < 1 / 2 := h2 ▸ h3
    exact (by linarith [(abs_lt.1 h4).1] : 1 / 2 ≤ f y)
  · have hK1 : 0 < 2 * (K + 1 : ℝ) := by positivity
    obtain ⟨t, ht, htv, hvt⟩ := hC (r / (2 * (K + 1))) ⟨div_pos hr.1 hK1,
      (div_le_one hK1).2 (by linarith [hr.2, K.coe_nonneg])⟩
    refine ⟨t.image (e ∘ φ), ?_, ?_⟩
    · calc ((t.image (e ∘ φ)).card : ℝ) * r ^ (n - 2) ≤ t.card * r ^ finrank ℝ F :=
            mul_le_mul (Nat.cast_le.2 Finset.card_image_le) (pow_le_pow_of_le_one hr.1.le hr.2
              (Nat.le_sub_of_add_le hn)) (pow_nonneg hr.1.le _) (Nat.cast_nonneg _)
        _ = t.card * (r / (2 * (K + 1))) ^ finrank ℝ F * (2 * (K + 1)) ^ finrank ℝ F := by
            rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hK1.ne']
        _ ≤ _ := by gcongr
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨q, hq, huq⟩ := hvt u hu
      refine ⟨e (φ q), Finset.mem_image_of_mem _ hq, (hK.norm_sub_le hu (htv q hq)).trans
        ((mul_le_mul (le_add_of_nonneg_right zero_le_one) huq (norm_nonneg _)
          (by positivity)).trans_eq ?_)⟩
      field_simp

/-- **Images of codimension two**: a closed set is thin if near each of its points it lies in the
image of an open set of a vector space whose dimension is less by two at least. -/
theorem isThin_of_image [SigmaCompactSpace M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {T : MetricFrame I M n} (hF : finrank ℝ F + 2 ≤ finrank ℝ E) {S : Set M}
    (hS : IsClosed S) (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ (φ : F → M) (O : Set F), IsOpen O ∧
      ContMDiffOn 𝓘(ℝ, F) I 1 φ O ∧ S ∩ U ⊆ φ '' O) : IsThin T S := by
  choose U hU φ O hO hφ hSU using fun x : S => h x x.2
  choose! V hV hVT using fun x v hv => exists_nhds_isThin T hF (hO x) (hφ x) (v := v) hv
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds (f := fun x => Subtype.val ⁻¹' U x)
    fun x : S => continuous_subtype_val.continuousAt.preimage_mem_nhds (hU x)
  choose t htO ht htV using fun x => TopologicalSpace.countable_cover_nhdsWithin
    (f := V x) (s := O x) fun v hv => mem_nhdsWithin_of_mem_nhds (hV x v hv)
  have := hs.to_subtype
  have (x : s) := (ht x).to_subtype
  refine isThin_of_countable (A := fun k : Σ x : s, t x => φ k.1 '' V k.1 k.2)
    (fun k => hVT _ _ (htO _ k.2.2)) hS fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hsU ▸ mem_univ (⟨x, hx⟩ : S))
  obtain ⟨v, hv, rfl⟩ := hSU y ⟨hx, hxy⟩
  obtain ⟨u, hu, hvu⟩ := mem_iUnion₂.1 (htV y hv)
  exact mem_iUnion.2 ⟨⟨⟨y, hy⟩, u, hu⟩, v, hvu, rfl⟩

end FurtherProofs.InstantonKnot
