/-
Small stabilisers, isometries, and regular zero sets.
-/
import Canon.Lemmas.Goldman.Ergodicity.Stabiliser
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Tools for stabilisers of representations

In a compact connected Lie group the elements near `1` that fix some representation with minimal
infinitesimal centraliser are central; for an isometry `A` of a definite form the space is the
kernel plus the range of `A - 1`; near a regular point the zero set of a smooth function is null.

## Main results

* `Goldman.eventually_forall_mem_center_of_conjHom_eq`
* `Goldman.isCompl_ker_range_sub_one`
* `Goldman.exists_nhds_measure_zeroSet_eq_zero`
-/

open Set Filter Function LieGroup.ChartCalculus MeasureTheory Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

/-- The kernel and the range of `A - 1` are complements for an isometry `A` of a definite form. -/
theorem isCompl_ker_range_sub_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    {A : Module.End ℝ V} (hA : ∀ v w, B (A v) (A w) = B v w) :
    IsCompl (LinearMap.ker (A - 1)) (LinearMap.range (A - 1)) := by
  have hd : Disjoint (LinearMap.ker (A - 1)) (LinearMap.range (A - 1)) := by
    rw [Submodule.disjoint_def]
    rintro y hy ⟨w, rfl⟩
    by_contra h0
    have hfix : A ((A - 1) w) = (A - 1) w := sub_eq_zero.1 hy
    have h := hpos _ h0
    have e : B ((A - 1) w) ((A - 1) w) = 0 := by
      have : B (A w) (A ((A - 1) w)) = B w ((A - 1) w) := hA _ _
      rw [hfix] at this
      calc B ((A - 1) w) ((A - 1) w) = B (A w) ((A - 1) w) - B w ((A - 1) w) :=
            LinearMap.map_sub₂ B (A w) w _
        _ = 0 := by rw [this, sub_self]
    linarith
  refine ⟨hd, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A - 1))
    (LinearMap.range (A - 1))
  rw [hd.eq_bot, finrank_bot, add_zero] at h
  rw [h, add_comm, LinearMap.finrank_range_add_finrank_ker]

section LieGroup

open LieGroup NormedSpace
open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]

variable (E G) in
/-- **Small stabilisers are central**, uniformly in the representation: an element near `1` that
commutes with the values of a representation commutes with its logarithm. -/
theorem eventually_forall_mem_center_of_conjHom_eq (π : Type*) [Group π] :
    ∀ᶠ k in 𝓝 (1 : G), ∀ φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π,
      conjHom k φ = φ → k ∈ Subgroup.center G := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  have hcl : IsClosed (MonoidHom.mrange ι : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    (isCompact_range hι).isClosed
  have hmi : ∀ y ∈ MonoidHom.mrange ι, ∃ z ∈ MonoidHom.mrange ι, y * z = 1 := by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι a⁻¹, ⟨a⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨log, hmem, hlog1, hlogexp, hexp, hdiff⟩ := Gauge.exists_log hcl hmi 𝔤 h𝔤
  have hlog : Tendsto log (𝓝 1) (𝓝 0) := hlog1 ▸ hdiff.self_of_nhds.continuousAt.tendsto
  have hconj : ∀ᶠ X in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ), ∀ a ∈ (univ : Set G),
      ι a * X * ι a⁻¹ ∈ 𝔤 → log (exp (ι a * X * ι a⁻¹)) = ι a * X * ι a⁻¹ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    have ht : Tendsto (fun z : Matrix (Fin n) (Fin n) ℂ × G => ι z.2 * z.1 * ι z.2⁻¹) (𝓝 (0, a))
        (𝓝 0) :=
      (((hι.comp continuous_snd).mul continuous_fst).mul
        (hι.comp continuous_snd.inv)).tendsto' _ _ (by simp)
    exact ht.eventually hlogexp
  filter_upwards [(map_one ι ▸ hι.tendsto 1).eventually hexp,
    (hlog.comp (map_one ι ▸ hι.tendsto 1)).eventually hconj] with k hk hkc φ hφ hfix
  obtain ⟨v, hv⟩ : log (ι k) ∈ range (repDeriv (E := E) ι) := by
    rw [range_repDeriv hι hinj]
    exact (h𝔤 _).1 (hmem _)
  have hvc : v ∈ centerSubmodule 𝓘(ℝ, E) G := by
    refine mem_center_of_forall_fixed hφ fun a => repDeriv_injective hι hinj ?_
    have hm : ι (φ a) * log (ι k) * ι (φ a)⁻¹ ∈ 𝔤 := by
      rw [← hv, ← repDeriv_chartAd hι, h𝔤]
      exact range_repDeriv (E := E) hι hinj ▸ mem_range_self _
    have he : exp (ι (φ a) * log (ι k) * ι (φ a)⁻¹) = ι k := by
      have hu : exp (ι (φ a) * log (ι k) * ι (φ a)⁻¹) = ι (φ a) * exp (log (ι k)) * ι (φ a)⁻¹ :=
        exp_units_conj (Units.map (ι : G →* _) (toUnits (φ a))) (log (ι k))
      rw [hu, hk ⟨k, rfl⟩, ← map_mul, ← map_mul, ← (conjHom_eq_self_iff.1 hfix a).eq,
        mul_inv_cancel_right]
    have h : log (exp (ι (φ a) * log (ι k) * ι (φ a)⁻¹)) = ι (φ a) * log (ι k) * ι (φ a)⁻¹ :=
      hkc (φ a) trivial hm
    rw [he] at h
    rw [repDeriv_chartAd hι, hv]
    exact h.symm
  obtain ⟨γ, hγ, -, h0, -, -, hder⟩ := exists_oneParameter_of_injective hι hinj v
  have hk1 : γ 1 = k := hinj <| by rw [hγ, one_smul, hv, hk ⟨k, rfl⟩]
  exact hk1 ▸ (oneParameter_mem_center_iff h0 hder).2 hvc 1

end LieGroup

/-- **Regular zero sets are null.** Near a point where a smooth function has non-zero differential
its zero set is null for every additive Haar measure. -/
theorem exists_nhds_measure_zeroSet_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ ∞ F x) (hd : fderiv ℝ F x ≠ 0) :
    ∃ N ∈ 𝓝 x, ∀ μ : Measure E, μ.IsAddHaarMeasure → μ (N ∩ {y | F y = 0}) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ F x v := by
    by_contra h
    push Not at h
    exact hd (ContinuousLinearMap.ext fun v => le_antisymm (h v) (by
      have := h (-v)
      rw [map_neg] at this
      simpa using (neg_nonpos.1 this)))
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y ∧ 0 < fderiv ℝ F y v :=
    (((hF.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt (by simp)).and
      ((((hF.fderiv_right (m := ∞) le_rfl).continuousAt.clm_apply
        (continuousAt_const (y := v)))).eventually_const_lt hv)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨closedBall x (r / 2), closedBall_mem_nhds x (by linarith), fun μ hμ => ?_⟩
  have hcont : ContinuousOn F (closedBall x (r / 2)) := fun y hy =>
    (hball y (closedBall_subset_ball (by linarith) hy)).1.continuousAt.continuousWithinAt
  set K := closedBall x (r / 2) ∩ {y | F y = 0}
  have hK : MeasurableSet K :=
    (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton).measurableSet
  let L : ℝ →ₗ[ℝ] E := LinearMap.id.smulRight v
  have hae : ∀ᵐ y ∂μ, y ∈ Kᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem L volume μ hK.compl fun y => ?_
    have hsub : {t : ℝ | y + L t ∈ K}.Subsingleton := by
      intro s hs t ht
      by_contra hne
      wlog hst : s < t generalizing s t
      · exact this ht hs (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hst) (Ne.symm hne))
      have hline : ∀ u ∈ Icc s t, y + u • v ∈ ball x r := by
        have hc := ((convex_closedBall x (r / 2)).affine_preimage
          (AffineMap.lineMap y (y + v) : ℝ →ᵃ[ℝ] E)).ordConnected.out
          (show s ∈ _ by simpa [L, AffineMap.lineMap_apply, add_comm] using hs.1)
          (show t ∈ _ by simpa [L, AffineMap.lineMap_apply, add_comm] using ht.1)
        intro u hu
        have := hc hu
        simp only [mem_preimage, AffineMap.lineMap_apply, vsub_eq_sub, add_sub_cancel_left,
          vadd_eq_add] at this
        exact closedBall_subset_ball (by linarith) (add_comm y (u • v) ▸ this)
      have hderiv : ∀ u ∈ Icc s t, HasDerivAt (fun u : ℝ => F (y + u • v))
          (fderiv ℝ F (y + u • v) v) u := fun u hu => by
        have h1 : HasDerivAt (fun u : ℝ => y + u • v) v u := by
          simpa using ((hasDerivAt_id u).smul_const v).const_add y
        exact (hball _ (hline u hu)).1.hasFDerivAt.comp_hasDerivAt u h1
      have hmono : StrictMonoOn (fun u : ℝ => F (y + u • v)) (Icc s t) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s t)
          (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) fun u hu => ?_
        rw [interior_Icc] at hu
        rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]
        exact (hball _ (hline u (Ioo_subset_Icc_self hu))).2
      have := hmono (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
      have h1 : F (y + s • v) = 0 := by simpa [L] using hs.2
      have h2 : F (y + t • v) = 0 := by simpa [L] using ht.2
      simp [h1, h2] at this
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not] using hsub.measure_zero volume
  rw [ae_iff] at hae
  simpa only [mem_compl_iff, not_not, Set.ofPred_mem_eq] using hae

end Goldman
