/-
The density on a manifold of the image of a compactly supported density under an immersion of the
model space.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.Integral.Parametrization

/-!
# Push-forward of densities along immersions of the model space

Let `Φ : E → M` be a smooth map from the model space which is an immersion at the points of a
compact set `S`.  Near each point of `S` it is a diffeomorphism onto an open set, so the integral
over `E` of `G t (Φ t)`, for `G` supported over `S`, is the integral for the volume of a frame of
a finite sum `∑ c k x * G (σ k x) x`, with the functions `c k` smooth and `σ k` smooth local
inverses of `Φ` near their supports.

## Main results

* `Manifold.exists_pushforward_density_piece`: the statement near one point.
* `Manifold.exists_pushforward_density`: the statement for a compact set.
-/

open MeasureTheory Set Module Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The density of an immersion near a point.**  Near a point at which `Φ` is an immersion, every
smooth compactly supported function `ρ` on `E` gives a smooth function `c` and a smooth local
inverse `σ` of `Φ` with `∫ ρ t G (t, Φ t) = ∫ c x G (σ x, x)`, which maps the support of `c` into
that of `ρ` and does not enlarge integrals by more than a constant factor. -/
theorem exists_pushforward_density_piece (he : IsLocalFrameOn I E ∞ e univ) {Φ : E → M}
    (hΦ : ContMDiff 𝓘(ℝ, E) I ∞ Φ) {t₀ : E}
    (himm : Injective (mfderiv 𝓘(ℝ, E) I Φ t₀)) :
    ∃ W : Set E, IsOpen W ∧ t₀ ∈ W ∧ Bornology.IsBounded W ∧
      ∀ ρ : E → ℝ, ContDiff ℝ ∞ ρ → tsupport ρ ⊆ W →
        ∃ (c : M → ℝ) (σ : M → E) (U : Set M), IsOpen U ∧ ContMDiff I 𝓘(ℝ) ∞ c ∧
          ContMDiffOn I 𝓘(ℝ, E) ∞ σ U ∧ tsupport c ⊆ U ∧ HasCompactSupport c ∧
          σ '' tsupport c ⊆ tsupport ρ ∧
          (∃ C, 0 ≤ C ∧ ∀ f : E → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
            ∫ x in tsupport c, f (σ x) ∂frameVolume e ≤
              C * ∫ t in tsupport ρ, f t ∂(finBasis ℝ E).addHaar) ∧
          ∀ G : E → M → ℝ, Continuous ↿G →
            ∫ t, ρ t * G t (Φ t) ∂(finBasis ℝ E).addHaar =
              ∫ x, c x * G (σ x) x ∂frameVolume e := by
  classical
  set μ := (finBasis ℝ E).addHaar with hμ
  set x₀ := Φ t₀ with hx₀
  set g : E → E := extChartAt I x₀ ∘ Φ with hg
  set O : Set E := Φ ⁻¹' (extChartAt I x₀).source with hO
  have hOo : IsOpen O := (isOpen_extChartAt_source x₀).preimage hΦ.continuous
  have ht₀ : t₀ ∈ O := mem_extChartAt_source x₀
  have hgd : ContDiffOn ℝ ∞ g O := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_extChartAt (n := ∞)).comp hΦ.contMDiffOn fun t ht => by
      rwa [← extChartAt_source I x₀]
  have hgat : ∀ t ∈ O, ContDiffAt ℝ ∞ g t := fun t ht => hgd.contDiffAt (hOo.mem_nhds ht)
  set G₀ : E →L[ℝ] E := (tangentCoordChange I (Φ t₀) x₀ (Φ t₀)).comp (mfderiv 𝓘(ℝ, E) I Φ t₀)
    with hG₀
  have hD : HasFDerivAt g G₀ t₀ :=
    hasFDerivAt_extChartAt_comp I ((hΦ t₀).mdifferentiableAt (by simp)) ht₀
  have hinj : Injective (fderiv ℝ g t₀) := by
    rw [hD.fderiv]
    intro v w h
    exact himm (((tangentCoordChange_self (mem_extChartAt_source (I := I) x₀)).symm.trans h).trans
      (tangentCoordChange_self (mem_extChartAt_source (I := I) x₀)))
  let f' : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g t₀ : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have hf' : HasFDerivAt g (f' : E →L[ℝ] E) t₀ := by
    have h : (f' : E →L[ℝ] E) = fderiv ℝ g t₀ := by
      ext v
      rfl
    rw [h]
    exact ((hgat t₀ ht₀).differentiableAt (by simp)).hasFDerivAt
  set P := (hgat t₀ ht₀).toOpenPartialHomeomorph g hf' (by simp) with hP
  set D : Set E := {t ∈ O | (fderiv ℝ g t).det ≠ 0} with hDdef
  have hdetc : ContinuousOn (fun t => (fderiv ℝ g t).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hgd.continuousOn_fderiv_of_isOpen hOo (by simp))
  have hDo : IsOpen D := hdetc.isOpen_inter_preimage hOo isOpen_ne
  have ht₀D : t₀ ∈ D := by
    refine ⟨ht₀, fun h => ?_⟩
    exact (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ g t₀ : E →ₗ[ℝ] E)) h).ne'
      (LinearMap.ker_eq_bot.2 hinj)
  set W : Set E := P.source ∩ D ∩ Metric.ball t₀ 1 with hWdef
  have hWo : IsOpen W := (P.open_source.inter hDo).inter Metric.isOpen_ball
  have hWP : W ⊆ P.source := fun t ht => ht.1.1
  have hWO : W ⊆ O := fun t ht => ht.1.2.1
  refine ⟨W, hWo,
    ⟨⟨(hgat t₀ ht₀).mem_toOpenPartialHomeomorph_source hf' (by simp), ht₀D⟩,
      Metric.mem_ball_self one_pos⟩,
    Metric.isBounded_ball.subset fun t ht => ht.2, fun ρ hρ hρW => ?_⟩
  have himo : IsOpen (P '' W) := P.isOpen_image_of_subset_source hWo hWP
  set U : Set M := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' (P '' W) with hU
  have hUo : IsOpen U :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) himo
  set σ : M → E := fun x => P.symm (extChartAt I x₀ x) with hσ
  have hsymm : ContDiffOn ℝ ∞ P.symm (P '' W) := by
    rintro _ ⟨t, ht, rfl⟩
    have hdet : (fderiv ℝ g t).det ≠ 0 := ht.1.2.2
    refine (P.contDiffAt_symm (f₀' := (LinearEquiv.ofInjectiveEndo (fderiv ℝ g t : E →ₗ[ℝ] E)
      ?_).toContinuousLinearEquiv) (P.map_source (hWP ht)) ?_ ?_).contDiffWithinAt
    · refine LinearMap.ker_eq_bot.1 ?_
      by_contra hker
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)
    · rw [P.left_inv (hWP ht)]
      exact ((hgat t (hWO ht)).differentiableAt (by simp)).hasFDerivAt
    · rw [P.left_inv (hWP ht)]
      exact hgat t (hWO ht)
  have hσU : ContMDiffOn I 𝓘(ℝ, E) ∞ σ U := by
    refine hsymm.contMDiffOn.comp ((contMDiffOn_extChartAt (n := ∞)).mono ?_) fun x hx => hx.2
    intro x hx
    rw [← extChartAt_source I x₀]
    exact hx.1
  have hσW : ∀ x ∈ U, σ x ∈ W := by
    rintro x ⟨-, t, ht, htx⟩
    show P.symm (extChartAt I x₀ x) ∈ W
    rw [← htx, P.left_inv (hWP ht)]
    exact ht
  have hΦU : ∀ t ∈ W, Φ t ∈ U := fun t ht => ⟨hWO ht, t, ht, rfl⟩
  have hσΦ : ∀ t ∈ W, σ (Φ t) = t := fun t ht => P.left_inv (hWP ht)
  have hdens : ∀ x ∈ U, (chartDensity e x₀ (extChartAt I x₀ x)).toReal ≠ 0 := fun x hx =>
    (toReal_chartDensity_pos he x₀ ((extChartAt I x₀).map_source hx.1)).ne'
  set c₀ : M → ℝ := fun x => ρ (σ x) * |(fderiv ℝ g (σ x)).det|⁻¹ *
    ((chartDensity e x₀ (extChartAt I x₀ x)).toReal)⁻¹ with hc₀
  set c : M → ℝ := U.indicator c₀ with hc
  have hρc : IsCompact (tsupport ρ) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ρ)
      ((Metric.isBounded_ball.subset fun t ht => (hρW ht).2))
  set K : Set M := Φ '' tsupport ρ with hK
  have hKc : IsCompact K := hρc.image hΦ.continuous
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hΦU t (hρW ht)
  have hc0 : ∀ x ∉ K, c x = 0 := by
    intro x hx
    by_cases hxU : x ∈ U
    · have : σ x ∉ tsupport ρ := by
        intro h
        refine hx ⟨σ x, h, ?_⟩
        refine (extChartAt I x₀).injOn (hWO (hσW x hxU)) hxU.1 ?_
        obtain ⟨t, ht, htx⟩ := hxU.2
        show g (σ x) = _
        have hσt : σ x = t := by
          show P.symm (extChartAt I x₀ x) = t
          rw [← htx, P.left_inv (hWP ht)]
        rw [hσt, ← htx]
        rfl
      simp [hc, indicator_of_mem hxU, hc₀, image_eq_zero_of_notMem_tsupport this]
    · simp [hc, indicator_of_notMem hxU]
  have hKt : tsupport c ⊆ K :=
    closure_minimal (fun x hx => by_contra fun hxK => hx (hc0 x hxK)) hKc.isClosed
  have hcs : ContMDiff I 𝓘(ℝ) ∞ c := by
    intro x
    by_cases hxU : x ∈ U
    · have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ σ x := hσU.contMDiffAt (hUo.mem_nhds hxU)
      have hdet : (fderiv ℝ g (σ x)).det ≠ 0 := (hσW x hxU).1.2.2
      have h2 : ContDiffAt ℝ ∞ (fun t => ρ t * |(fderiv ℝ g t).det|⁻¹) (σ x) := by
        refine hρ.contDiffAt.mul (ContDiffAt.inv ?_ (abs_ne_zero.2 hdet))
        refine ContDiffAt.comp (g := fun r : ℝ => |r|) (σ x) (contDiffAt_abs hdet) ?_
        have hb : ∀ T : E →L[ℝ] E, T.det = (finBasis ℝ E).det fun j => T (finBasis ℝ E j) :=
          fun T => by
            rw [show (fun j => T (finBasis ℝ E j)) = (T : E →ₗ[ℝ] E) ∘ finBasis ℝ E from rfl,
              Basis.det_comp, Basis.det_self, mul_one]
        simp only [hb]
        exact contDiffAt_basis_det (n := ∞) (X := fun j t => fderiv ℝ g t (finBasis ℝ E j))
          (fun j => ((hgat (σ x) (hWO (hσW x hxU))).fderiv_right (m := ∞) (by simp)).clm_apply
            contDiffAt_const) (finBasis ℝ E)
      have h3 : ContMDiffAt I 𝓘(ℝ) ∞
          (fun y => ((chartDensity e x₀ (extChartAt I x₀ y)).toReal)⁻¹) x := by
        have hy : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
          (extChartAt I x₀).map_source hxU.1
        have hd := ((contDiffOn_toReal_chartDensity he x₀).contDiffAt
          ((isOpen_extChartAt_target_of_boundaryless (I := I) x₀).mem_nhds hy)).inv (hdens x hxU)
        exact hd.comp_contMDiffAt (contMDiffAt_extChartAt' (by
          rw [← extChartAt_source I x₀]
          exact hxU.1))
      refine ((h2.comp_contMDiffAt h1).mul h3).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hxU] with y hy
      simp [hc, indicator_of_mem hy, hc₀]
    · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hxU (hKU h)] with y hy
      exact hc0 y hy
  have hU' : U ⊆ (chartAt H x₀).source := fun x hx => by
    rw [← extChartAt_source I x₀]
    exact hx.1
  -- the change of variables for functions supported in `U`
  have hchange : ∀ F : M → ℝ, AEStronglyMeasurable F (chartVolume e x₀) → (∀ x ∉ U, F x = 0) →
      ∫ x, F x ∂frameVolume e = ∫ t in W, |(fderiv ℝ g t).det| •
        ((chartDensity e x₀ (g t)).toReal • F (Φ t)) ∂μ := by
    intro F hFm hF0
    have hR : ∫ x, F x ∂frameVolume e = ∫ x, F x ∂chartVolume e x₀ := by
      rw [← frameVolume_restrict_chartAt_source e x₀]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => hF0 x fun h => hx (hU' h)).symm
    rw [hR, integral_chartVolume he x₀ hFm]
    set h : E → ℝ := fun y => (chartDensity e x₀ y).toReal • F ((extChartAt I x₀).symm y) with hh
    have hsub : g '' W ⊆ (extChartAt I x₀).target := by
      rintro _ ⟨t, ht, rfl⟩
      exact (extChartAt I x₀).map_source (hWO ht)
    have hzero : ∀ y ∈ (extChartAt I x₀).target \ (g '' W), h y = 0 := by
      intro y hy
      have : (extChartAt I x₀).symm y ∉ U := by
        rintro ⟨-, t, ht, hty⟩
        refine hy.2 ⟨t, ht, ?_⟩
        rw [show g t = P t from rfl, hty, (extChartAt I x₀).right_inv hy.1]
      show (chartDensity e x₀ y).toReal • F ((extChartAt I x₀).symm y) = 0
      rw [hF0 _ this, smul_zero]
    show ∫ y in (extChartAt I x₀).target, h y ∂μ = _
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target I x₀) hsub
      hzero, integral_image_eq_integral_abs_det_fderiv_smul μ hWo.measurableSet
        (fun t ht => ((hgat t (hWO ht)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (P.injOn.mono hWP)]
    refine setIntegral_congr_fun hWo.measurableSet fun t ht => ?_
    show _ = _ • (_ • F (Φ t))
    simp only [hh, show (extChartAt I x₀).symm (g t) = Φ t from
      (extChartAt I x₀).left_inv (hWO ht)]
  have hσK : σ '' tsupport c ⊆ tsupport ρ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hKt hx
    rw [hσΦ t (hρW ht)]
    exact ht
  -- integrals over the support
  have hJc : ContinuousOn (fun t => |(fderiv ℝ g t).det| * (chartDensity e x₀ (g t)).toReal) W := by
    refine ((continuous_abs.comp_continuousOn (hdetc.mono hWO))).mul ?_
    exact (contDiffOn_toReal_chartDensity he x₀).continuousOn.comp
      (hgd.continuousOn.mono hWO) fun t ht => (extChartAt I x₀).map_source (hWO ht)
  obtain ⟨C, hC⟩ := hρc.exists_bound_of_continuousOn (hJc.mono hρW)
  refine ⟨c, σ, U, hUo, hcs, hσU, hKt.trans hKU,
    hKc.of_isClosed_subset (isClosed_tsupport c) hKt, hσK,
    ⟨max C 0, le_max_right _ _, fun f hf hf0 => ?_⟩, fun G hG => ?_⟩
  · have hTm : MeasurableSet (tsupport c) := (isClosed_tsupport c).measurableSet
    have hσc : ContinuousOn (fun x => f (σ x)) (tsupport c) :=
      hf.comp_continuousOn (hσU.continuousOn.mono (hKt.trans hKU))
    rw [← integral_indicator hTm, hchange _
      ((aestronglyMeasurable_indicator_iff hTm).2 (hσc.aestronglyMeasurable hTm))
      fun x hx => indicator_of_notMem (fun h => hx (hKU (hKt h))) _]
    have hint : IntegrableOn f (tsupport ρ) μ := hf.continuousOn.integrableOn_compact hρc
    calc _ ≤ ∫ t in W, (tsupport ρ).indicator (fun t => max C 0 * f t) t ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_)
            ((IntegrableOn.integrable_indicator (f := fun t => max C 0 * f t) (hint.const_mul _)
              hρc.measurableSet)).integrableOn ?_
          · exact smul_nonneg (abs_nonneg _) (smul_nonneg ENNReal.toReal_nonneg
              (indicator_nonneg (fun x _ => hf0 _) _))
          · refine (ae_restrict_iff' hWo.measurableSet).2 (ae_of_all _ fun t ht => ?_)
            simp only [smul_eq_mul]
            by_cases hx : Φ t ∈ tsupport c
            · have htρ : t ∈ tsupport ρ := by
                have h := hσK ⟨Φ t, hx, rfl⟩
                rwa [hσΦ t ht] at h
              rw [indicator_of_mem hx, indicator_of_mem htρ, hσΦ t ht, ← mul_assoc]
              refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left C 0)) (hf0 t)
              exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hC t htρ))
            · rw [indicator_of_notMem hx, mul_zero, mul_zero]
              exact indicator_nonneg (fun t _ => mul_nonneg (le_max_right _ _) (hf0 t)) t
      _ = max C 0 * ∫ t in tsupport ρ, f t ∂μ := by
          rw [setIntegral_indicator hρc.measurableSet, inter_eq_right.2 hρW, integral_const_mul]
  set F : M → ℝ := fun x => c x * G (σ x) x with hF
  have hF0 : ∀ x ∉ U, F x = 0 := fun x hx => by simp [hF, hc, indicator_of_notMem hx]
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hxU : x ∈ U
    · exact hcs.continuous.continuousAt.mul (hG.continuousAt.comp
        ((hσU.continuousOn.continuousAt (hUo.mem_nhds hxU)).prodMk continuousAt_id))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hxU (hKU h)] with y hy
      simp [hF, hc0 y hy]
  show _ = ∫ x, F x ∂frameVolume e
  rw [hchange F hFc.aestronglyMeasurable hF0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h => ht (hρW h), zero_mul]]
  refine setIntegral_congr_fun hWo.measurableSet fun t ht => ?_
  have hdet : |(fderiv ℝ g t).det| ≠ 0 := abs_ne_zero.2 ht.1.2.2
  have hd : (chartDensity e x₀ (g t)).toReal ≠ 0 := hdens (Φ t) (hΦU t ht)
  have hgt' : extChartAt I x₀ (Φ t) = g t := rfl
  simp only [hF, hc, hc₀, indicator_of_mem (hΦU t ht), hσΦ t ht, smul_eq_mul, hgt']
  field_simp

/-- **The density of an immersion.**  If `Φ` is an immersion at the points of a compact set `S`,
the integral of `G (t, Φ t)` over `E`, for `G` supported over `S`, is the integral over `M` of a
finite sum `∑ c k x G (σ k x, x)`, with `c k` and `σ k` smooth on `M`; for a neighbourhood `V` of
`S` the `σ k` map the supports of the `c k` into `V` and enlarge integrals at most by a factor. -/
theorem exists_pushforward_density [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ) {Φ : E → M}
    (hΦ : ContMDiff 𝓘(ℝ, E) I ∞ Φ) {S : Set E} (hS : IsCompact S)
    (himm : ∀ t ∈ S, Injective (mfderiv 𝓘(ℝ, E) I Φ t)) {V : Set E} (hVo : IsOpen V)
    (hSV : S ⊆ V) (hVb : Bornology.IsBounded V) :
    ∃ (n : ℕ) (c : Fin n → M → ℝ) (σ : Fin n → M → E),
      (∀ k, ContMDiff I 𝓘(ℝ) ∞ (c k) ∧ ContMDiff I 𝓘(ℝ, E) ∞ (σ k) ∧
        σ k '' tsupport (c k) ⊆ V ∧
        ∃ C, 0 ≤ C ∧ ∀ f : E → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
          ∫ x in tsupport (c k), f (σ k x) ∂frameVolume e ≤
            C * ∫ t in V, f t ∂(finBasis ℝ E).addHaar) ∧
      ∀ G : E → M → ℝ, Continuous ↿G → (∀ t ∉ S, ∀ x, G t x = 0) →
        ∫ t, G t (Φ t) ∂(finBasis ℝ E).addHaar =
          ∫ x, ∑ k, c k x * G (σ k x) x ∂frameVolume e := by
  classical
  choose W hWo htW hWb hW using fun t : S =>
    exists_pushforward_density_piece he hΦ (himm t t.2)
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun t => W t ∩ V) (fun t => (hWo t).inter hVo)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, htW ⟨t, ht⟩, hSV ht⟩
  obtain ⟨n, ⟨φ⟩⟩ : ∃ n : ℕ, Nonempty (Fin n ≃ s) := ⟨s.card, ⟨s.equivFin.symm⟩⟩
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, E)) hS.isClosed
    (fun k => W (φ k).1 ∩ V) (fun k => (hWo _).inter hVo) fun t ht => by
      obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (hs ht)
      exact mem_iUnion.2 ⟨φ.symm ⟨i, hi⟩, by simpa using hti⟩
  choose c σ U hU hc hσ hcU hcK hcS hcC hcG using fun k =>
    hW (φ k).1 (p k) (contMDiff_iff_contDiff.1 (p k).contMDiff)
      ((hp k).trans inter_subset_left)
  have hω : ∀ k, ∃ τ : M → E, ContMDiff I 𝓘(ℝ, E) ∞ τ ∧ ∀ x ∈ tsupport (c k), τ x = σ k x := by
    intro k
    obtain ⟨χ, hω0, hω1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := I) (n := (⊤ : ℕ∞))
      (hU k).isClosed_compl (isClosed_tsupport (c k)) (disjoint_compl_left.mono_right (hcU k))
    refine ⟨fun x => χ x • σ k x, fun x => ?_, fun x hx => ?_⟩
    · by_cases hxU : x ∈ U k
      · exact χ.contMDiff.contMDiffAt.smul ((hσ k).contMDiffAt ((hU k).mem_nhds hxU))
      · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
        filter_upwards [hω0.filter_mono (nhds_le_nhdsSet hxU)] with y hy
        simp [hy]
    · show χ x • σ k x = σ k x
      rw [hω1.self_of_nhdsSet x hx, one_smul]
  choose τ hτ hτσ using hω
  refine ⟨n, c, τ, fun k => ⟨hc k, hτ k, ?_, ?_⟩, fun G hG hG0 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hτσ k x hx]
    exact (hp k (hcS k ⟨x, hx, rfl⟩)).2
  · obtain ⟨C, hC0, hC⟩ := hcC k
    refine ⟨C, hC0, fun f hf hf0 => ?_⟩
    rw [setIntegral_congr_fun (isClosed_tsupport (c k)).measurableSet
      (g := fun x => f (σ k x)) fun x hx => by rw [hτσ k x hx]]
    refine (hC f hf hf0).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact setIntegral_mono_set
      ((hf.continuousOn.integrableOn_compact hVb.isCompact_closure).mono_set subset_closure)
      (ae_of_all _ hf0) ((hp k).trans inter_subset_right).eventuallyLE
  have heq : ∀ k x, c k x * G (τ k x) x = c k x * G (σ k x) x := fun k x => by
    by_cases hx : c k x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [hτσ k x (subset_tsupport _ hx)]
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ k, Integrable (fun t => p k t * G t (Φ t)) (finBasis ℝ E).addHaar := fun k => by
    refine ((p k).contMDiff.continuous.mul (hG.comp
      (continuous_id.prodMk hΦ.continuous))).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hS fun t ht => by
      show p k t * G t (Φ t) = 0
      rw [hG0 t ht, mul_zero]
  have hcont : ∀ k, Continuous fun x => c k x * G (σ k x) x := fun k => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U k
    · exact (hc k).continuous.continuousAt.mul (hG.continuousAt.comp
        (((hσ k).continuousOn.continuousAt ((hU k).mem_nhds hx)).prodMk continuousAt_id))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport (c k)).isOpen_compl.mem_nhds fun h => hx (hcU k h)]
        with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hintM : ∀ k, Integrable (fun x => c k x * G (σ k x) x) (frameVolume e) := fun k =>
    (hcont k).integrable_of_hasCompactSupport (hcK k).mul_right
  calc ∫ t, G t (Φ t) ∂(finBasis ℝ E).addHaar =
        ∫ t, ∑ k, p k t * G t (Φ t) ∂(finBasis ℝ E).addHaar := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        show G t (Φ t) = ∑ k, p k t * G t (Φ t)
        by_cases ht : t ∈ S
        · have h1 := p.sum_eq_one ht
          rw [finsum_eq_sum_of_fintype] at h1
          rw [← Finset.sum_mul, h1, one_mul]
        · simp [hG0 t ht]
    _ = ∑ k, ∫ x, c k x * G (σ k x) x ∂frameVolume e := by
        rw [integral_finsetSum _ fun k _ => hint k]
        exact Finset.sum_congr rfl fun k _ => hcG k G hG
    _ = ∫ x, ∑ k, c k x * G (τ k x) x ∂frameVolume e := by
        simp only [heq]
        exact (integral_finsetSum _ fun k _ => hintM k).symm

end Manifold
