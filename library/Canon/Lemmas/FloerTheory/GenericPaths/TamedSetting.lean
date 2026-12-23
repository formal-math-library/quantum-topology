/-
The setting of compactness for structures that converge to an almost complex structure.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.CurveSetting
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A taming field for converging structures

On a compact manifold an almost complex structure is tamed by some continuous field of
alternating forms on an ambient space, the forms that tame at a point being convex.  The
structures near it, and so the tail of a sequence that converges to it, are tamed by the same
field with one constant.  So a converging sequence gives a setting for the compactness of
holomorphic curves without boundary, and no symplectic form is needed.

## Main results

* `FloerTheory.GenericPaths.exists_alternating_pos`: a taming form of a complex structure.
* `FloerTheory.GenericPaths.exists_tamingField`: the field.
* `FloerTheory.GenericPaths.exists_isCurveSetting_of_tendsto`: the setting.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis Symplectic.GromovCompactness HeegaardFloer

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear complex structure is tamed by an alternating form. -/
theorem exists_alternating_pos (C : E →L[ℝ] E) (hC : ∀ v, C (C v) = -v) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ v, B v v = 0) ∧ ∀ v ≠ 0, 0 < B v (C v) := by
  set T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  set β : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (T.toContinuousLinearMap.comp C) T.toContinuousLinearMap
  refine ⟨β - β.flip, fun v => by simp, fun v hv => ?_⟩
  have h : (β - β.flip) v (C v) = ⟪T (C v), T (C v)⟫ + ⟪T v, T v⟫ := by
    simp [β, hC]
  rw [h]
  exact add_pos_of_nonneg_of_pos real_inner_self_nonneg
    (real_inner_self_pos.2 (by simpa using hv))

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}
  {φ : OpenPartialHomeomorph M E}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The derivative of an embedding, read in a chart at a point of its source. -/
theorem pushTangent_eq_fderiv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {x : M} (hx : x ∈ φ.source)
    (ξ : TangentSpace 𝓘(ℝ, E) x) :
    pushTangent e x ξ =
      fderiv ℝ (e ∘ φ.symm) (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) := by
  have key : ∀ z : M, z = x → ∀ a : E, a = ξ → pushTangent e z a = pushTangent e x ξ := by
    rintro z rfl a rfl
    rfl
  exact (key _ (φ.left_inv hx) _ (mfderiv_symm_apply_mfderiv hφ hx ξ)).symm.trans
    (fderiv_comp_symm_eq_pushTangent hφ he (φ.map_source hx) _).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The coefficients of a field in a chart act as the field does. -/
theorem chartCoeff_mfderiv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (A : EndomorphismField 𝓘(ℝ, E) M) {x : M} (hx : x ∈ φ.source)
    (ξ : TangentSpace 𝓘(ℝ, E) x) (z : ℝ × ℝ) :
    chartCoeff φ (fun _ => A) (z, φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (A x ξ) := by
  have key : ∀ z : M, z = x → ∀ a : E, a = ξ →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z (A z a) : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (A x ξ) := by
    rintro z rfl a rfl
    rfl
  exact key _ (φ.left_inv hx) _ (mfderiv_symm_apply_mfderiv hφ hx ξ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A vector with zero coordinates is zero. -/
theorem eq_zero_of_mfderiv_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M}
    (hx : x ∈ φ.source) {ξ : TangentSpace 𝓘(ℝ, E) x}
    (h : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ : E) = 0) : ξ = 0 := by
  have h1 := mfderiv_symm_apply_mfderiv hφ hx ξ
  rw [h] at h1
  exact h1.symm.trans (map_zero _)

variable [CompactSpace M] [T2Space M]

/-- **The taming field.**  An almost complex structure is tamed by a continuous field of
alternating forms on the space of an immersion. -/
theorem exists_tamingField [FiniteDimensional ℝ W]
    {A : EndomorphismField 𝓘(ℝ, E) M} (hA : IsAlmostComplexPath 𝓘(ℝ, E) fun _ => A)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x)) :
    ∃ Ω : M → W →L[ℝ] W →L[ℝ] ℝ, Continuous Ω ∧ (∀ x w, Ω x w w = 0) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), ξ ≠ 0 →
        0 < Ω x (pushTangent e x ξ) (pushTangent e x (A x ξ)) := by
  set t : M → Set (W →L[ℝ] W →L[ℝ] ℝ) := fun x => {B | (∀ w, B w w = 0) ∧
    ∀ ξ : TangentSpace 𝓘(ℝ, E) x, ξ ≠ 0 →
      0 < B (pushTangent e x ξ) (pushTangent e x (A x ξ))}
  suffices h : ∃ Ω : C(M, W →L[ℝ] W →L[ℝ] ℝ), ∀ x, Ω x ∈ t x by
    obtain ⟨Ω, hΩ⟩ := h
    exact ⟨Ω, Ω.continuous, fun x => (hΩ x).1, fun x => (hΩ x).2⟩
  refine exists_continuous_forall_mem_convex_of_local (fun x => ?_) fun x₀ => ?_
  · rintro B₁ ⟨h₁, h₁'⟩ B₂ ⟨h₂, h₂'⟩ a b ha hb hab
    refine ⟨fun w => by simp [h₁ w, h₂ w], fun ξ hξ => ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_add] at hab
      simpa [hab] using h₂' ξ hξ
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha ha0.symm) (h₁' ξ hξ))
        (mul_nonneg hb (h₂' ξ hξ).le)
  have : ProperSpace E := FiniteDimensional.proper_real E
  set φ := chartAt E x₀
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ φ.source := mem_chart_source E x₀
  set D : E → E →L[ℝ] W := fderiv ℝ (e ∘ φ.symm)
  set C : E → E →L[ℝ] E := fun y => chartCoeff φ (fun _ => A) ((0, 0), y)
  have hD : ContinuousOn D φ.target :=
    (contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))
      ).continuousOn_fderiv_of_isOpen φ.open_target (by simp)
  have hC : ContinuousOn C φ.target := by
    have h := continuousOn_chartCoeff_pathFamily (ι := Unit) (P := fun _ _ => A) continuous_const
      (fun _ => hA) hφ 0
    exact h.comp (f := fun y : E => ((), ((0 : ℝ), y))) (by fun_prop)
      fun y hy => ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, hy⟩
  -- a form at the centre
  have hCC : ∀ v, C (φ x₀) (C (φ x₀) v) = -v := fun v => by
    obtain ⟨ξ, rfl⟩ : ∃ ξ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ ξ = v :=
      (mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_surjective hx₀ v
    rw [chartCoeff_mfderiv hφ A hx₀, chartCoeff_mfderiv hφ A hx₀,
      hA.1 0 ⟨le_rfl, zero_le_one⟩, map_neg]
    rfl
  obtain ⟨B, hB0, hBpos⟩ := exists_alternating_pos (C (φ x₀)) hCC
  have hD0 : Injective (D (φ x₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨ξ, rfl⟩ : ∃ ξ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ ξ = v :=
      (mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_surjective hx₀ v
    rw [← pushTangent_eq_fderiv hφ he hx₀] at hv
    rw [(injective_iff_map_eq_zero _).1 (hinj x₀) ξ hv]
    exact map_zero _
  obtain ⟨P₀, hP₀⟩ := LinearMap.exists_leftInverse_of_injective (D (φ x₀) : E →ₗ[ℝ] W)
    (LinearMap.ker_eq_bot.2 hD0)
  set P : W →L[ℝ] E := LinearMap.toContinuousLinearMap P₀
  have hP : ∀ v, P (D (φ x₀) v) = v := fun v => LinearMap.congr_fun hP₀ v
  set G : E × E → ℝ := fun q => B (P (D q.1 q.2)) (P (D q.1 (C q.1 q.2))) with hG
  have hGc : ContinuousOn G (φ.target ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : E × E => D q.1) (φ.target ×ˢ univ) :=
      hD.comp continuous_fst.continuousOn fun q hq => hq.1
    have h2 : ContinuousOn (fun q : E × E => C q.1) (φ.target ×ˢ univ) :=
      hC.comp continuous_fst.continuousOn fun q hq => hq.1
    exact (continuousOn_const.clm_apply (continuousOn_const.clm_apply
      (h1.clm_apply continuous_snd.continuousOn))).clm_apply (continuousOn_const.clm_apply
        (h1.clm_apply (h2.clm_apply continuous_snd.continuousOn)))
  have hev : ∀ᶠ y in 𝓝 (φ x₀), ∀ v ∈ sphere (0 : E) 1, 0 < G (y, v) :=
    (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun v hv => by
      refine (hGc.continuousAt ((φ.open_target.prod isOpen_univ).mem_nhds
        ⟨φ.map_source hx₀, mem_univ _⟩)).eventually_const_lt (u := 0) ?_
      simp only [hG, hP]
      exact hBpos v (ne_of_mem_sphere hv one_ne_zero)
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 hev
  refine ⟨φ.source ∩ φ ⁻¹' U, (φ.isOpen_inter_preimage hUo).mem_nhds ⟨hx₀, hxU⟩,
    fun _ => B.bilinearComp P P, continuousOn_const, fun x hx => ⟨fun w => hB0 _, fun ξ hξ => ?_⟩⟩
  set v : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ
  have hv : v ≠ 0 := fun h => hξ (eq_zero_of_mfderiv_chart hφ hx.1 h)
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have h := hU (φ x) hx.2 (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  simp only [hG, map_smul, smul_apply, smul_eq_mul] at h
  rw [pushTangent_eq_fderiv hφ he hx.1, pushTangent_eq_fderiv hφ he hx.1,
    ← chartCoeff_mfderiv hφ A hx.1 ξ (0, 0)]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h hn.le) hn.le

omit [T2Space M] in
/-- The tail of a converging sequence is tamed, with the limit, with one constant. -/
theorem exists_eventually_taming {J : ℕ → EndomorphismField 𝓘(ℝ, E) M}
    {A : EndomorphismField 𝓘(ℝ, E) M} (hc : Continuous (constantPaths J A))
    (hJ : ∀ k, IsAlmostComplexPath 𝓘(ℝ, E) (constantPaths J A k))
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {Ω : M → W →L[ℝ] W →L[ℝ] ℝ} (hΩ : Continuous Ω)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), ξ ≠ 0 →
      0 < Ω x (pushTangent e x ξ) (pushTangent e x (A x ξ))) :
    ∃ c > 0, ∀ᶠ k : OnePoint ℕ in 𝓝 OnePoint.infty, ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      c * (‖pushTangent e x ξ‖ ^ 2 + ‖pushTangent e x (structuresWithLimit J A k x ξ)‖ ^ 2) ≤
        Ω x (pushTangent e x ξ) (pushTangent e x (structuresWithLimit J A k x ξ)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ c > 0, ∀ᶠ k : OnePoint ℕ in 𝓝 OnePoint.infty,
      ∀ x ∈ U, ∀ ξ : TangentSpace 𝓘(ℝ, E) x,
        c * (‖pushTangent e x ξ‖ ^ 2 + ‖pushTangent e x (structuresWithLimit J A k x ξ)‖ ^ 2) ≤
          Ω x (pushTangent e x ξ) (pushTangent e x (structuresWithLimit J A k x ξ)) := by
    intro x₀
    set φ := chartAt E x₀
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀ : x₀ ∈ φ.source := mem_chart_source E x₀
    obtain ⟨r, hr, hrs⟩ :=
      nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hx₀))
    set D : E → E →L[ℝ] W := fderiv ℝ (e ∘ φ.symm)
    set C : OnePoint ℕ × E → E →L[ℝ] E :=
      fun a => chartCoeff φ (fun _ => structuresWithLimit J A a.1) ((0, 0), a.2)
    set T : Set (OnePoint ℕ × E × E) := univ ×ˢ (φ.target ×ˢ univ)
    have hT : IsOpen T := isOpen_univ.prod (φ.open_target.prod isOpen_univ)
    set num : OnePoint ℕ × E × E → ℝ := fun a =>
      Ω (φ.symm a.2.1) (D a.2.1 a.2.2) (D a.2.1 (C (a.1, a.2.1) a.2.2))
    set den : OnePoint ℕ × E × E → ℝ := fun a =>
      ‖D a.2.1 a.2.2‖ ^ 2 + ‖D a.2.1 (C (a.1, a.2.1) a.2.2)‖ ^ 2
    have hD : ContinuousOn (fun a : OnePoint ℕ × E × E => D a.2.1) T :=
      ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hφ))).continuousOn_fderiv_of_isOpen φ.open_target
          (by simp)).comp (by fun_prop) fun a ha => ha.2.1
    have hC : ContinuousOn (fun a : OnePoint ℕ × E × E => C (a.1, a.2.1)) T :=
      (continuousOn_chartCoeff_pathFamily hc hJ hφ 0).comp
        (f := fun a : OnePoint ℕ × E × E => (a.1, ((0 : ℝ), a.2.1))) (by fun_prop)
        fun a ha => ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, ha.2.1⟩
    have hv : ContinuousOn (fun a : OnePoint ℕ × E × E => a.2.2) T := by fun_prop
    have hnum : ContinuousOn num T :=
      ((hΩ.comp_continuousOn (φ.continuousOn_symm.comp (by fun_prop) fun a ha => ha.2.1)).clm_apply
        (hD.clm_apply hv)).clm_apply (hD.clm_apply (hC.clm_apply hv))
    have hden : ContinuousOn den T :=
      ((hD.clm_apply hv).norm.pow 2).add ((hD.clm_apply (hC.clm_apply hv)).norm.pow 2)
    have hread : ∀ (k : OnePoint ℕ), ∀ x ∈ φ.source, ∀ ξ : TangentSpace 𝓘(ℝ, E) x,
        num (k, φ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) =
            Ω x (pushTangent e x ξ) (pushTangent e x (structuresWithLimit J A k x ξ)) ∧
          den (k, φ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) = ‖pushTangent e x ξ‖ ^ 2 +
            ‖pushTangent e x (structuresWithLimit J A k x ξ)‖ ^ 2 := fun k x hx ξ => by
      have h1 : D (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ) = pushTangent e x ξ :=
        (pushTangent_eq_fderiv hφ he hx ξ).symm
      have h2 : D (φ x) (C (k, φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ)) =
          pushTangent e x (structuresWithLimit J A k x ξ) :=
        (congrArg (D (φ x)) (chartCoeff_mfderiv hφ _ hx ξ (0, 0))).trans
          (pushTangent_eq_fderiv hφ he hx _).symm
      refine ⟨?_, ?_⟩
      · show Ω (φ.symm (φ x)) (D (φ x) _) (D (φ x) (C (k, φ x) _)) = _
        erw [h1, h2, φ.left_inv hx]
      · show ‖D (φ x) _‖ ^ 2 + ‖D (φ x) (C (k, φ x) _)‖ ^ 2 = _
        erw [h1, h2]
    set K : Set (E × E) := closedBall (φ x₀) r ×ˢ sphere 0 1
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hKT : ∀ (k : OnePoint ℕ), ∀ q ∈ K, (k, q) ∈ T := fun k q hq =>
      ⟨mem_univ _, hrs hq.1, mem_univ _⟩
    have hinfty : ∀ q ∈ K, 0 < num (OnePoint.infty, q) := fun q hq => by
      obtain ⟨ξ, hξ⟩ : ∃ ξ, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm q.1) ξ = q.2 :=
        (mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_surjective (φ.map_target (hrs hq.1)) q.2
      have h := (hread OnePoint.infty _ (φ.map_target (hrs hq.1)) ξ).1
      rw [hξ, φ.right_inv (hrs hq.1)] at h
      rw [h]
      refine hpos _ ξ fun h0 => ne_of_mem_sphere hq.2 one_ne_zero ?_
      rw [← hξ, h0]
      exact map_zero _
    obtain ⟨c, hc0, hcK⟩ : ∃ c > 0, ∀ q ∈ K, c * den (OnePoint.infty, q) <
        num (OnePoint.infty, q) := by
      have hKin : ∀ {f : OnePoint ℕ × E × E → ℝ}, ContinuousOn f T →
          ContinuousOn (fun q => f (OnePoint.infty, q)) K := fun hf =>
        hf.comp (by fun_prop) fun q hq => hKT _ q hq
      obtain ⟨b, hb⟩ := hK.bddAbove_image (hKin hden)
      rcases K.eq_empty_or_nonempty with hKe | hKn
      · exact ⟨1, one_pos, fun q hq => absurd hq (hKe ▸ notMem_empty q)⟩
      obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hKn (hKin hnum)
      refine ⟨num (OnePoint.infty, q₀) / (|b| + 1), div_pos (hinfty _ hq₀) (by positivity),
        fun q hq => ?_⟩
      have hq' : den (OnePoint.infty, q) < |b| + 1 :=
        ((hb (mem_image_of_mem _ hq)).trans (le_abs_self b)).trans_lt (lt_add_one _)
      calc num (OnePoint.infty, q₀) / (|b| + 1) * den (OnePoint.infty, q)
          < num (OnePoint.infty, q₀) / (|b| + 1) * (|b| + 1) :=
            mul_lt_mul_of_pos_left hq' (div_pos (hinfty _ hq₀) (by positivity))
        _ = num (OnePoint.infty, q₀) := by field_simp
        _ ≤ num (OnePoint.infty, q) := hmin hq
    have hev : ∀ᶠ k : OnePoint ℕ in 𝓝 OnePoint.infty, ∀ q ∈ K, c * den (k, q) < num (k, q) :=
      hK.eventually_forall_of_forall_eventually fun q hq =>
        ((hden.continuousAt (hT.mem_nhds (hKT _ q hq))).const_mul c).eventually_lt
          (hnum.continuousAt (hT.mem_nhds (hKT _ q hq))) (hcK q hq)
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x₀) r, (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hx₀, mem_ball_self hr⟩, c, hc0, hev.mono fun k hk x hx ξ => ?_⟩
    set v : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x ξ
    rw [← (hread k x hx.1 ξ).1, ← (hread k x hx.1 ξ).2]
    rcases eq_or_ne v 0 with hv0 | hv0
    · simp only [num, den, v] at hv0 ⊢
      simp [hv0]
    have h := (hk (φ x, ‖v‖⁻¹ • v) ⟨ball_subset_closedBall hx.2, by simp [norm_smul, hv0]⟩).le
    simp only [num, den, map_smul, smul_apply, norm_smul, mul_pow, smul_eq_mul] at h ⊢
    rw [Real.norm_eq_abs, sq_abs] at h
    refine le_of_mul_le_mul_left ?_
      (pow_pos (inv_pos.2 (norm_pos_iff.2 hv0)) 2 : 0 < (‖v‖⁻¹) ^ 2)
    linarith
  choose U hU c hc0 hcU using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, Eventually.of_forall fun k x => ?_⟩
    simpa using ht (mem_univ x)
  refine ⟨t.inf' hne c, (Finset.lt_inf'_iff hne).2 fun x _ => hc0 x,
    ((Filter.eventually_all_finset t).2 fun x₀ _ => hcU x₀).mono fun k hk x ξ => ?_⟩
  obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le _ hx₀) (by positivity)).trans
    (hk x₀ hx₀ x hx ξ)

/-- **The setting.**  A sequence of almost complex structures on a compact manifold that converges
in `C^∞` to an almost complex structure gives, from some index on, a setting for the compactness
of curves without boundary. -/
theorem exists_isCurveSetting_of_tendsto {J : ℕ → EndomorphismField 𝓘(ℝ, E) M}
    {A : EndomorphismField 𝓘(ℝ, E) M} (hJ : ∀ n, IsAlmostComplexPath 𝓘(ℝ, E) fun _ => J n)
    (hA : IsAlmostComplexPath 𝓘(ℝ, E) fun _ => A) (hlim : Tendsto J atTop (𝓝 A)) :
    ∃ (N n : ℕ) (e : M → EuclideanSpace ℝ (Fin n))
      (Ω : M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      IsCurveSetting (∅ : Set M) e Ω (structuresWithLimit (fun k => J (k + N)) A) := by
  obtain ⟨n, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨Ω, hΩ, hΩ0, hpos⟩ := exists_tamingField hA he hinj
  have hcont : ∀ {J : ℕ → EndomorphismField 𝓘(ℝ, E) M}, Tendsto J atTop (𝓝 A) →
      Continuous (constantPaths J A) := fun {J} h => by
    refine (OnePoint.continuous_iff_from_nat _).2 ?_
    exact ((@continuous_induced_dom (EndomorphismField 𝓘(ℝ, E) M) (EndomorphismPath 𝓘(ℝ, E) M)
      (fun F _ => F) (smoothPathTopology 𝓘(ℝ, E))).tendsto A).comp h
  have hac : ∀ {J : ℕ → EndomorphismField 𝓘(ℝ, E) M},
      (∀ n, IsAlmostComplexPath 𝓘(ℝ, E) fun _ => J n) →
      ∀ k, IsAlmostComplexPath 𝓘(ℝ, E) (constantPaths J A k) := fun {J} h k =>
    forall_structuresWithLimit (p := fun F => IsAlmostComplexPath 𝓘(ℝ, E) fun _ => F) h hA k
  obtain ⟨c, hc, hev⟩ := exists_eventually_taming (hcont hlim) (hac hJ) he hΩ hpos
  have hcoe : Tendsto (fun n : ℕ => (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    OnePoint.tendsto_coe_infty.mono_left
      (by rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcoe.eventually hev)
  set J' : ℕ → EndomorphismField 𝓘(ℝ, E) M := fun k => J (k + N)
  have hlim' : Tendsto J' atTop (𝓝 A) := hlim.comp (tendsto_add_atTop_nat N)
  have hP := hcont hlim'
  have hP' := hac (J := J') fun k => hJ (k + N)
  have hvac : ∀ (φ : OpenPartialHomeomorph M E) (L : Submodule ℝ E),
      IsStraightened φ L (∅ : Set M) → ∀ y ∈ φ.target, y ∈ L → False := fun φ L hφ y hy hyL =>
    notMem_empty _ ((hφ.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
  refine ⟨N, n, e, Ω, isCompact_univ,
    ⟨he, hemb, hinj, isClosed_empty, isClosed_empty, by simp,
      fun x hx => absurd hx (notMem_empty x), fun x hx => absurd hx (notMem_empty x),
      fun x hx => absurd hx.1 (notMem_empty x)⟩,
    isStructureFamily_pathFamily hP hP'
      (fun φ L hφ _ y hy hyL => (hvac φ L hφ y hy hyL).elim)
      (fun φ L hφ _ y hy hyL => (hvac φ L hφ y hy hyL).elim), fun x y hy => ?_, hΩ, hΩ0,
    c, hc, fun i x ξ => ?_⟩
  · have h := continuousOn_chartCoeff_pathFamily hP hP' (IsManifold.chart_mem_maximalAtlas x) 0
      (OnePoint.infty, ((0 : ℝ), y)) ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, hy⟩
    refine h.tendsto.comp (f := fun p : ℕ × E => ((p.1 : OnePoint ℕ), ((0 : ℝ), p.2))) ?_
    refine tendsto_nhdsWithin_iff.2
      ⟨(hcoe.comp tendsto_fst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd), ?_⟩
    filter_upwards [(tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 y)).eventually
      ((chartAt E x).open_target.mem_nhds hy)] with p hp
    exact ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, hp⟩
  · cases i with
    | none => exact hev.self_of_nhds x ξ
    | some k => exact hN (k + N) (Nat.le_add_left N k) x ξ

end FloerTheory.GenericPaths
