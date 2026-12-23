/-
The volume of a Riemannian manifold in a parametrisation.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The volume in a parametrisation

Let an injective map from a piece of a vector space to a Riemannian manifold carry a basis to
combinations of the vectors of the frame.  Then the absolute value of the determinant of the
coefficients is the density of the volume.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.map_withDensity_abs_det`: the density.
* `FurtherProofs.InstantonKnot.MetricFrame.setIntegral_image`: the integrals.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {n : ℕ} (T : MetricFrame I M n)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] (b : Basis (Fin n) ℝ P) {f : P → M} {s : Set P} {A : P → Matrix (Fin n) (Fin n) ℝ}
  {c : M}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A linear map to a tangent space whose image contains the frame is injective. -/
private theorem injective_of_frame (x : M) (D : E →L[ℝ] E) (h : ∀ i, ∃ w, D w = T.frame i x) :
    Function.Injective D := by
  refine (LinearMap.injective_iff_surjective (f := D.toLinearMap)).2 (LinearMap.range_eq_top.1
    (top_le_iff.1 (((T.isLocalFrameOn_gauge _).generating (T.mem_source_index x)).trans
      (Submodule.span_le.2 ?_))))
  rintro _ ⟨i, rfl⟩
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)

/-- **The volume in a parametrisation.** -/
theorem map_withDensity_abs_det (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, P) I f x) (hinj : InjOn f s)
    (hd : ∀ x ∈ s, ∀ i, mfderiv 𝓘(ℝ, P) I f x (b i) = ∑ j, A x i j • T.frame j (f x))
    (hA : ∀ x ∈ s, (A x).det ≠ 0) (hc : MapsTo f s (chartAt H c).source) :
    Measure.map f ((b.addHaar.restrict s).withDensity fun x => ENNReal.ofReal |(A x).det|) =
      T.volume.restrict (f '' s) := by
  obtain rfl | ⟨x₀, hx₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hE : finrank ℝ E = n := (finrank_eq_card_basis ((T.isLocalFrameOn_gauge
    (T.index (f x₀))).toBasisAt (T.mem_source_index (f x₀)))).trans (Fintype.card_fin n)
  set b' : Basis (Fin n) ℝ E := (finBasis ℝ E).reindex (finCongr hE)
  set L : P ≃L[ℝ] E := (b.equiv b' (Equiv.refl _)).toContinuousLinearEquiv
  have hb' : b'.addHaar = (finBasis ℝ E).addHaar := (finBasis ℝ E).addHaar_reindex (finCongr hE)
  have hLb (i : Fin n) : L (b i) = b' i := b.equiv_apply i b' (Equiv.refl _)
  have hL : Measure.map L b.addHaar = (finBasis ℝ E).addHaar := by
    rw [Basis.map_addHaar, ← hb']
    exact congrArg Basis.addHaar (Basis.eq_of_apply_eq fun j => hLb j)
  have hfc : ContinuousOn f s := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm : AEMeasurable f ((b.addHaar.restrict s).withDensity fun x =>
      ENNReal.ofReal |(A x).det|) :=
    (hfc.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  refine Measure.ext fun t ht => ?_
  set r := s ∩ f ⁻¹' t with hr
  have hrm : MeasurableSet r := by
    have h := hs.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hfc).measurable ht)
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h
  have himage : (f ∘ L.symm) '' (L.symm ⁻¹' r) = t ∩ f '' s := by
    rw [image_comp, image_preimage_eq _ L.symm.surjective, hr, inter_comm s, image_preimage_inter]
  have hfL (x : P) : (f ∘ L.symm) (L x) = f x := congrArg f (L.symm_apply_apply x)
  have hdL {x : P} (hx : x ∈ s) : MDifferentiableAt 𝓘(ℝ, E) I (f ∘ L.symm) (L x) := by
    refine MDifferentiableAt.comp (L x) (I' := 𝓘(ℝ, P)) ?_
      L.symm.differentiableAt.mdifferentiableAt
    rw [L.symm_apply_apply]
    exact hf x hx
  have himm : MeasurableSet ((f ∘ L.symm) '' (L.symm ⁻¹' r)) := by
    rw [image_comp, image_preimage_eq _ L.symm.surjective]
    exact hrm.image_of_continuousOn_injOn (hfc.mono inter_subset_left) (hinj.mono inter_subset_left)
  rw [Measure.map_apply_of_aemeasurable hm ht, withDensity_apply', Measure.restrict_restrict' hs,
    inter_comm, ← hr, Measure.restrict_apply ht, ← himage,
    frameVolume_image_eq_lintegral T.frame c (L.symm.continuous.measurable hrm) himm ?_ ?_ ?_, ← hL]
  · let ψ : P ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
    have h4 : (Measure.map L b.addHaar).restrict (L.symm ⁻¹' r) =
        Measure.map ψ (b.addHaar.restrict r) :=
      (ψ.restrict_map b.addHaar (L.symm ⁻¹' r)).trans
        (congrArg (fun s => Measure.map ψ (b.addHaar.restrict s))
          (L.toEquiv.preimage_symm_preimage _))
    rw [h4, lintegral_map_equiv]
    refine setLIntegral_congr_fun hrm fun x hx => ?_
    have hU : IsUnit (A x).det := isUnit_iff_ne_zero.2 (hA x hx.1)
    have h5 (w : P) : mfderiv 𝓘(ℝ, E) I (f ∘ L.symm) (L x) (L w) = mfderiv 𝓘(ℝ, P) I f x w := by
      have h := mfderiv_comp (I' := 𝓘(ℝ, P)) (L x) (g := f) (f := L.symm) (by
        rw [L.symm_apply_apply]
        exact hf x hx.1) L.symm.differentiableAt.mdifferentiableAt
      rw [h, L.symm_apply_apply, mfderiv_eq_fderiv, L.symm.fderiv]
      exact congrArg (mfderiv 𝓘(ℝ, P) I f x) (L.symm_apply_apply w)
    have h6 (i : Fin n) : mfderiv 𝓘(ℝ, P) I f x (∑ j, (A x)⁻¹ i j • b j) = T.frame i (f x) := by
      refine ((map_sum (mfderiv 𝓘(ℝ, P) I f x : P →L[ℝ] TangentSpace I (f x)) _ _).trans
        (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
          (congrArg ((A x)⁻¹ i j • ·) (hd x hx.1 j)))).trans ?_
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hU,
        Matrix.one_apply]
      simp
    have h9 (i : Fin n) : mfderiv 𝓘(ℝ, E) I (f ∘ L.symm) (L x) (L (∑ j, (A x)⁻¹ i j • b j)) =
        T.frame i (f x) := (h5 _).trans (h6 i)
    have h7 := abs_det_mul_chartDensity_eq (x₀ := c) T.frame (f := f ∘ L.symm) (t := L x)
      (by rw [hfL]; exact hc hx.1) (hdL hx.1) ?_ (fun i => L (∑ j, (A x)⁻¹ i j • b j)) fun i => ?_
    · refine Eq.trans ?_ h7.symm
      have h8 : b'.toMatrix (fun i => L (∑ j, (A x)⁻¹ i j • b j)) = ((A x)⁻¹).transpose := by
        ext i j
        simp [Basis.toMatrix_apply, hLb, Finsupp.single_apply]
      rw [← hb', Measure.addHaar_parallelepiped, Basis.det_apply, h8, Matrix.det_transpose,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
        ← ENNReal.ofReal_inv_of_pos (inv_pos.2 (abs_pos.2 (hA x hx.1))), inv_inv]
    · exact T.injective_of_frame (f x) (mfderiv 𝓘(ℝ, E) I (f ∘ L.symm) (L x)) fun i => ⟨_, h9 i⟩
    · exact (congrArg (fun q => (T.frame i q : E)) (hfL x)).trans (h9 i).symm
  · exact fun y hy z hz h => L.symm.injective (hinj hy.1 hz.1 h)
  · rw [himage]
    rintro _ ⟨-, x, hx, rfl⟩
    exact hc hx
  · intro y hy
    have h := hdL (x := L.symm y) hy.1
    rwa [L.apply_symm_apply] at h

/-- **Integrals in a parametrisation.** -/
theorem setIntegral_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, P) I f x) (hinj : InjOn f s)
    (hd : ∀ x ∈ s, ∀ i, mfderiv 𝓘(ℝ, P) I f x (b i) = ∑ j, A x i j • T.frame j (f x))
    (hA : ∀ x ∈ s, (A x).det ≠ 0) (hc : MapsTo f s (chartAt H c).source)
    (hm : AEMeasurable (fun x => (A x).det) (b.addHaar.restrict s)) {g : M → V}
    (hg : AEStronglyMeasurable g (T.volume.restrict (f '' s))) :
    ∫ x in f '' s, g x ∂T.volume = ∫ x in s, |(A x).det| • g (f x) ∂b.addHaar := by
  have hfc : ContinuousOn f s := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm' : AEMeasurable (fun x => |(A x).det|) (b.addHaar.restrict s) :=
    continuous_abs.measurable.comp_aemeasurable hm
  have h := T.map_withDensity_abs_det b hs hf hinj hd hA hc
  rw [← h] at hg ⊢
  rw [integral_map ((hfc.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)) hg,
    integral_withDensity_eq_integral_toReal_smul₀ hm'.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]

end FurtherProofs.InstantonKnot.MetricFrame
