/-
Extension of complex structures of a four-manifold over cells.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading

/-!
# Extension of complex structures over cells

A complex structure over a closed set of an oriented four-manifold extends over an embedded compact
space with a frame along it as soon as the positive complex structures of `ℝ³ × ℝ` do.

## Main results

* `FurtherNotions.QuadraticCorrection.isAlmostComplexFamilyOn_image`: structures written in a frame.
* `FurtherNotions.QuadraticCorrection.exists_isAlmostComplexFamilyOn_union`: the extension.
-/

open Set Function Topology
open FloerAnalysis FloerAnalysis.LoopSurgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
  {Z : Type*} [TopologicalSpace Z] {f : Z → X}
  {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (f z)} {M : Z → TubeVector →L[ℝ] TubeVector}
  {s : Set Z}

/-- A continuous family of positive structures, written in a frame along an embedding. -/
theorem isAlmostComplexFamilyOn_image (hf : IsEmbedding f) (hA : IsTubeReading oX f A)
    (hM : ContinuousOn M s) (hsq : ∀ z ∈ s, ∀ v, M z (M z v) = -v)
    (hpos : ∀ z ∈ s, IsPositiveTubeMap (M z)) (hJ : ∀ z ∈ s, J (f z) = tubeWrite (A z) (M z)) :
    IsAlmostComplexFamilyOn oX (f '' s) fun _ => J := by
  refine ⟨?_, fun t _ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ q : (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (f '' s)) :
        Set (ℝ × TangentBundle (𝓡∂ 4) X)), q.1.2.1 ∈ range f := fun q =>
      image_subset_range _ _ q.2.2
    let g : (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (f '' s)) :
        Set (ℝ × TangentBundle (𝓡∂ 4) X)) → Z := fun q => hf.toHomeomorph.symm ⟨q.1.2.1, hm q⟩
    have hg : Continuous g := hf.toHomeomorph.symm.continuous.comp
      (((FiberBundle.continuous_proj _ _).comp
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have hfg : ∀ q, f (g q) = q.1.2.1 := fun q =>
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨q.1.2.1, hm q⟩)
    have hgs : ∀ q, g q ∈ s := fun q => by
      obtain ⟨z, hz, hzq⟩ := q.2.2
      rwa [hf.injective ((hfg q).trans hzq.symm)]
    clear_value g
    have he : ∀ (q : (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (f '' s)) :
        Set (ℝ × TangentBundle (𝓡∂ 4) X))) (x : X), x = q.1.2.1 →
        (⟨x, J x (q.1.2.2 : EuclideanSpace ℝ (Fin 4))⟩ : TangentBundle (𝓡∂ 4) X) =
          ⟨q.1.2.1, J q.1.2.1 q.1.2.2⟩ := by
      rintro q _ rfl
      rfl
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h := (hA.comp hg).continuousWithinAt_tubeWrite (M := fun q => M (g q))
      (u := fun q => (q.1.2.2 : EuclideanSpace ℝ (Fin 4))) (s := univ) (z₀ := q)
      (hM.comp_continuous hg hgs).continuousWithinAt
      ((continuous_snd.comp continuous_subtype_val).congr fun q =>
        (Manifold.tangentBundle_mk_eq (𝓡∂ 4) (hfg q) rfl).symm).continuousWithinAt
    refine ((continuousWithinAt_univ _ _).1 h).congr (Filter.Eventually.of_forall fun q => ?_)
    show (⟨f (g q), tubeWrite (A (g q)) (M (g q)) _⟩ : TangentBundle (𝓡∂ 4) X) = _
    rw [← hJ (g q) (hgs q)]
    exact he q _ (hfg q)
  · rintro _ ⟨z, hz, rfl⟩
    have h := hA.tubeWrite_sq z (hsq z hz)
    have h' := (hA.isPositiveTubeMap_iff z h).1 (by
      rw [hA.tubeRead_tubeWrite]
      exact hpos z hz)
    rw [← hJ z hz] at h h'
    exact ⟨h, h'⟩

/-- A structure over the preimage of a set, read in a frame. -/
theorem exists_reading {C : Set X} (hJ : IsAlmostComplexFamilyOn oX C fun _ => J)
    (hA : IsTubeReading oX f A) :
    ContinuousOn (fun z => tubeRead (A z) (J (f z))) (f ⁻¹' C) ∧
      ∀ z ∈ f ⁻¹' C, (∀ v, tubeRead (A z) (J (f z)) (tubeRead (A z) (J (f z)) v) = -v) ∧
        IsPositiveTubeMap (tubeRead (A z) (J (f z))) := by
  have h := fun x hx => hJ.2 0 ⟨le_rfl, zero_le_one⟩ x hx
  refine ⟨hA.continuousOn_tubeRead fun v => ?_, fun z hz =>
    ⟨hA.tubeRead_sq z (h _ hz).1, (hA.isPositiveTubeMap_iff z (h _ hz).1).2 (h _ hz).2⟩⟩
  exact hJ.1.comp (f := fun z => ((0 : ℝ), (⟨f z, A z v⟩ : TangentBundle (𝓡∂ 4) X)))
    (continuous_const.prodMk
      (hA.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    fun z hz => ⟨⟨le_rfl, zero_le_one⟩, hz⟩

/-- Only the values over the set count. -/
theorem isAlmostComplexFamilyOn_congr {C : Set X} (h : IsAlmostComplexFamilyOn oX C fun _ => J)
    {J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} (h' : ∀ x ∈ C, J' x = J x) :
    IsAlmostComplexFamilyOn oX C fun _ => J' := by
  refine ⟨h.1.congr fun q hq => ?_, fun t ht x hx => ?_⟩
  · show (⟨q.2.1, J' q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X) = _
    rw [h' _ hq.2]
  · simpa only [h' x hx] using h.2 t ht x hx

/-- Structures over two parts of a set, both closed in an open set. -/
theorem isAlmostComplexFamilyOn_union {C D V : Set X} (hC : IsClosed C) (hD : IsClosed D)
    (h : IsAlmostComplexFamilyOn oX (C ∩ V) fun _ => J)
    (h' : IsAlmostComplexFamilyOn oX (D ∩ V) fun _ => J) :
    IsAlmostComplexFamilyOn oX ((C ∪ D) ∩ V) fun _ => J := by
  refine ⟨fun p hp => ?_, fun t ht x hx => ?_⟩
  · have key : ∀ {C : Set X}, IsClosed C → IsAlmostComplexFamilyOn oX (C ∩ V) (fun _ => J) →
        ContinuousWithinAt (fun p : ℝ × TangentBundle (𝓡∂ 4) X =>
          (⟨p.2.1, J p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ 4) X))
            (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (C ∩ V))) p := fun {C} hC h => by
      by_cases hpC : p.2.1 ∈ C
      · exact h.1 p ⟨hp.1, hpC, hp.2.2⟩
      · refine continuousWithinAt_of_notMem_closure fun hcl => hpC ?_
        have h1 : IsClosed ((fun p : ℝ × TangentBundle (𝓡∂ 4) X => p.2.1) ⁻¹' C) :=
          hC.preimage ((FiberBundle.continuous_proj _ _).comp continuous_snd)
        exact closure_minimal (fun q hq => hq.2.1) h1 hcl
    refine ((key hC h).union (key hD h')).mono ?_
    rintro q ⟨hq, hq' | hq', hqV⟩
    exacts [Or.inl ⟨hq, hq', hqV⟩, Or.inr ⟨hq, hq', hqV⟩]
  · rcases hx.1 with hx' | hx'
    exacts [h.2 t ht x ⟨hx', hx.2⟩, h'.2 t ht x ⟨hx', hx.2⟩]

/-- **Extension over a cell.**  A complex structure over a closed set extends over an embedded
compact space with a frame off a set `P`, when the positive structures of `ℝ³ × ℝ` extend. -/
theorem exists_isAlmostComplexFamilyOn_union [T2Space X] [CompactSpace Z] {C : Set X}
    (hC : IsClosed C) (hJ : IsAlmostComplexFamilyOn oX C fun _ => J) (hf : Continuous f)
    (hfi : Injective f) (hA : IsTubeReading oX f A)
    {P : Set Z} (hP : Disjoint P (f ⁻¹' C))
    (hext : ∀ γ : Z → TubeVector →L[ℝ] TubeVector, ContinuousOn γ (f ⁻¹' C) →
      (∀ z ∈ f ⁻¹' C, (∀ v, γ z (γ z v) = -v) ∧ IsPositiveTubeMap (γ z)) →
        ∃ Γ : Z → TubeVector →L[ℝ] TubeVector, ContinuousOn Γ Pᶜ ∧
          (∀ z ∉ P, (∀ v, Γ z (Γ z v) = -v) ∧ IsPositiveTubeMap (Γ z)) ∧ EqOn Γ γ (f ⁻¹' C)) :
    ∃ J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX ((C ∪ range f) ∩ (f '' P)ᶜ) (fun _ => J') ∧
        ∀ x ∈ C, J' x = J x := by
  obtain ⟨hγ, hγ'⟩ := exists_reading hJ hA
  obtain ⟨Γ, hΓ, hΓ', hΓγ⟩ := hext _ hγ hγ'
  have he := (hf.isClosedEmbedding hfi).isEmbedding
  let F : Z → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    tubeWrite (A z) (Γ z)
  let J' : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x =>
    extend f F (fun x => (J x : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) x
  have h1 : ∀ z, J' (f z) = tubeWrite (A z) (Γ z) := fun z => hfi.extend_apply F _ z
  have h2 : ∀ x ∈ C, J' x = J x := fun x hx => by
    by_cases h : ∃ z, f z = x
    · obtain ⟨z, rfl⟩ := h
      rw [h1, hΓγ hx, hA.tubeWrite_tubeRead]
    · exact extend_apply' F _ x h
  refine ⟨J', isAlmostComplexFamilyOn_union hC (hf.isClosedEmbedding hfi).isClosed_range ?_ ?_, h2⟩
  · have h3 : C ∩ (f '' P)ᶜ = C := inter_eq_left.2 <| by
      rintro _ hx ⟨z, hz, rfl⟩
      exact disjoint_left.1 hP hz hx
    rw [h3]
    exact isAlmostComplexFamilyOn_congr hJ h2
  · have h3 : range f ∩ (f '' P)ᶜ = f '' Pᶜ := by
      rw [image_compl_eq_range_sdiff_image hfi]
      rfl
    rw [h3]
    exact isAlmostComplexFamilyOn_image he hA hΓ (fun z hz => (hΓ' z hz).1)
      (fun z hz => (hΓ' z hz).2) fun z _ => h1 z

end FurtherNotions.QuadraticCorrection

end
