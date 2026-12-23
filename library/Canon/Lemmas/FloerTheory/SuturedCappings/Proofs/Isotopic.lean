/-
Isotopic balanced diagrams read on a given capping of one of them.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedIsotopy
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedPartners

/-!
# A capping carried back along an isotopy

An isotopy of balanced diagrams moves the circles within a compact part of the surface.  Every
capping of the second diagram around this part, carried back, caps the first on the same closed
surface, and there the circles of the two are isotopic off the basepoint.  In contrast with
`FarFloer.Based.exists_capped_isotopic`, the capping of the second diagram is given.

## Main results

* `FarFloer.Sutured.exists_capping_related_of_isIsotopy`: the capping carried back.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Based in
/-- **A capping carried back along an isotopy.**  Around a large enough compact set, every capping
of the second of two isotopic admissible diagrams is related to some capping of the first by each
relation that holds for diffeomorphisms, small translates and small fingers of based diagrams. -/
theorem exists_capping_related_of_isIsotopy {R : BasedDiagram → BasedDiagram → Prop}
    (hR : Isotopy.IsMoveRelation R) (htr : Isotopy.IsTranslateInvariant R)
    (hfi : Isotopy.IsFingerInvariant R) {D D' : BalancedDiagram γ} [Nonempty D.Surface]
    (h : BalancedDiagram.IsIsotopy D D') (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    {K : Set D.Surface} (hK : IsCompact K) (hs : 0 < D.size) (hs' : 0 < D'.size) :
    ∃ K₀ : Set D'.Surface, IsCompact K₀ ∧
      ∀ {K₁ : Set D'.Surface} (C' : D'.Capping K₁), K₀ ⊆ C'.map.source →
        ∃ C : D.Capping K, R (cappedDiagram C hs) (cappedDiagram C' hs') := by
  obtain ⟨e, hor, he, hl, hu⟩ := h.exists_smoothCircleIsotopy
  have : Nonempty D'.Surface := ⟨e (Classical.arbitrary _)⟩
  obtain ⟨L₁, hL₁, hlL, -, hL₁i⟩ :=
    Surface.CapOff.exists_isCompact_isSmoothCircleIsotopy_comp.{0} hl
  obtain ⟨L₂, hL₂, huL, -, hL₂i⟩ :=
    Surface.CapOff.exists_isCompact_isSmoothCircleIsotopy_comp.{0} hu
  refine ⟨e '' K ∪ (L₁ ∪ L₂), (hK.image e.continuous).union (hL₁.union hL₂),
    fun {K₁} C' hsrc => ?_⟩
  set L := e '' K ∪ (L₁ ∪ L₂) ∪ ((⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j))
  have hLc : IsCompact L := ((hK.image e.continuous).union (hL₁.union hL₂)).union
    ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
      (D'.isCompact_iUnion_range D'.isCurveFamily_upper))
  have hcap : Surface.CapOff.IsCapOff L C'.map :=
    { C'.isCapOff with
      subset_source := union_subset hsrc (subset_union_right.trans C'.isCapOff.subset_source) }
  obtain ⟨Y, _, _, _, _, _, φ, ι, hdet, hι, hmap, hbase⟩ :=
    Surface.CapOff.exists_transported hcap hLc e.symm
      fun s => FloerAnalysis.BP.det_mfderiv_symm_pos e (fun x => hor x (mem_univ x)) s
  have hback : ∀ x, e x ∈ e '' K ∪ (L₁ ∪ L₂) → x ∈ ι.source := fun x hx => by
    simpa using hι.subset_source (mem_image_of_mem e.symm (Or.inl hx))
  let C : D.Capping K :=
    { Closed := Y
      map := ι
      isCapOff :=
        { hι with
          subset_source := by
            rintro x (hx | hx | hx)
            · exact hback x (Or.inl (mem_image_of_mem e hx))
            all_goals obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
            · exact hback _ (Or.inr (Or.inl (hlL i ⟨u, rfl⟩)))
            · exact hback _ (Or.inr (Or.inr (huL i ⟨u, rfl⟩))) }
      base := φ C'.base
      base_notMem := hbase _ C'.base_notMem }
  refine ⟨C, ?_⟩
  have hcompat : ∀ z ∈ C.map.source, φ.symm (C.map z) = C'.map (e z) := fun z hz => by
    have h2 := (hmap (e z) (by rwa [e.symm_apply_apply])).2
    rw [e.symm_apply_apply] at h2
    show φ.symm (ι z) = C'.map (e z)
    rw [h2, φ.symm_apply_apply]
  set B := cappedDiagram C hs
  set B' := cappedDiagram C' hs'
  set f : C.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed := φ.symm
  have hf : IsOrientationPreservingOn f univ := fun p _ => BP.det_mfderiv_symm_pos φ hdet p
  have hfb : f C.base = C'.base := φ.symm_apply_apply _
  have hw : range B'.w = {C'.base} := by simp [B', cappedDiagram]
  -- the circles of the first diagram on the second closed surface
  have hsz : D.size = D'.size := h.1.symm
  set a : Fin D'.size → Circle → C'.Closed := fun i => f ∘ C.lower (Fin.cast hsz.symm i)
  set c : Fin D'.size → Circle → C'.Closed := fun i => f ∘ C.upper (Fin.cast hsz.symm i)
  have hlf : (fun i => f ∘ C.lower i) = fun i => C'.map ∘ (e ∘ D.lower i) :=
    funext fun i => funext fun u => hcompat _ (C.lower_mem_source i ⟨u, rfl⟩)
  have huf : (fun i => f ∘ C.upper i) = fun i => C'.map ∘ (e ∘ D.upper i) :=
    funext fun i => funext fun u => hcompat _ (C.upper_mem_source i ⟨u, rfl⟩)
  have Hl : IsSmoothCircleIsotopy (range B'.w) B'.lower a := by
    rw [hw]
    refine Isotopy.isSmoothCircleIsotopy_symm_cast (γ := fun i => f ∘ C.lower i) ?_ hsz
    rw [hlf]
    exact hL₁i hcap ((subset_union_left.trans subset_union_right).trans hsrc) _ C'.base_notMem
  have Hu : IsSmoothCircleIsotopy (range B'.w) B'.upper c := by
    rw [hw]
    refine Isotopy.isSmoothCircleIsotopy_symm_cast (γ := fun i => f ∘ C.upper i) ?_ hsz
    rw [huf]
    exact hL₂i hcap ((subset_union_right.trans subset_union_right).trans hsrc) _ C'.base_notMem
  have hdis : ∀ {c : Fin D.size → Circle → C.Closed},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (f ∘ c (Fin.cast hsz.symm i)))
        (range (f ∘ c (Fin.cast hsz.symm j))) := fun {c} hc i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective f.injective (hc fun he => hij (Fin.cast_injective _ he))
  have hfa : Isotopy.IsDiagramFamily B' a := (Isotopy.isDiagramFamily_lower B').move
    (finite_range B'.w).isClosed subset_rfl Hl
    (fun i => (C.lower_isSmoothEmbedding _).diffeomorph_comp f) (hdis C.lower_disjoint)
  have hfc : Isotopy.IsDiagramFamily B' c := (Isotopy.isDiagramFamily_upper B').move
    (finite_range B'.w).isClosed subset_rfl Hu
    (fun i => (C.upper_isSmoothEmbedding _).diffeomorph_comp f) (hdis C.upper_disjoint)
  have hx : CurveFamily.Crosses a c := fun i j =>
    MOV.crosses_comp f (fun i => (C.lower_isSmoothEmbedding i).contMDiff)
      (fun j => (C.upper_isSmoothEmbedding j).contMDiff) C.transverse _ _
  have hset : ∀ {c : Fin D.size → Circle → C.Closed},
      Manifold3.circleSet (fun i => f ∘ c (Fin.cast hsz.symm i)) =
        Manifold3.circleSet fun i => f ∘ c i := fun {c} =>
    (finCongr hsz.symm).surjective.iUnion_comp fun i => range (f ∘ c i)
  have hwf : range (f ∘ B.w) = range B'.w := by
    rw [hw, range_comp]
    simp [B, hfb]
  have hB : B.IsAdmissible := isAdmissible_cappedDiagram C hs hD
  have hB₁ : (Isotopy.withCircles hfa hfc hx).IsAdmissible := by
    intro ψ hψ hpos y hy
    have hp := B.isAdmissible_pushforward f hf hB
    change Manifold3.IsPeriodicDomain univ (Manifold3.circleSet a) (Manifold3.circleSet c)
      (range B'.w) ψ at hψ
    change ∀ z ∈ univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet c), 0 ≤ ψ z at hpos
    change y ∈ univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet c) at hy
    simp only [a, c, hset, ← hwf] at hψ hpos hy
    exact hp ψ hψ hpos y hy
  refine hR.trans (hR.diffeomorphism (P := B) (Q := Isotopy.withCircles hfa hfc hx) f hB hB₁
    ⟨hf, ?_, ?_, ?_⟩) (hR.symm (hR.of_isotopic htr hfi (isAdmissible_cappedDiagram C' hs' hD')
      hfa hfc hx hB₁ Hl Hu))
  · exact ((finCongr hsz.symm).surjective.range_comp fun i => range (f ∘ C.lower i)).symm
  · exact ((finCongr hsz.symm).surjective.range_comp fun i => range (f ∘ C.upper i)).symm
  · exact (range_comp f B.w).symm.trans hwf

end FarFloer.Sutured

end
