/-
Outer groups carried along diffeomorphisms of balanced diagrams.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.PairBridge
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.BoundaryFixed
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.Diffeomorphism.DiagramMap

/-!
# Diffeomorphic diagrams carry the outer groups

An orientation preserving diffeomorphism of the surfaces that carries the circles of a balanced
diagram onto those of another carries every capping over.  When it also keeps the outer
generators, the capped diagrams have selected partners for them.  For diffeomorphic diagrams
crossings that correspond have one class as soon as classes depend on the curves only, so the
outer groups pass in both directions.

## Main results

* `FarFloer.Sutured.carriesOuterGroups_of_surfaceDiffeomorph`: carried along a diffeomorphism of
  the surfaces.
* `FarFloer.Sutured.carriesOuterGroups_of_areDiffeomorphic`: diffeomorphic diagrams.
-/

open Set Function HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram isAdmissible_cappedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D D' : BalancedDiagram γ}

/-- **Outer groups are carried along a diffeomorphism of the surfaces** that carries circles to
circles and keeps the outer generators. -/
theorem carriesOuterGroups_of_surfaceDiffeomorph (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (hdet : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det)
    (hl : e '' circleSet D.lower = circleSet D'.lower)
    (hu : e '' circleSet D.upper = circleSet D'.upper)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hclass : ∀ (x : D.Generator) (y : D'.Generator) (p : Fin D.size → D.Surface)
      (q : Fin D'.size → D'.Surface), SymmetricProductSpace.mk p = (x : D.SymProduct) →
        SymmetricProductSpace.mk q = (y : D'.SymProduct) → range (e ∘ p) = range q →
          (x ∈ outerGenerators S D ↔ y ∈ outerGenerators S D')) :
    CarriesOuterGroups S D D' := by
  intro _ _ h h' K hK
  refine ⟨e '' K, hK.image e.continuous, fun {L'} C' hL' hsub => ?_⟩
  have : T2Space D'.Surface := D'.t2Space_surface
  obtain ⟨Y, _, _, _, _, _, f, ι, hfdet, hι, hmap, hbase⟩ :=
    Surface.CapOff.exists_transported C'.isCapOff
      (hL'.union ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
        (D'.isCompact_iUnion_range D'.isCurveFamily_upper))) e.symm
      (BP.det_mfderiv_symm_pos e hdet)
  have hback : ∀ {A : Set D.Surface}, e '' A ⊆
      L' ∪ ((⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j)) → A ⊆ ι.source := fun hA x hx =>
    hι.subset_source ⟨e x, hA (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  let C : D.Capping K :=
    { Closed := Y
      map := ι
      isCapOff :=
        ⟨union_subset (hback (hsub.trans subset_union_left))
            (union_subset (hback (hl.subset.trans (subset_union_left.trans subset_union_right)))
              (hback (hu.subset.trans (subset_union_right.trans subset_union_right)))),
          hι.isCompact_closure, hι.mdifferentiableOn, hι.mdifferentiableOn_symm,
          hι.isConnected_compl, hι.interior_compl_nonempty⟩
      base := f C'.base
      base_notMem := hbase _ C'.base_notMem }
  have hpt : ∀ x ∈ C.map.source, e x ∈ C'.map.source ∧ C.map x = f (C'.map (e x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hmap (e x) (by rwa [e.symm_apply_apply])
    rw [e.symm_apply_apply] at h2
    exact ⟨h1, h2⟩
  have hset : ∀ {c : Fin D.size → Circle → D.Surface} {c' : Fin D'.size → Circle → D'.Surface},
      (∀ i, range (c i) ⊆ C.map.source) → e '' circleSet c = circleSet c' →
      circleSet (fun i => C.map ∘ c i) = f '' circleSet fun i => C'.map ∘ c' i := by
    intro c c' hc h
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← h, image_image, image_image]
    exact image_congr fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hpt x (hc i hi)).2
  have hf : (cappedDiagram C' h').IsPointedDiffeomorphism (cappedDiagram C h) f :=
    ⟨fun x _ => hfdet x,
      Nodes.range_range_comp_eq_of_circleSet_eq f.toHomeomorph C'.lower_isSmoothEmbedding
        C.lower_isSmoothEmbedding C'.lower_disjoint C.lower_disjoint (hset C.lower_mem_source hl),
      Nodes.range_range_comp_eq_of_circleSet_eq f.toHomeomorph C'.upper_isSmoothEmbedding
        C.upper_isSmoothEmbedding C'.upper_disjoint C.upper_disjoint (hset C.upper_mem_source hu),
      by
        show f '' range ![C'.base] = range ![f C'.base]
        simp⟩
  refine ⟨C, hasSelectedPartners_of_isPointedDiffeomorphism f
    (isAdmissible_cappedDiagram C' h' hD') (isAdmissible_cappedDiagram C h hD) hf
      (isClassClosed_cappedOuter C' h')
    (isClassClosed_cappedOuter C h) fun u v huv => ?_⟩
  obtain ⟨y, rfl⟩ := C'.generatorEquiv.surjective u
  obtain ⟨x, rfl⟩ := C.generatorEquiv.surjective v
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (x : D.SymProduct)
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (y : D'.SymProduct)
  obtain ⟨σ, -, hσ, -⟩ := D.exists_perm_mem_circles hp
  obtain ⟨σ', -, hσ', -⟩ := D'.exists_perm_mem_circles hq
  refine (C'.generatorEquiv.injective.mem_set_image).trans
    ((hclass x y p q hp hq ?_).symm.trans C.generatorEquiv.injective.mem_set_image.symm)
  have hps : ∀ k, p k ∈ C.map.source := fun k => C.lower_mem_source _ (hσ k)
  have hqs : range q ⊆ C'.map.source :=
    range_subset_iff.2 fun k => C'.lower_mem_source _ (hσ' k)
  rw [BalancedDiagram.Capping.coe_generatorEquiv, BalancedDiagram.Capping.coe_generatorEquiv,
    ← hp, ← hq] at huv
  change (SymmetricProductSpace.points (SymmetricProductSpace.mk p)).map C.map =
    ((SymmetricProductSpace.points (SymmetricProductSpace.mk q)).map C'.map).map f at huv
  have himg : C'.map '' range (e ∘ p) = C'.map '' range q := by
    refine (show Injective (f : C'.Closed → Y) from f.injective).image_injective ?_
    rw [← range_comp, ← range_comp, ← range_comp, ← range_comp]
    ext z
    have h1 := (iff_of_eq (congrArg (z ∈ ·) huv))
    simp only [Multiset.mem_map, SymmetricProductSpace.mem_points_mk, exists_exists_eq_and] at h1
    exact (exists_congr fun k => by rw [(hpt _ (hps k)).2]; rfl).symm.trans h1
  exact (C'.map.injOn.image_eq_image_iff (range_subset_iff.2 fun k => (hpt _ (hps k)).1) hqs).1
    himg

/-- **Diffeomorphic diagrams carry the outer groups** in both directions, when classes of
crossings depend on the curves only. -/
theorem carriesOuterGroups_of_areDiffeomorphic
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (S : DecomposingSurface γ) (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hdiff : D.AreDiffeomorphic D') :
    CarriesOuterGroups S D D' ∧ CarriesOuterGroups S D' D := by
  obtain ⟨H, hH, h0, hpres, hS, hsize, σ, τ, hc⟩ := hdiff
  obtain ⟨e, he⟩ := BalancedDiagram.exists_surfaceDiffeomorph D D' (H 1) hS
  have hdet := BalancedDiagram.det_mfderiv_pos_of_maps_diagram (H 1)
    (BalancedDiagram.preserves_of_diagram_isotopy H hH h0 1) (hpres 1).2.1 (hpres 1).2.2 e he
  have hH1 : ∀ A : Set D.Surface, H 1 '' (D.inclusion '' A) = D'.inclusion '' (e '' A) := by
    intro A
    rw [image_image, image_image]
    exact image_congr fun z _ => (he z).symm
  have hcirc : ∀ {c : Fin D.size → Circle → D.Surface} {c' : Fin D'.size → Circle → D'.Surface}
      (π : Fin D.size ≃ Fin D.size),
      (∀ i, H 1 '' range (D.inclusion ∘ c i) =
        range (D'.inclusion ∘ c' (Fin.cast hsize.symm (π i)))) →
      e '' circleSet c = circleSet c' := by
    intro c c' π hπ
    rw [circleSet, circleSet, image_iUnion,
      ← (π.trans (finCongr hsize.symm)).surjective.iUnion_comp fun i => range (c' i)]
    refine iUnion_congr fun i => D'.isEmbedding.injective.image_injective ?_
    rw [← hH1, ← range_comp D.inclusion, hπ, range_comp]
    rfl
  have hl : e '' circleSet D.lower = circleSet D'.lower := hcirc σ fun i => (hc i).1
  have hu : e '' circleSet D.upper = circleSet D'.upper := hcirc τ fun i => (hc i).2
  have hclass : ∀ (x : D.Generator) (y : D'.Generator) (p : Fin D.size → D.Surface)
      (q : Fin D'.size → D'.Surface), SymmetricProductSpace.mk p = (x : D.SymProduct) →
        SymmetricProductSpace.mk q = (y : D'.SymProduct) → range (e ∘ p) = range q →
          (x ∈ outerGenerators S D ↔ y ∈ outerGenerators S D') := by
    intro x y p q hp hq hpq
    obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
    obtain ⟨y', q', hq', hrange, hs'⟩ := hasClassAt_image (fun _ _ hR _ _ => hfield hR) H hH h0
      (fun t i => (hpres t).2.2 i) hS hsize σ τ hc
      (⟨x, p, hp, rfl, hs⟩ : D.HasClassAt (range (D.inclusion ∘ p)) s)
    obtain ⟨-, -, -, -, hinj⟩ := D'.exists_perm_mem_circles hq
    obtain ⟨-, -, -, -, hinj'⟩ := D'.exists_perm_mem_circles hq'
    rw [range_comp D.inclusion, hH1, ← range_comp e, hpq, range_comp] at hrange
    obtain rfl : y' = y := Subtype.ext (hq'.symm.trans
      ((SmallIsotopy.mk_eq_mk_of_range_eq hinj' hinj
        (D'.isEmbedding.injective.image_injective hrange)).trans hq))
    exact mem_outerGenerators_congr hs hs'
  refine ⟨carriesOuterGroups_of_surfaceDiffeomorph e hdet hl hu hD hD' hclass,
    carriesOuterGroups_of_surfaceDiffeomorph e.symm (BP.det_mfderiv_symm_pos e hdet) ?_ ?_ hD' hD
      fun y x q p hq hp hqp => (hclass x y p q hp hq ?_).symm⟩
  · rw [← hl, image_image]
    simp
  · rw [← hu, image_image]
    simp
  · rw [range_comp, ← hqp, range_comp, image_image]
    simp

end FarFloer.Sutured

end
