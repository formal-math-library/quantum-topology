import Canon.Lemmas.Links2.Proofs.Manifold3.BandExtension
import Canon.Lemmas.Links2.Proofs.Manifold3.PartCollar
import Canon.Manifold3.CutAlong
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamChart

/-!
# The body of a carving is the manifold cut along the surface

A carving `K` of a compact 3-manifold `W` contains a surface with a band, a closed product
neighbourhood. What is left off the open band, `Canon.Carving.body`, is `W` cut along the surface in
the middle of the band, in the official sense of `Manifold3.IsCutAlong`, for all carvings. The
official notion asks for an open product neighbourhood of the surface that contains the band.

## Main results

* `Published2.Links.Manifold3.isCutAlong_body`
-/

open Set Topology

namespace Published2.Links.Manifold3

open Canon TopManifold

variable {W : Type} [TopologicalSpace W]

/-- The surface in the middle of the band of a carving. -/
def core (K : Carving W) : Set W := range fun x : K.surface ↦ K.band (x, ⟨0, by norm_num⟩)

/-- The surface of a carving is the middle of its band. -/
noncomputable def surfaceEquivCore (K : Carving W) : K.surface ≃ₜ core K :=
  (K.isEmbedding_band.comp (isEmbedding_prodMkLeft _)).toHomeomorph

/-- An embedding onto a neighbourhood of a point gives a chart at this point. -/
theorem exists_chart_of_isEmbedding {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {φ : A → Z} (hφ : IsEmbedding φ) {a : A} (h : range φ ∈ 𝓝 (φ a)) :
    ∃ e : OpenPartialHomeomorph Z A, φ a ∈ e.source ∧ e (φ a) = a ∧
      ∀ z ∈ e.source, φ (e z) = z := by
  have : Nonempty A := ⟨a⟩
  have hr : ∀ z ∈ interior (range φ), φ (Function.invFun φ z) = z := fun z hz ↦
    Function.invFun_eq (interior_subset hz : z ∈ range φ)
  refine ⟨{ toFun := Function.invFun φ
            invFun := φ
            source := interior (range φ)
            target := φ ⁻¹' interior (range φ)
            map_source' := fun z hz ↦ by rwa [mem_preimage, hr z hz]
            map_target' := fun _ h ↦ h
            left_inv' := hr
            right_inv' := fun b _ ↦ Function.leftInverse_invFun hφ.injective b
            open_source := isOpen_interior
            open_target := isOpen_interior.preimage hφ.continuous
            continuousOn_toFun := hφ.continuousOn_iff.2 (continuousOn_id.congr hr)
            continuousOn_invFun := hφ.continuous.continuousOn },
    mem_interior_iff_mem_nhds.2 h, Function.leftInverse_invFun hφ.injective a, hr⟩

/-- The sides of the band of a carving, in the boundary of the body. -/
def sides (K : Carving W) : Set (boundary 3 K.body) := {x | x.1.1 ∈ K.bandSides}

/-- The boundary of the body consists of the two colours. -/
theorem mem_paint_iff (K : Carving W) (x : K.body) :
    x.1 ∈ K.paint ↔ x ∈ boundary 3 K.body := by
  rw [boundary_eq_other_of_other K.slabsInBody'.isManifold, ← K.slabsInBody'.boundary_eq]
  exact Subtype.val_injective.mem_set_image

variable [T2Space W] (K : Carving W)

theorem isClosed_sides : IsClosed (sides K) :=
  K.isClosed_bandSides.preimage (continuous_subtype_val.comp continuous_subtype_val)

variable [CompactSpace W]

/-- The sides of the band are flat at their frontier in the boundary of the body. -/
theorem isFlatSideAt_sides (hW : IsTopologicalManifoldWithBoundary 3 W) :
    ∀ x ∈ frontier (sides K), IsFlatSideAt 1 (sides K) x := by
  intro x hx
  have hxs : x.1.1 ∈ K.seam := by
    rw [← K.outer_inter_bandSides]
    refine ⟨?_, (isClosed_sides K).frontier_subset hx⟩
    have hcl : IsClosed {y : boundary 3 K.body | y.1.1 ∈ K.outer} :=
      K.isClosed_outer.preimage (continuous_subtype_val.comp continuous_subtype_val)
    refine hcl.closure_subset_iff.2 (fun y hy ↦ ?_) (frontier_eq_closure_inter_closure.subset hx).2
    exact ((mem_paint_iff K y.1).2 y.2).resolve_right hy
  obtain ⟨φ, hφ, hφ0, hφp, hφn, -, -, hb⟩ := K.exists_seamChart hW hxs
  have hj : IsEmbedding fun y : boundary 3 K.body ↦ y.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hjr : range (fun y : boundary 3 K.body ↦ y.1.1) = K.paint := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨⟨⟨w, K.slabsInBody'.subset hw⟩, (mem_paint_iff K _).1 hw⟩, rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact (mem_paint_iff K y.1).2 y.2
  let ψ : ℂ → boundary 3 K.body := fun z ↦
    ⟨⟨φ z, K.slabsInBody'.subset (hφp ⟨z, rfl⟩)⟩, (mem_paint_iff K _).1 (hφp ⟨z, rfl⟩)⟩
  have hψ : IsEmbedding ψ := hj.of_comp_iff.1 hφ
  have hψ0 : ψ 0 = x := Subtype.ext (Subtype.ext hφ0)
  have hψn : range ψ ∈ 𝓝 (ψ 0) := by
    rw [← hjr, ← hj.map_nhds_eq, Filter.mem_map] at hφn
    rw [hψ0]
    filter_upwards [hφn] with y ⟨z, hz⟩
    exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
  obtain ⟨e, he, he0, hee⟩ := exists_chart_of_isEmbedding hψ hψn
  let T : ℂ ≃ₜ EuclideanSpace ℝ (Fin 1) × ℝ :=
    Complex.equivRealProdCLM.toHomeomorph.trans
      (euclideanLine.symm.prodCongr (Homeomorph.neg ℝ))
  rw [← hψ0]
  refine ⟨e.transHomeomorph T, he, ?_, fun y hy ↦ ?_⟩
  · show -(e (ψ 0)).im = 0
    simp [he0]
  · show 0 ≤ -(e y).im ↔ y.1.1 ∈ K.bandSides
    rw [neg_nonneg, ← hb]
    exact iff_of_eq (congrArg (fun y : boundary 3 K.body ↦ y.1.1 ∈ K.bandSides) (hee y hy))

/-- The band of a carving extends to an open product neighbourhood. -/
theorem exists_extend_band (hW : IsTopologicalManifoldWithBoundary 3 W) :
    ∃ c : K.surface × ℝ → W, IsOpenEmbedding c ∧
      ∀ q : K.surface × Icc (-1 : ℝ) 1, c (q.1, q.2) = K.band q := by
  have : CompactSpace K.body := isCompact_iff_compactSpace.1 K.slabsInBody'.isCompact
  obtain ⟨H, hH, hH0⟩ := exists_part_collar (.ofOther K.slabsInBody'.isManifold)
    (isClosed_sides K) (isFlatSideAt_sides K hW)
  have hmem : ∀ q : K.surface × Bool, K.band (q.1, faceLevel q.2) ∈ K.bandSides := fun q ↦
    ⟨_, abs_faceLevel q.2, rfl⟩
  let s : K.surface × Bool → sides K := fun q ↦
    ⟨⟨⟨K.band (q.1, faceLevel q.2), K.bandSides_subset_body (hmem q)⟩,
      (mem_paint_iff K _).1 (Or.inr (hmem q))⟩, hmem q⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact K.isEmbedding_band.continuous.comp (continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := faceLevel)).comp continuous_snd))
  have hbij : Function.Bijective s := by
    refine ⟨fun q q' h ↦ ?_, fun y ↦ ?_⟩
    · have h' := K.isEmbedding_band.injective (congrArg (fun y : sides K ↦ y.1.1.1) h)
      exact Prod.ext (congrArg Prod.fst h' :) (faceLevel_injective (congrArg Prod.snd h' :))
    · obtain ⟨⟨x, t⟩, ht, h⟩ := y.2
      obtain ⟨b, rfl⟩ := exists_eq_faceLevel ht
      exact ⟨(x, b), Subtype.ext (Subtype.ext (Subtype.ext h))⟩
  let e : K.surface × Bool ≃ₜ sides K :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s hbij) hs
  exact exists_isOpenEmbedding_extend K.isEmbedding_band K.isClosed_body
    (H := H ∘ e.prodCongr (Homeomorph.refl _)) (hH.comp (Homeomorph.isOpenEmbedding _))
    fun x b ↦ congrArg Subtype.val (hH0 (s (x, b)))

/-- What is left off the open band of a carving is the manifold cut along the surface in the middle
of the band. -/
theorem isCutAlong_body (hW : IsTopologicalManifoldWithBoundary 3 W) :
    _root_.Manifold3.IsCutAlong (core K) K.body := by
  obtain ⟨c, hc, h⟩ := exists_extend_band K hW
  have hband : ∀ s ⊆ Icc (-1 : ℝ) 1,
      (c ∘ (surfaceEquivCore K).symm.prodCongr (Homeomorph.refl ℝ)) '' {p | p.2 ∈ s} =
        K.band '' {q | (q.2 : ℝ) ∈ s} := by
    intro s hs
    ext w
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨((surfaceEquivCore K).symm x, ⟨t, hs ht⟩), ht, (h _).symm⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      refine ⟨(surfaceEquivCore K x, t), ht, ?_⟩
      simp [← h]
  refine ⟨c ∘ (surfaceEquivCore K).symm.prodCongr (Homeomorph.refl ℝ),
    hc.comp (Homeomorph.isOpenEmbedding _), fun x ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (surfaceEquivCore K).surjective x
    rw [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.symm_apply_apply]
    exact h (x, ⟨0, by norm_num⟩)
  · rw [hband _ subset_rfl]
    have : {q : K.surface × Icc (-1 : ℝ) 1 | (q.2 : ℝ) ∈ Icc (-1 : ℝ) 1} = univ :=
      eq_univ_of_forall fun q ↦ q.2.2
    rw [this, image_univ]
    exact (isCompact_range K.isEmbedding_band.continuous).isClosed
  · rw [hband _ Ioo_subset_Icc_self, Carving.body]
    simp only [abs_lt, mem_Ioo]

end Published2.Links.Manifold3
