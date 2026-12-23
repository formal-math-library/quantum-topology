/-
Free pages, seen in the manifold.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreePage

/-!
# Free pages in the manifold

Whether a page is free is seen on the surface and the circles as subsets of the manifold.  So it
does not depend on how they are parametrised.

## Main definitions

* `FurtherProofs.ContactClass.IsFreeOff K F a b z`: there is room on the surface `F` off `K`.

## Main results

* `FurtherProofs.ContactClass.isFreeOff_range_iff`: the same on an embedded surface.
* `FurtherProofs.ContactClass.IsFreeOff.moved`: curves moved off `K` leave the same room.
* `FurtherProofs.ContactClass.hasFreePage_iff`: a page is free when there is room off its closure.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- The rest of an embedded surface is the image of the rest. -/
theorem range_sdiff_eq {M S ι : Type*} {e : S → M} (he : Function.Injective e) (K : Set M)
    (c : ι → Circle → S) : range e \ (K ∪ ⋃₀ range fun i => range (e ∘ c i)) =
      e '' (e ⁻¹' K ∪ ⋃ i, range (c i))ᶜ := by
  have h : ⋃₀ (range fun i => range (e ∘ c i)) = e '' ⋃ i, range (c i) := by
    simp only [sUnion_range, image_iUnion, range_comp]
  rw [h]
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, fun h => hy (h.imp id (mem_image_of_mem _)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_range_self y, fun h => hy (h.imp id he.mem_set_image.1)⟩

variable {M : Type*} [TopologicalSpace M]

/-- Off `K` the surface `F` is connected without the curves `a` and without the curves `b`, each of
which leaves `K`, and the point `z` reaches the edge of `K` off the curves. -/
structure IsFreeOff (K F : Set M) (a b : Set (Set M)) (z : M) : Prop where
  isPreconnected_fst : IsPreconnected (F \ (K ∪ ⋃₀ a))
  isPreconnected_snd : IsPreconnected (F \ (K ∪ ⋃₀ b))
  fst_notSubset : ∀ c ∈ a, ¬c ⊆ K
  snd_notSubset : ∀ c ∈ b, ¬c ⊆ K
  exists_joinedIn : ∃ p ∈ closure (F \ K), JoinedIn ((F ∩ K) \ (⋃₀ a ∪ ⋃₀ b)) z p

/-- **Room off a closed set** is seen on an embedded surface. -/
theorem isFreeOff_range_iff {S ι : Type*} [TopologicalSpace S] {e : S → M}
    (he : Topology.IsEmbedding e) {K : Set M} {a b : ι → Circle → S} {z : S} :
    IsFreeOff K (range e) (range fun i => range (e ∘ a i)) (range fun i => range (e ∘ b i)) (e z) ↔
      IsPreconnected (e ⁻¹' K ∪ ⋃ i, range (a i))ᶜ ∧ IsPreconnected (e ⁻¹' K ∪ ⋃ i, range (b i))ᶜ ∧
      (∀ i, ¬range (a i) ⊆ e ⁻¹' K) ∧ (∀ i, ¬range (b i) ⊆ e ⁻¹' K) ∧
      ∃ p ∈ closure (e ⁻¹' K)ᶜ,
        JoinedIn (e ⁻¹' K \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i))) z p := by
  have hU : (range e ∩ K) \ (⋃₀ (range fun i => range (e ∘ a i)) ∪
      ⋃₀ range fun i => range (e ∘ b i)) =
      e '' (e ⁻¹' K \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i))) := by
    rw [image_sdiff he.injective, image_preimage_eq_range_inter, image_union]
    simp only [sUnion_range, image_iUnion, range_comp]
  have hclo : range e \ K = e '' (e ⁻¹' K)ᶜ := by
    simpa using range_sdiff_eq he.injective K (Empty.elim : Empty → Circle → _)
  have hn : ∀ c : ι → Circle → S, (∀ d ∈ range fun i => range (e ∘ c i), ¬d ⊆ K) ↔
      ∀ i, ¬range (c i) ⊆ e ⁻¹' K := fun c => by
    simp only [forall_mem_range, range_comp, image_subset_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, p, hp, h⟩
    rw [range_sdiff_eq he.injective, he.isInducing.isPreconnected_image] at h1 h2
    rw [hU] at h
    obtain ⟨q, hq, rfl⟩ := h.target_mem
    rw [he.isInducing.joinedIn_image (he.injective.mem_set_image.1 h.source_mem) hq] at h
    refine ⟨h1, h2, (hn a).1 h3, (hn b).1 h4, q, ?_, h⟩
    rw [he.isInducing.closure_eq_preimage_closure_image, ← hclo]
    exact hp
  · rintro ⟨h1, h2, h3, h4, p, hp, h⟩
    refine ⟨?_, ?_, (hn a).2 h3, (hn b).2 h4, e p, ?_, ?_⟩
    · rwa [range_sdiff_eq he.injective, he.isInducing.isPreconnected_image]
    · rwa [range_sdiff_eq he.injective, he.isInducing.isPreconnected_image]
    · rw [hclo]
      exact image_closure_subset_closure_image he.continuous (mem_image_of_mem _ hp)
    · rwa [hU, he.isInducing.joinedIn_image h.source_mem h.target_mem]

/-- A homeomorphism that fixes a set keeps the trace of a curve on it. -/
theorem range_comp_inter_eq {M S : Type*} {e : S → M} {K : Set M} {φ : S ≃ S}
    (hφ : ∀ x, e x ∈ K → φ x = x) (c : Circle → S) :
    range (e ∘ φ ∘ c) ∩ K = range (e ∘ c) ∩ K := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨⟨t, congrArg e (φ.injective (hφ _ ht)).symm⟩, ht⟩
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨⟨t, congrArg e (hφ _ ht)⟩, ht⟩

/-- **Curves moved off a closed set** leave the same room. -/
theorem IsFreeOff.moved {S ι : Type*} [TopologicalSpace S] {e : S → M}
    (he : Topology.IsEmbedding e) {K : Set M} {a b : ι → Circle → S} {z : S}
    (h : IsFreeOff K (range e) (range fun i => range (e ∘ a i)) (range fun i => range (e ∘ b i))
      (e z)) (φ : S ≃ₜ S) (hφ : ∀ x, e x ∈ K → φ x = x) :
    IsFreeOff K (range e) (range fun i => range (e ∘ a i)) (range fun i => range (e ∘ φ ∘ b i))
      (e z) := by
  obtain ⟨h1, h2, h3, h4, p, hp, h5⟩ := (isFreeOff_range_iff he).1 h
  have hC : φ '' (e ⁻¹' K) = e ⁻¹' K := (image_congr hφ).trans (image_id' _)
  refine (isFreeOff_range_iff he (b := fun i => φ ∘ b i)).2
    ⟨h1, ?_, h3, fun i hi => h4 i ?_, p, hp, ?_⟩
  · rw [← hC]
    simp only [range_comp, ← image_iUnion, ← image_union]
    rw [← image_compl_eq φ.bijective]
    exact h2.image _ φ.continuous.continuousOn
  · rintro _ ⟨t, rfl⟩
    have ht : φ (b i t) ∈ e ⁻¹' K := hi ⟨t, rfl⟩
    rwa [φ.injective (hφ _ ht)] at ht
  · refine h5.mono fun x hx => ⟨hx.1, fun hx' => hx.2 (hx'.imp id fun hx' => ?_)⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨i, t, φ.injective (ht.trans (hφ x hx.1).symm)⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*} {D : AnalyticDiagram o} {Q : Set M}
  {G : κ → ℂ → M}

/-- The closure of a page on the surface is seen in the manifold. -/
theorem HasPage.closure_preimage (h : HasPage D Q G) :
    closure (D.inclusion ⁻¹' Q) = D.inclusion ⁻¹' closure Q := by
  rw [D.isDiagram.complexStructure.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset h.subset_range]

/-- **A page is free** when there is room off its closure. -/
theorem hasFreePage_iff : HasFreePage D Q G ↔ HasPage D Q G ∧
    IsFreeOff (closure Q) (range D.inclusion) (range fun i => range (D.inclusion ∘ D.lower i))
      (range fun i => range (D.inclusion ∘ D.upper i)) (D.inclusion D.basepoint) := by
  rw [isFreeOff_range_iff D.isDiagram.complexStructure.isEmbedding]
  constructor
  · rintro ⟨hp, h1, h2, h3, h4, h5⟩
    rw [← hp.closure_preimage]
    exact ⟨hp, h1, h2, h3, h4, h5⟩
  · rintro ⟨hp, h1, h2, h3, h4, h5⟩
    rw [← hp.closure_preimage] at h1 h2 h3 h4 h5
    exact ⟨hp, h1, h2, h3, h4, h5⟩

end FurtherProofs.ContactClass
