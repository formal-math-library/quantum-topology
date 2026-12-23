/-
Connected complements on the double of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CurveComplement

/-!
# Complements on the double of a page

A surface that consists of two pages with a common boundary, one the image of the other, is folded
onto the second page.  If curves that consist of arcs of the first page and their images do not
disconnect the surface, they do not disconnect the second page.  So a part `C` of the first page
does not disconnect the surface together with the curves, if the rest of the first page reaches the
boundary and every point of an arc off `C` does so along the arc.

## Main results

* `FurtherProofs.ContactClass.isConnected_diff_of_fold`: the second page off the curves.
* `FurtherProofs.ContactClass.isPreconnected_compl_of_fold`: the surface off `C` and the curves.
-/

open Set Function Filter Topology HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]

/-- The homeomorphism `K` *doubles the page* `E` to the page `E'`: these are closed, `K` carries
one to the other, and it fixes their common part. -/
structure IsDoubling (E E' : Set M) (K : M ≃ₜ M) : Prop where
  isClosed : IsClosed E
  isClosed' : IsClosed E'
  image_eq : K '' E = E'
  apply_eq : ∀ x ∈ E ∩ E', K x = x

variable {E E' : Set M} {K : M ≃ₜ M}

/-- Only the common part of the two pages goes there. -/
theorem IsDoubling.mem_of_apply_mem (h : IsDoubling E E' K) {x : M} (hx : K x ∈ E ∩ E') :
    x ∈ E ∩ E' := by
  rwa [← K.injective (h.apply_eq _ hx)]

/-- **The second page off the curves.**  If arcs of the first page with their images do not
disconnect the surface, they do not disconnect the second page. -/
theorem isConnected_diff_of_fold (h : IsDoubling E E' K) {A : Set M} (hA : A ⊆ E)
    (hconn : IsConnected ((E ∪ E') \ (A ∪ K '' A))) : IsConnected (E' \ (A ∪ K '' A)) := by
  classical
  let r : M → M := fun x => if x ∈ E' then x else K x
  have hr : ContinuousOn r (E ∪ E') := by
    refine ContinuousOn.union_of_isClosed (K.continuous.continuousOn.congr fun x hx => ?_)
      (continuousOn_id.congr fun x hx => if_pos hx) h.isClosed h.isClosed'
    by_cases hx' : x ∈ E'
    · exact (if_pos hx').trans (h.apply_eq x ⟨hx, hx'⟩).symm
    · exact if_neg hx'
  convert hconn.image r (hr.mono sdiff_subset) using 1
  refine Subset.antisymm (fun x hx => ⟨x, ⟨Or.inr hx.1, hx.2⟩, if_pos hx.1⟩) ?_
  rintro _ ⟨x, ⟨hx, hxA⟩, rfl⟩
  by_cases hx' : x ∈ E'
  · rw [show r x = x from if_pos hx']
    exact ⟨hx', hxA⟩
  · rw [show r x = K x from if_neg hx']
    have hKx : K x ∈ E' := h.image_eq.le (mem_image_of_mem K (hx.resolve_right hx'))
    refine ⟨hKx, ?_⟩
    rintro (h1 | ⟨y, hy, hyx⟩)
    · exact hx' (h.mem_of_apply_mem ⟨hA h1, hKx⟩).2
    · exact hxA (Or.inl (K.injective hyx ▸ hy))

variable [ChartedSpace ℂ S] [RiemannSurface S] [ConnectedSpace S] {d : ℕ}

/-- **The surface off a part of the first page and the curves.** -/
theorem isPreconnected_compl_of_fold (h : IsDoubling E E' K) {ι : S → M} (hι : IsEmbedding ι)
    (hr : range ι = E ∪ E') {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hconn : IsConnected (⋃ i, range (c i))ᶜ) {f : Fin d → ℝ → M}
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 1)) (hfE : ∀ i, f i '' Icc 0 1 ⊆ E)
    (hf0 : ∀ i, f i 0 ∈ E') (hf1 : ∀ i, f i 1 ∈ E') (hf2 : ∀ i, f i (1 / 2) ∉ E')
    (hfc : ∀ i, range (ι ∘ c i) = f i '' Icc 0 1 ∪ K '' (f i '' Icc 0 1)) {C : Set M}
    (hC : IsClosed C) (hCE : C ⊆ E \ E')
    (hreach : ∀ x ∈ E \ C, ∃ T ⊆ E \ C, IsPreconnected T ∧ x ∈ T ∧ (T ∩ E').Nonempty)
    (hfC : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, f i s ∉ C →
      (∀ t ∈ Icc 0 s, f i t ∉ C) ∨ ∀ t ∈ Icc s 1, f i t ∉ C) :
    IsPreconnected (ι ⁻¹' C ∪ ⋃ i, range (c i))ᶜ := by
  have himg : ∀ s : Set S, ι '' sᶜ = (E ∪ E') \ ι '' s := fun s => by
    rw [← hr, image_compl_eq_range_sdiff_image hι.injective]
  have hE'C : Disjoint E' C := disjoint_left.2 fun x hx hxC => (hCE hxC).2 hx
  set A := ⋃ i, f i '' Icc 0 1
  have hAE : A ⊆ E := iUnion_subset hfE
  have hU : ι '' ⋃ i, range (c i) = A ∪ K '' A := by
    simp only [image_iUnion, ← range_comp, hfc, A, iUnion_union_distrib]
  have hKA : ∀ i, K '' (f i '' Icc 0 1) ⊆ E' := fun i => by
    rw [← h.image_eq]
    exact image_mono (hfE i)
  -- the second page off the curves
  have hY := isConnected_diff_of_fold h hAE (by
    rw [← hU, ← himg]
    exact hconn.image ι hι.continuous.continuousOn)
  have hYr : ι '' (ι ⁻¹' (E' \ (A ∪ K '' A))) = E' \ (A ∪ K '' A) :=
    image_preimage_eq_of_subset fun x hx => hr.ge (Or.inr hx.1)
  have hE' : IsConnected E' := by
    simpa using isConnected_diff_of_fold h (empty_subset E) (by
      simpa [← hr] using isConnected_range hι.continuous)
  have hCr : ι '' (ι ⁻¹' C) = C :=
    image_preimage_eq_of_subset fun x hx => hr.ge (Or.inl (hCE hx).1)
  refine isPreconnected_compl_union_curves hc (hC.preimage hι.continuous) ?_
    (Y := ι ⁻¹' (E' \ (A ∪ K '' A))) ?_ ?_ ?_ (fun i => ?_) fun i => ?_
  · rw [← hι.isInducing.isPreconnected_image, himg, hCr]
    obtain ⟨x₀, hx₀⟩ := hE'.nonempty
    have hsub : E' ⊆ (E ∪ E') \ C := fun x hx => ⟨Or.inr hx, disjoint_left.1 hE'C hx⟩
    refine isPreconnected_of_forall x₀ fun x hx => ?_
    by_cases hx' : x ∈ E'
    · exact ⟨E', hsub, hx₀, hx', hE'.isPreconnected⟩
    · obtain ⟨T, hT, hTc, hxT, y, hyT, hy⟩ := hreach x ⟨hx.1.resolve_right hx', hx.2⟩
      exact ⟨T ∪ E', union_subset (hT.trans (sdiff_subset_sdiff_left subset_union_left)) hsub,
        Or.inr hx₀, Or.inl hxT, hTc.union y hyT hy hE'.isPreconnected⟩
  · rw [← hι.isInducing.isPreconnected_image, hYr]
    exact hY.isPreconnected
  · exact (hYr ▸ hY.nonempty).of_image
  · rintro x ⟨hx, hx'⟩ (h1 | h1)
    · exact disjoint_left.1 hE'C hx h1
    · exact hx' (hU.le (mem_image_of_mem ι h1))
  · have hi : ι '' (range (c i) \ ι ⁻¹' C) =
        (f i '' Icc 0 1 ∪ K '' (f i '' Icc 0 1)) \ C := by
      rw [image_sdiff hι.injective, hCr, ← range_comp, hfc]
    rw [← hι.isInducing.isPreconnected_image, hi]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hfix : ∀ s ∈ Icc (0 : ℝ) 1, f i s ∈ E' → f i s ∈ K '' (f i '' Icc 0 1) := fun s hs hs' =>
      ⟨f i s, mem_image_of_mem _ hs, h.apply_eq _ ⟨hfE i (mem_image_of_mem _ hs), hs'⟩⟩
    have hKc : IsPreconnected (K '' (f i '' Icc 0 1)) :=
      (isPreconnected_Icc.image _ (hf i)).image K K.continuous.continuousOn
    have hsub : K '' (f i '' Icc 0 1) ⊆ (f i '' Icc 0 1 ∪ K '' (f i '' Icc 0 1)) \ C :=
      fun x hx => ⟨Or.inr hx, disjoint_left.1 hE'C (hKA i hx)⟩
    refine isPreconnected_of_forall (f i 0) fun x hx => ?_
    rcases hx.1 with ⟨s, hs, rfl⟩ | hxK
    · have key : ∀ I ⊆ Icc (0 : ℝ) 1, IsPreconnected I → s ∈ I → (∀ t ∈ I, f i t ∉ C) →
          ∀ t ∈ I, f i t ∈ E' → ∃ t ⊆ (f i '' Icc 0 1 ∪ K '' (f i '' Icc 0 1)) \ C,
            f i 0 ∈ t ∧ f i s ∈ t ∧ IsPreconnected t := fun I hI hIc hsI hIC t ht htE =>
        ⟨f i '' I ∪ K '' (f i '' Icc 0 1), union_subset (by
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨Or.inl (mem_image_of_mem _ (hI ht)), hIC t ht⟩) hsub, Or.inr (hfix 0 h0 (hf0 i)),
          Or.inl (mem_image_of_mem _ hsI), (hIc.image _ ((hf i).mono hI)).union (f i t)
            (mem_image_of_mem _ ht) (hfix t (hI ht) htE) hKc⟩
      rcases hfC i s hs hx.2 with h2 | h2
      · exact key (Icc 0 s) (Icc_subset_Icc_right hs.2) isPreconnected_Icc ⟨hs.1, le_rfl⟩ h2 0
          ⟨le_rfl, hs.1⟩ (hf0 i)
      · exact key (Icc s 1) (Icc_subset_Icc_left hs.1) isPreconnected_Icc ⟨le_rfl, hs.2⟩ h2 1
          ⟨hs.2, le_rfl⟩ (hf1 i)
    · exact ⟨_, hsub, hfix 0 h0 (hf0 i), hxK, hKc⟩
  · have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hK2 : K (f i (1 / 2)) ∈ K '' (f i '' Icc 0 1) :=
      mem_image_of_mem K (mem_image_of_mem _ hhalf)
    have hKE : K (f i (1 / 2)) ∉ E := fun hE =>
      hf2 i (h.mem_of_apply_mem ⟨hE, hKA i hK2⟩).2
    obtain ⟨u, hu⟩ := (hfc i).ge (Or.inr hK2)
    refine ⟨c i u, ⟨mem_range_self u, fun hC' => ?_⟩, ?_⟩
    · rw [mem_preimage, show ι (c i u) = _ from hu] at hC'
      exact hKE (hCE hC').1
    · have hE : ι (c i u) ∈ Eᶜ := by
        rw [show ι (c i u) = _ from hu]
        exact hKE
      filter_upwards [hι.continuous.continuousAt.eventually_mem
        (h.isClosed.isOpen_compl.mem_nhds hE)] with y hy hyc
      refine ⟨(hr.le (mem_range_self y)).resolve_left hy, fun h3 => hyc ?_⟩
      rw [← hU] at h3
      exact hι.injective.mem_set_image.1 h3

end FurtherProofs.ContactClass
