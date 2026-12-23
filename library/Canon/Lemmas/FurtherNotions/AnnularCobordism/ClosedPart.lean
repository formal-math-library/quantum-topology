/-
Closed parts of a dotted surface are scalars.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Innermost
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Position

/-!
# Closed parts of a dotted surface

If a dotted surface is compact in a window, then modulo the relations of Bar-Natan it is a multiple
of the surface without this part.  After a diffeomorphism of the window the circles of the closed
part at several levels are cut, which leaves spheres, and these are removed one after the other, an
innermost one first.

## Main results

* `FurtherNotions.AnnularCobordism.cls_mem_span_of_isCompact`
-/

open Set TopologicalSpace Function Filter Topology Module
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- **Removing spheres.**  In a window let the components of a dotted surface be spheres.  Then its
class is a multiple of the class of the surface without them. -/
theorem cls_mem_span_of_spheres {b : ℂ × ℝ → ℂ × ℝ} (hb : IsWindow (slab M) b)
    {W W' : DottedSurface C D} (hc : IsCompact (b ⁻¹' W.carrier))
    (hs : ∀ K ∈ pieces (b ⁻¹' W.carrier), IsClosedSphere K) (hW' : W'.LooksLike b ∅ ∅)
    (hoff : W.AgreeOff b W') : cls k W ∈ Submodule.span k {cls k W'} := by
  have hfin : finrank ℝ (ℂ × ℝ) = 3 := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
  induction hn : (pieces (b ⁻¹' W.carrier)).ncard using Nat.strong_induction_on
    generalizing W with
  | _ n ih =>
    have hT : IsHypersurface (b ⁻¹' W.carrier) :=
      IsHypersurface.preimage (S := W.carrier) W.isSurfaceAt hb.contDiff fun x =>
        (hb.bijective_fderiv x).2
    rcases (b ⁻¹' W.carrier).eq_empty_or_nonempty with h0 | hne
    · -- nothing is left
      have h1 : b ⁻¹' W.dots = ∅ := subset_empty_iff.1
        ((preimage_mono (W.dots_subset.trans inter_subset_left)).trans h0.subset)
      have key : ∀ {A A' : Set (ℂ × ℝ)}, A \ range b = A' \ range b → b ⁻¹' A = ∅ → b ⁻¹' A' = ∅ →
          A = A' := fun {A A'} h h2 h3 => by
        rw [preimage_eq_empty_iff] at h2 h3
        rwa [h2.sdiff_eq_left, h3.sdiff_eq_left] at h
      rw [DottedSurface.ext (key hoff.1 h0 hW'.1) (key hoff.2 h1 hW'.2)]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨K, hK, e, he, heT, heK⟩ := exists_innermost_sphere hT hc hs hne
    have hbe : IsWindow (slab M) (b ∘ e) := hb.precomp he
    obtain ⟨V, hV, hWV⟩ := W.exists_implant hbe heT isClosed_empty (fun _ h => h.elim)
      isCompact_sphere (fun q hq => iff_of_false (notMem_empty q) hq) finite_empty (empty_subset _)
    -- the rest of the surface
    have hVT : b ⁻¹' V.carrier = b ⁻¹' W.carrier \ K := by
      ext q
      by_cases hq : b q ∈ range (b ∘ e)
      · obtain ⟨r, hr⟩ := hq
        obtain rfl : e r = q := hb.injective hr
        exact iff_of_false (fun h => notMem_empty r (hV.1.subset h)) fun h =>
          h.2 (heK ▸ mem_image_of_mem e (heT.subset h.1))
      · have h1 := Set.ext_iff.1 hWV.1 (b q)
        simp only [Set.mem_sdiff, hq, not_false_eq_true, and_true] at h1
        refine h1.symm.trans (and_iff_left fun h => hq ?_).symm
        rw [← heK] at h
        obtain ⟨r, -, rfl⟩ := h
        exact mem_range_self r
    have := hT.locallyConnectedSpace hfin hc.isClosed
    have hZ : IsClosed (b ⁻¹' W.carrier \ K) := isClosed_sdiff_of_mem_pieces hc.isClosed hK
    have hpieces : pieces (b ⁻¹' W.carrier) = {K} ∪ pieces (b ⁻¹' W.carrier \ K) := by
      conv_lhs => rw [← union_sdiff_cancel (subset_of_mem_pieces hK),
        pieces_union (hs K hK).isCompact.isClosed hZ disjoint_sdiff_right]
      rw [pieces_of_isConnected]
      obtain ⟨x, hx, rfl⟩ := hK
      exact isConnected_connectedComponentIn_iff.2 hx
    have hKn : K ∉ pieces (b ⁻¹' W.carrier \ K) := fun h => by
      obtain ⟨x, hx⟩ := nonempty_of_mem_pieces h
      exact (subset_of_mem_pieces h hx).2 hx
    have hrest : cls k V ∈ Submodule.span k {cls k W'} := by
      refine ih _ ?_ (hVT ▸ hc.of_isClosed_subset hZ sdiff_subset) (fun L hL => hs L ?_) ?_ rfl
      · rw [hVT, ← hn, hpieces]
        exact ncard_lt_ncard ⟨subset_union_right, fun h => hKn (h (Or.inl rfl))⟩
          (hpieces ▸ hT.finite_pieces hfin hc)
      · rw [hpieces, ← hVT]
        exact Or.inr hL
      · have h1 := hWV.mono (range_comp_subset_range e b)
        exact ⟨h1.1.symm.trans hoff.1, h1.2.symm.trans hoff.2⟩
    -- the dots on the sphere
    have hfd : ((b ∘ e) ⁻¹' W.dots).Finite := W.finite_dots.preimage hbe.injective.injOn
    have hds : (b ∘ e) ⁻¹' W.dots ⊆ sphere := fun q hq => heT.subset (W.dots_subset hq).1
    rcases lt_trichotomy ((b ∘ e) ⁻¹' W.dots).ncard 1 with h | h | h
    · rw [cls_eq_zero_of_sphere hbe ⟨heT, (ncard_eq_zero hfd).1 (Nat.lt_one_iff.1 h)⟩]
      exact Submodule.zero_mem _
    · obtain ⟨x, hx⟩ := ncard_eq_one.1 h
      rwa [cls_eq_of_dottedSphere hbe ⟨heT, hx⟩ hV hWV]
    · obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_ncard hfd).1 h
      rw [cls_eq_zero_of_joinedIn hp hq (hbe.injective.ne hpq)
        (((joinedIn_sphere (hds hp) (hds hq)).map hbe.contDiff.continuous).mono
          (image_subset_iff.2 heT.superset))]
      exact Submodule.zero_mem _

/-- The components of a tame surface off the levels are spheres. -/
theorem IsTame.isClosedSphere {A : Set ℝ} {η : ℝ} {E T : Set (ℂ × ℝ)} (hT : IsTame A η E T)
    (hE : IsSeparating A η E) (hs : IsHypersurface T) (hA : ∀ x ∈ T, x.2 ∉ A) {K : Set (ℂ × ℝ)}
    (hK : K ∈ pieces T) : IsClosedSphere K := by
  have hfin : finrank ℝ (ℂ × ℝ) = 3 := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
  have hc := hT.isCompact.isClosed
  have := hs.locallyConnectedSpace hfin hc
  refine ⟨hT.isCompact.of_isClosed_subset (isClosed_of_mem_pieces hc hK) (subset_of_mem_pieces hK),
    IsHypersurface.left_of_union (by rwa [union_sdiff_cancel (subset_of_mem_pieces hK)])
      (isClosed_sdiff_of_mem_pieces hc hK) disjoint_sdiff_right, ?_⟩
  obtain ⟨x, hx, rfl⟩ := hK
  rw [connectedComponentIn_eq_image hx]
  exact (hT.isOfType hE hs hA ⟨x, hx⟩).of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage _)

/-- **Closed parts of a dotted surface.**  If in a window a dotted surface is compact, its class is
a multiple of the class of the surface without this part. -/
theorem cls_mem_span_of_isCompact {b : ℂ × ℝ → ℂ × ℝ} (hb : IsWindow (slab M) b)
    {W W' : DottedSurface C D} (hc : IsCompact (b ⁻¹' W.carrier)) (hW' : W'.LooksLike b ∅ ∅)
    (hoff : W.AgreeOff b W') : cls k W ∈ Submodule.span k {cls k W'} := by
  have hsurf : ∀ {b : ℂ × ℝ → ℂ × ℝ}, IsWindow (slab M) b → ∀ V : DottedSurface C D,
      IsHypersurface (b ⁻¹' V.carrier) := fun {b} hb V =>
    IsHypersurface.preimage (S := V.carrier) V.isSurfaceAt hb.contDiff fun x =>
      (hb.bijective_fderiv x).2
  obtain ⟨g, A, η, δ, E, 𝒞, hg, hgs, htame, hsep, hδ, hδη, h𝒞⟩ :=
    exists_position (hsurf hb W) hc (W.finite_dots.preimage hb.injective.injOn)
  have hbg : IsWindow (slab M) (b ∘ g) := hb.precomp hg
  have hr : range (b ∘ g) = range b := hgs.range_comp b
  refine cls_mem_of_isTame _ hbg A hsep.le_sub W (fun V hWV hV hVA => ?_) htame
    (fun a ha => (h𝒞 a ha).1) (fun a ha => (h𝒞 a ha).2.1) (fun a ha => (h𝒞 a ha).2.2.1) hδ hδη
    fun a ha => (h𝒞 a ha).2.2.2
  refine cls_mem_span_of_spheres hbg hV.isCompact
    (fun K hK => hV.isClosedSphere hsep (hsurf hbg V) hVA hK) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [preimage_comp, hW'.1, preimage_empty]
  · rw [preimage_comp, hW'.2, preimage_empty]
  · rw [← hWV.1, hr, hoff.1]
  · rw [← hWV.2, hr, hoff.2]

end FurtherNotions.AnnularCobordism
