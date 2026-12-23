/-
The pages of the front boundary are pages for straight band germs.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.StraightGerms

/-!
# Straight band germs and pages

Straight families of band germs, whose legs leave the balls upwards at all feet but those on the
ceiling, satisfy the conditions on positions at a page under which invariants of isotopy are
computed at the pages.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraightUp V g c`: the family `g` is straight at
  the page of radius `c`, with upward legs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isPageFamily_front`.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g g' : Fin n → ℝ × ℝ → V.region.Front} {c : ℝ}

/-- The points and framings of cores depend only on the bands near the cores. -/
theorem Region.IsFrame.congr_bands {R : Region} {g g' : Fin n → ℝ × ℝ → R.Front}
    {f : Space → Space} {v τ ν : Space} (h : R.IsFrame f g v τ ν)
    (hgg : ∀ i s, g i =ᶠ[𝓝 (s, 0)] g' i) :
    R.IsFrame f g' v τ ν := by
  obtain ⟨i, s, k, hk, hkg, hv⟩ := h
  refine ⟨i, s, k, hk, ?_, hv⟩
  filter_upwards [hkg, hgg i s] with q h1 h2
  rwa [← h2]

namespace OneHandlebody

variable (V g c) in
/-- The family of band germs `g` is straight at the page of radius `c`, and its legs leave the balls
upwards at all feet but those on the ceiling. -/
def IsStraightUp : Prop :=
  V.IsStraight (cutRadius fun _ => c) g ∧ ∀ φ ∈ standardFeet s 0 ∪ V.handles, ∀ e,
    V.legs (cutRadius fun _ => c) g φ e false = ∅

/-- A property of the frames near the spheres of a cut. -/
theorem IsStraightUp.of_isFrame (h : V.IsStraightUp g c) (hg' : IsBandGerm (𝓡 3) g') {δ : ℝ}
    (hδ : 0 < δ) (hgg : ∀ φ ∈ V.region.feet, ∀ e v τ ν, |‖v‖ - cutRadius (fun _ => c) φ e| < δ →
      V.region.IsFrame (φ e) g' v τ ν → V.region.IsFrame (φ e) g v τ ν) :
    V.IsStraightUp g' c := by
  obtain ⟨⟨-, hc, δ', hδ', hr⟩, hl⟩ := h
  refine ⟨⟨hg', hc, min δ δ', lt_min hδ hδ', fun φ hφ e v τ ν hv hf => ?_⟩, fun φ hφ e => ?_⟩
  · exact hr φ hφ e v τ ν (hv.trans_le (min_le_right _ _))
      (hgg φ hφ e v τ ν (hv.trans_le (min_le_left _ _)) hf)
  · refine eq_empty_of_subset_empty (Subset.trans ?_ (hl φ hφ e).subset)
    rintro v ⟨hv, hv', τ, ν, hf⟩
    exact ⟨hv, hv', τ, ν, hgg φ (Or.inl hφ) e v τ ν (by rwa [hv, sub_self, abs_zero]) hf⟩

/-- Isotopies off the page of radius `c` do not move the bands near the spheres of the cut. -/
theorem exists_isFrame_of_comp (hc : c ∈ Ioo (1 / 2 : ℝ) 2) {f : V.region.Front → V.region.Front}
    (hf : IsIsotopyEnd (𝓡 3) (V.region.pages {c})ᶜ f) :
    ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e v τ ν, |‖v‖ - cutRadius (fun _ => c) φ e| < δ →
      V.region.IsFrame (φ e) (fun i => f ∘ g i) v τ ν → V.region.IsFrame (φ e) g v τ ν := by
  obtain ⟨K, hKU, hK, hKf⟩ := hf.exists_isCompact
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ K, x ∉ V.region.pages (Icc (c - η) (c + η)) := by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 <| hK.mem_nhdsSet_prod_of_forall (l := 𝓝[>] 0)
      (s := {p : V.region.Front × ℝ | p.1 ∉ V.region.pages (Icc (c - p.2) (c + p.2))})
      fun x hx => by
        obtain ⟨η, hη, h1, h2, hη'⟩ := Region.exists_notMem_pages hc (hKU hx)
        filter_upwards [prod_mem_prod ((Region.isClosed_pages h1 h2).isOpen_compl.mem_nhds hη')
          (Ioo_mem_nhdsGT hη)] with p ⟨h3, h4⟩ ⟨φ, hφ, v, hv, h5⟩
        exact h3 ⟨φ, hφ, v, ⟨by linarith [hv.1, h4.2], by linarith [hv.2, h4.2]⟩, h5⟩
    filter_upwards [hB] with η hη x hx
    exact hAB (mk_mem_prod (subset_of_mem_nhdsSet hA hx) hη)
  obtain ⟨η, h1, hη⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨δ, h2, hδ⟩ := ((eventually_radius_mem hc (Icc_mem_nhds (sub_lt_self c hη)
    (lt_add_of_pos_right c hη))).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  rintro φ hφ e v τ ν hv ⟨i, s, k, hk, hkg, rfl, hτν⟩
  refine ⟨i, s, k, hk, ?_, rfl, hτν⟩
  have h3 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), |‖k q‖ - cutRadius (fun _ => c) φ e| < δ :=
    ((hk.continuousAt.norm.sub continuousAt_const).abs).eventually_lt_const hv
  filter_upwards [hkg, h3] with q h4 h5
  have h6 : f (g i q) ∉ K := fun h =>
    h1 _ h (Region.mem_pages_of_mem_trace hφ (h2 φ e _ h5) h4)
  rwa [← hf.injective (hKf _ h6)]

/-- **Pages for straight band germs.**  The pages of the front boundary satisfy the conditions under
which invariants of isotopy are computed at the pages. -/
theorem isPageFamily_front (V : OneHandlebody s t) (n : ℕ) :
    IsPageFamily (𝓡 3) (fun c => V.region.pages {c})
      (fun (g : Fin n → ℝ × ℝ → V.region.Front) c => V.IsStraightUp g c) (1 / 2) 2 where
  disjoint c hc c' hc' hne := Region.disjoint_pages (singleton_subset_iff.2 hc)
    (singleton_subset_iff.2 hc') (disjoint_singleton.2 hne)
  exists_nhds := Region.exists_nhds_disjoint_pages
  congr c _ g g' hg _ hgg h := h.of_isFrame hg one_pos fun φ _ e v τ ν _ hf => hf.congr_bands hgg
  comp c hc g f hf h := by
    obtain ⟨δ, hδ, h1⟩ := exists_isFrame_of_comp (g := g) hc hf
    exact h.of_isFrame (hf.isBandGerm h.1.isBandGerm) hδ h1
  exists_straight g hg a b ha hab hb := by
    obtain ⟨c, hc, f, hf, h1, h2⟩ := exists_isStraight V hg ha hab hb
    exact ⟨c, hc, f, hf, h1, h2⟩

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
