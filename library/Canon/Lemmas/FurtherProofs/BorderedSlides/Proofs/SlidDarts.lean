/-
The curves through the darts after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidRegions

/-!
# The curves through the darts after a slide

A dart after a slide is an old dart or one on the parallel to the circle slid over, next to an old
dart.  It lies on the α-curve of that dart, and on the β-curve of the old dart or on the slid
circle.

## Main results

* `FurtherProofs.BorderedSlides.slideEquiv_alpha`, `slideEquiv_beta`: the curves at a dart.
* `FurtherProofs.BorderedSlides.slideEquiv_parity`: the parity of a dart.
* `FurtherProofs.BorderedSlides.slidFrameIso`: the map after the slide.
-/

open Set Function
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} [T2Space S] {site : H.SlideSite o} {F : H.CurveFrame o}
  {t e : H.Dart} (hte : site.AreEnds F t e) 
  (h : (bare F.toSquareMap).CanSlide t e)
include h

/-- **The α-curve at a dart after a slide** is that of the old dart next to it. -/
theorem slideEquiv_alpha (X : F.toSquareMap.SlideDart t e) :
    ((site.slidFrame F).sideOf true (site.slideEquiv hte X)).1 =
      (F.sideOf true (X.elim id fun x => x.1.1)).1 := by
  have hold : ∀ x : H.Dart, ((site.slidFrame F).sideOf true (site.slideEquiv hte (.inl x))).1 =
      (F.sideOf true x).1 := fun x => by
    obtain ⟨i, u, σ, v, hx⟩ := F.exists_dartAt true x
    exact (congrArg Prod.fst (site.oldDart_dartAt_true hx).sideOf_eq).trans
      (congrArg Prod.fst hx.sideOf_eq).symm
  have hstrip : ∀ x : F.toSquareMap.side e,
      ((site.slidFrame F).sideOf true (site.slideEquiv hte (.inr (x, true)))).1 =
        (F.sideOf true x.1).1 := fun ⟨x, hx⟩ => by
    have := CurveFrame.sideOf_edgeStep (F := site.slidFrame F) true (site.oldDart F x)
    rw [site.edgeStep_true_oldDart_of_isBelow hte.hasFootBands
      ((SlideSite.mem_side_iff hte).1 hx)] at this
    exact (congrArg Prod.fst this).trans (hold x)
  rcases X with x | ⟨x, _ | _⟩
  · exact hold x
  · have := slideEquiv_fB hte h (.inr (x, true))
    refine (congrArg (fun y => ((site.slidFrame F).sideOf true y).1) this).trans ?_
    exact (congrArg Prod.fst (CurveFrame.sideOf_flipDart true _)).trans (hstrip x)
  · exact hstrip x

omit h in
/-- **The β-curve at a dart after a slide** is that of an old dart or the slid circle. -/
theorem slideEquiv_beta (X : F.toSquareMap.SlideDart t e) :
    ((site.slidFrame F).sideOf false (site.slideEquiv hte X)).1 =
      X.elim (fun x => (F.sideOf false x).1) fun _ => site.src := by
  have hf := hte.hasFootBands
  have htop : ∀ (x : H.Dart) (hx : (F.sideOf false x).1 = site.over),
      ((site.slidFrame F).sideOf false (site.topDart hf x hx)).1 = site.src := fun x hx => by
    obtain ⟨u, σ, v, hu, hxu⟩ := site.exists_dartAt_foot hf (b := true) hx
    exact congrArg Prod.fst (site.topDart_dartAt hf hx hu hxu).sideOf_eq
  rcases X with x | ⟨x, _ | _⟩
  · by_cases hl : (F.sideOf false x).1 = site.src
    · obtain ⟨u, σ, v, hu, hx⟩ := site.exists_dartAt_foot hf (b := false) hl
      exact (congrArg Prod.fst (site.oldDart_dartAt_src hf hu hx).sideOf_eq).trans hl.symm
    · obtain ⟨l, u, σ, v, hx⟩ := F.exists_dartAt false x
      have hl' := congrArg Prod.fst hx.sideOf_eq
      have hne : l ≠ site.src := fun e => hl (hl'.trans e)
      exact (congrArg Prod.fst (site.oldDart_dartAt hne hx).sideOf_eq).trans hl'.symm
  · exact htop _ ((SlideSite.mem_side_iff hte).1 x.2).fst_eq
  · exact htop _ (site.sideOf_flipDart_fst ((SlideSite.mem_side_iff hte).1 x.2).fst_eq false)

/-- **The parity of a dart after a slide.** -/
theorem slideEquiv_parity (X : F.toSquareMap.SlideDart t e) :
    (site.slidFrame F).toSquareMap.parity (site.slideEquiv hte X) =
      ((bare F.toSquareMap).slide t e h).parity X := by
  have hold : ∀ x : H.Dart, (site.slidFrame F).toSquareMap.parity (site.slideEquiv hte (.inl x)) =
      F.toSquareMap.parity x := fun x => by
    obtain ⟨i, u, σ, v, hx⟩ := F.exists_dartAt true x
    show decide ((site.oldDart F x).2.val % 2 = 1) = decide (x.2.val % 2 = 1)
    rw [(site.oldDart_dartAt_true hx).parity, hx.parity]
  have hstrip : ∀ x : F.toSquareMap.side e,
      (site.slidFrame F).toSquareMap.parity (site.slideEquiv hte (.inr (x, true))) =
        ((bare F.toSquareMap).slide t e h).parity (.inr (x, true)) := fun ⟨x, hx⟩ => by
    have h1 := (site.slidFrame F).toSquareMap.parity_sA (site.oldDart F x)
    have h2 := ((bare F.toSquareMap).slide t e h).parity_sA (.inl x)
    rw [SquareMap.slide_sA_inl h hx] at h2
    rw [show (site.slidFrame F).toSquareMap.sA (site.oldDart F x) = _ from
      site.edgeStep_true_oldDart_of_isBelow hte.hasFootBands ((SlideSite.mem_side_iff hte).1 hx)]
      at h1
    exact h1.trans ((congrArg _ (hold x)).trans h2.symm)
  rcases X with x | ⟨x, _ | _⟩
  · exact hold x
  · have h1 := slideEquiv_fB hte h (.inr (x, true))
    have h2 := ((bare F.toSquareMap).slide t e h).parity_fB (.inr (x, true))
    refine (congrArg (site.slidFrame F).toSquareMap.parity h1).trans ?_
    exact ((site.slidFrame F).toSquareMap.parity_fB _).trans
      ((congrArg _ (hstrip x)).trans h2.symm)
  · exact hstrip x

omit h

/-- **The map after a slide** of a system with base points is the slid map. -/
def slidFrameIso (hs : IsBasedSlide site F t e (range H.base)) :
    (slid (M := F.toSquareMap) hs.canSlide_bare).Iso (site.slidFrame F).toSquareMap where
  toEquiv := hs.slidIso.toEquiv
  map_sA := hs.slidIso.map_sA
  map_sB := hs.slidIso.map_sB
  map_fA := hs.slidIso.map_fA
  map_fB := hs.slidIso.map_fB
  map_marked X := by
    have key : ∀ {T : Set S}, ¬ Disjoint T (range H.base) ↔ ∃ l, H.base l ∈ T := by
      simp [Set.not_disjoint_iff]
    have hM : ∀ d, (basedMap F (range H.base)).marked d ↔ F.toSquareMap.marked d := fun d => key
    refine (key.symm.trans (hs.slidMarked_iff X)).trans ?_
    rcases X with x | ⟨x, _ | _⟩ <;> simp only [slid, slidMarked, hM] <;> rfl

/-- It keeps the parities. -/
theorem slidFrameIso_parity (hs : IsBasedSlide site F t e (range H.base))
    (X : (slid (M := F.toSquareMap) hs.canSlide_bare).Dart) :
    (site.slidFrame F).toSquareMap.parity ((slidFrameIso hs).toEquiv X) =
      (slid (M := F.toSquareMap) hs.canSlide_bare).parity X := by
  rcases X with x | x
  exacts [slideEquiv_parity hs.ends hs.canSlide_bare (.inl x),
    slideEquiv_parity hs.ends hs.canSlide_bare (.inr x)]

end FurtherProofs.BorderedSlides
