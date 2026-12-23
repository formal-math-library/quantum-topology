/-
The lift of a flat model to the universal covering is the official lift of the foliations.
-/
import Canon.Lemmas.Links2.Proofs.FlatCover.Covering

/-!
# Lifts of flat models

A flat model of a punctured surface is a transverse pair of measured foliations. The proofs lift the
model to the universal covering, with the stars of its special points. The official lift of the
foliations is the same half-translation structure.

## Main results

* `Published2.Links.FlatCover.cover_eq_lift`: the same cone points and the same natural charts.
* `Published2.Links.FlatCover.isNatural_cover_iff`: the same natural maps.
-/

open Filter Set Topology
open Published2.HalfTranslation Published2.Links.HalfTranslation

namespace Published2.Links.FlatCover

variable {G X S Sbar : Type} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace S]
  [TopologicalSpace Sbar] {p : X → S} {ι : S → Sbar} [SimplyConnectedSpace X] [T2Space S]
  [Countable G] [LocallyCompactSpace X] {M : Surface.FlatModel S}
  {F : Surface.TransverseMeasuredFoliations ι} (hS : ∃ g n, Surface.IsPuncturedSurface ι g n)
  (hp : IsQuotientCoveringMap p G)
  (hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0)

include hS

/-- **Lifts agree.** Let the natural charts of a flat model of a punctured surface be those of a
transverse pair of measured foliations. Then the lift of the model to the universal covering has the
cone points of the official lift of the foliations. The natural charts of the official lift belong
to it, and near each point its natural charts agree with some of them. -/
theorem cover_eq_lift (hF : F.charts = M.charts) :
    singular (M.cover hp hδ) = (FlatCovering.lift F hS hp.isCoveringMap ‹_›).singular ∧
      (FlatCovering.lift F hS hp.isCoveringMap ‹_›).charts ⊆ (M.cover hp hδ).charts ∧
      ∀ E ∈ (M.cover hp hδ).charts, ∀ x ∈ E.source,
        ∃ E' ∈ (FlatCovering.lift F hS hp.isCoveringMap ‹_›).charts,
          x ∈ E'.source ∧ E' =ᶠ[𝓝 x] E := by
  have h1 : (FlatCovering.lift F hS hp.isCoveringMap ‹_›).charts ⊆ (M.cover hp hδ).charts := by
    rintro _ ⟨e, he, s, rfl, rfl⟩
    exact ⟨e, hF ▸ he, fun x hx => hx.2, fun _ _ => rfl⟩
  have h2 : ∀ E ∈ (M.cover hp hδ).charts, ∀ x ∈ E.source,
      ∃ E' ∈ (FlatCovering.lift F hS hp.isCoveringMap ‹_›).charts,
        x ∈ E'.source ∧ E' =ᶠ[𝓝 x] E := by
    rintro E ⟨e, he, hsub, hE⟩ x hx
    obtain ⟨s, hxs, rfl⟩ := hp.isCoveringMap.isLocalHomeomorph x
    exact ⟨s.trans e, ⟨e, hF ▸ he, s, rfl, rfl⟩, ⟨hxs, hsub hx⟩,
      mem_of_superset (E.open_source.mem_nhds hx) fun y hy => (hE hy).symm⟩
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩, h1, h2⟩
  · by_contra hx'
    obtain ⟨E, hE, hxE⟩ := (FlatCovering.lift F hS hp.isCoveringMap ‹_›).exists_chart x hx'
    exact notMem_singular (h1 hE) hxE hx
  · by_contra hx'
    obtain ⟨E, hE, hxE⟩ := (M.cover hp hδ).exists_chart x fun q hq => hx' ⟨q, hq⟩
    obtain ⟨E', hE', hxE', -⟩ := h2 E hE x hxE
    exact disjoint_left.1 (disjoint_singular _ E' hE') hxE' hx

/-- **Natural maps agree.** A map into the universal covering is natural for the lift of a flat
model exactly when it is natural for the official lift. -/
theorem isNatural_cover_iff (hF : F.charts = M.charts) {f : ℂ → X} {U : Set ℂ} :
    Surface.IsNatural (M.cover hp hδ).charts f U ↔
      Surface.IsNatural (FlatCovering.lift F hS hp.isCoveringMap ‹_›).charts f U := by
  obtain ⟨-, h1, h2⟩ := cover_eq_lift hS hp hδ hF
  refine ⟨isNatural_of_eventually fun E hE x hx => ?_, isNatural_of_eventually fun E hE x hx =>
    ⟨E, h1 hE, hx, 1, 0, by simp⟩⟩
  obtain ⟨E', hE', hx', h⟩ := h2 E hE x hx
  exact ⟨E', hE', hx', 1, 0, h.mono fun w hw => by simp [hw]⟩

end Published2.Links.FlatCover
