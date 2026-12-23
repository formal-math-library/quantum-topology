/-
Movies of isotopies and Reidemeister moves along tracks.
-/
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Bridge.Proofs.Knot.Movie.RepresentsComp
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TrackClosed
import Canon.Lemmas.FurtherProofs.DiscPair.CappingMovies

/-!
# Movies along tracks of isotopies

The track of an isotopy between links with diagrams is presented, between any frames on the two
links, by a movie without births and saddles.

## Main definitions

* `FurtherProofs.DiscPair.IsCapped`.

## Main results

* `FurtherProofs.DiscPair.isTrackClosed_isCapped`.
-/

noncomputable section

open Diagram Knot Knot.HaydenSundberg Set
open FloerLinks.CyclicThird
open scoped Manifold ContDiff

namespace FurtherProofs.DiscPair

variable {n : ℕ}

/-- A link has one projection. -/
theorem eq_of_isProjectionOf {D D' : PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D'.IsProjectionOf L) : D = D' := by
  have key : ∀ {D D' : PlaneDiagram n}, D.IsProjectionOf L → D'.IsProjectionOf L →
      ∀ i t, D.IsOver i t → D'.IsOver i t := fun {D D'} h h' i t hi => by
    obtain ⟨j, u, he, hne⟩ := D.isOver_crossing' i t hi
    have he' : D' i t = D' j u := by rw [h'.1, h'.1, ← h.1, ← h.1]; exact he
    exact (h'.2 i j t u he' hne).2 ((h.2 i j t u he hne).1 hi)
  exact PlaneDiagram.ext (fun i t => (h.1 i t).trans (h'.1 i t).symm) fun i t =>
    ⟨key h h' i t, key h' h i t⟩

/-- Between any frames on the two links, a movie without births and saddles presents the
cobordism. -/
def IsCapped (L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ (X Y : Σ P : PD, P.Orientation) (D₀ D₁ : PlaneDiagram n) (h₀ : D₀.IsProjectionOf L₀)
    (h₁ : D₁.IsProjectionOf L₁) (comp₀ : X.1.Dart → Fin n) (par₀ : X.1.Dart → ℝ)
    (m₀ : X.1.IsMarking X.2 D₀ comp₀ par₀)
    (l₀ : Fin X.1.loops ≃ {i : Fin n // ∀ θ, D₀ i θ ∉ D₀.crossings})
    (comp₁ : Y.1.Dart → Fin n) (par₁ : Y.1.Dart → ℝ) (m₁ : Y.1.IsMarking Y.2 D₁ comp₁ par₁)
    (l₁ : Fin Y.1.loops ≃ {i : Fin n // ∀ θ, D₁ i θ ∉ D₁.crossings}),
    ∃ (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)) (m : Movie X Y), IsCappingMovie m ∧
      m.Represents ⟨n, L₀, D₀, h₀, comp₀, par₀, m₀, l₀⟩ J ⟨n, L₁, D₁, h₁, comp₁, par₁, m₁, l₁⟩ S

/-- **Movies along tracks**: being presented by movies without births and saddles is closed as
generic isotopies ask. -/
theorem isTrackClosed_isCapped : IsTrackClosed (n := n) IsCapped where
  isotopic h hS X Y D₀ D₁ h₀ h₁ comp₀ par₀ m₀ l₀ comp₁ par₁ m₁ l₁ := by
    obtain ⟨J, m, hm, hr⟩ := hS X Y D₀ D₁ h₀ h₁ comp₀ par₀ m₀ l₀ comp₁ par₁ m₁ l₁
    exact ⟨J, m, hm, hr.of_isotopicB h.symm⟩
  stack {L₀ L₁ L₂ S S' D} hD hS hS' X Z D₀ D₂ h₀ h₂ comp₀ par₀ m₀ l₀ comp₂ par₂ m₂ l₂ := by
    obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D
    obtain ⟨J, m, hm₁, hr⟩ := hS X ⟨P, o⟩ D₀ D h₀ hD comp₀ par₀ m₀ l₀ comp par hm
      (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm
    obtain ⟨J', m', hm', hr'⟩ := hS' ⟨P, o⟩ Z D D₂ hD h₂ comp par hm
      (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm comp₂ par₂ m₂ l₂
    obtain ⟨J'', h⟩ := hr.comp m' hr'
    exact ⟨J'', _, isCappingMovie_comp hm₁ m' hm', h⟩
  regular {L₀ L₁ Φ} h hgen X Y D₀ D₁ h₀ h₁ comp₀ par₀ m₀ l₀ comp₁ par₁ m₁ l₁ := by
    obtain ⟨hs, η, hη, h0, h1⟩ := id h
    have htr : IsTrace ⟨n, L₀, D₀, h₀, comp₀, par₀, m₀, l₀⟩ ⟨n, L₁, D₁, h₁, comp₁, par₁, m₁, l₁⟩
        (LinkCobordism.track Φ h) Φ (Equiv.refl _) :=
      ⟨hs, h0 0 hη, fun i θ => by rw [h1 1 (by linarith)]; rfl, fun _ _ _ => Iff.rfl⟩
    obtain ⟨s, hs', hk⟩ := htr.exists_isRealizedBy hgen
    exact ⟨[], _, isCappingMovie_single (.inl hk), (Movie.represents_single s _ _ _ _).2
      ⟨rfl, MovieStep.isShownBy_of_isRealizedBy hs'⟩⟩
  move {L₀ L₁ Φ} h {D H} hD hH hmove X Y D₀ D₁ h₀ h₁ comp₀ par₀ m₀ l₀ comp₁ par₁ m₁ l₁ := by
    obtain rfl := eq_of_isProjectionOf hD h₀
    obtain rfl := eq_of_isProjectionOf hH h₁
    obtain ⟨hs, η, hη, h0, h1⟩ := id h
    obtain ⟨c, r, t₀, ht₀, ht₀', hgen, hdisc, hkind, -⟩ := hmove
    let F₀ : Frame X := ⟨n, L₀, D, h₀, comp₀, par₀, m₀, l₀⟩
    let F₁ : Frame Y := ⟨n, L₁, H, h₁, comp₁, par₁, m₁, l₁⟩
    have htr : IsTrace F₀ F₁ (LinkCobordism.track Φ h) Φ (Equiv.refl _) :=
      ⟨hs, h0 0 hη, fun i θ => by rw [h1 1 (by linarith)]; rfl, fun _ _ _ => Iff.rfl⟩
    let st : MovieStep X Y := (MoveKind.reidemeister,
      CarriesDart F₀ F₁ Φ (Equiv.refl _), fun j j' => (F₁.loop j' : Fin F₁.n) = F₀.loop j,
      fun j d' => F₁.comp d' = F₀.loop j, fun d j' => (F₁.loop j' : Fin F₁.n) = F₀.comp d)
    have hstep : IsPositiveStep F₀ F₁ (LinkCobordism.track Φ h) st :=
      ⟨Φ, Equiv.refl _, H, c, r, t₀, htr, by rw [h1 1 (by linarith)]; exact hH, ht₀, ht₀', hgen,
        by rw [h0 0 hη] at hdisc; exact hdisc, hkind,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    exact ⟨[], _, isCappingMovie_single (.inr (.inl rfl)), (Movie.represents_single st _ _ _ _).2
      ⟨rfl, MovieStep.isShownBy_of_isRealizedBy hstep.isReidemeisterStep⟩⟩

end FurtherProofs.DiscPair

end
