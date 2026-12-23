/-
Properties of Reidemeister steps from those of positive steps.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TrackClosed
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly

/-!
# Other third moves as composites

The cobordism of any Reidemeister step has, up to isotopy, the track of a family of links, so a
property that passes along isotopies and stacks holds of it once it holds of planar isotopy steps
and positive steps: third moves with another triangle are composites of positive ones and of moves
of the other kinds.

## Main definitions

* `FloerLinks.CyclicThird.HoldsOnPositiveSteps`: the property holds of positive steps.

## Main results

* `FloerLinks.CyclicThird.isTrackStable_holdsAlong`,
  `FloerLinks.CyclicThird.isTrackClosed_holdsAlong`.
* `FloerLinks.CyclicThird.holdsOnSteps_of_track`.
* `FloerLinks.CyclicThird.holdsOnSteps_reidemeister`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real
open FoamCat Knot
open Diagram (PlaneDiagram)
open FloerLinks.MovieExist

namespace FloerLinks.CyclicThird

/-- A code of a diagram, with an orientation. -/
def codeOf {n : ℕ} (D : PlaneDiagram n) : Σ P : Diagram.PD, P.Orientation :=
  ⟨(Diagram.PD.exists_presents D).choose, (Diagram.PD.exists_presents D).choose_spec.choose⟩

/-- A frame on a link with a diagram. -/
def frameOn {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hD : D.IsProjectionOf L) : Frame (codeOf D) :=
  have hm := (Diagram.PD.exists_presents D).choose_spec.choose_spec.choose_spec.choose_spec
  ⟨n, L, D, hD, _, _, hm, (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩

/-- A track between links with diagrams as a trace between frames. -/
theorem isTrace_track {n : ℕ}
    {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n} (h₀ : D₀.IsProjectionOf L₀)
    (h₁ : D₁.IsProjectionOf L₁) :
    IsTrace (frameOn h₀) (frameOn h₁) (LinkCobordism.track Φ h) Φ (Equiv.refl _) := by
  obtain ⟨hs, η, hη, h0, h1⟩ := id h
  exact ⟨hs, h0 0 hη, fun i θ => by rw [h1 1 (by linarith)]; rfl, fun _ _ _ => Iff.rfl⟩

variable (P : ∀ ⦃X Y : DrawnLink⦄, LinkCobordism X.link Y.link → Prop)

/-- The property holds of the elementary cobordism of each positive step between some drawings of
its ends; of a third move it is asked only if every dart is carried. -/
def HoldsOnPositiveSteps : Prop :=
  ∀ (X Y : Σ P : Diagram.PD, P.Orientation) (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) (s : MovieStep X Y), IsPositiveStep F G E s →
    (X.1.numCrossings = Y.1.numCrossings → ∀ d, ∃ d', s.dart d d') →
    ∃ (A B : DrawnLink) (T : LinkCobordism A.link B.link), E.SameFrames T ∧ P T

/-- Positive steps have maps. -/
abbrev HasPositiveStepMaps (N : ℕ) (k : Type) [CommRing k] : Prop :=
  HoldsOnPositiveSteps (HasMovieMap N k)

variable {P}

section Tracks

variable (hP : IsStackClosed P) (hdraw : HasDrawnSlices) (hcyl : HoldsOnProducts P)
  (hiso : HoldsOnSteps P .isotopy)

include hP hdraw hcyl hiso

/-- Holding along a cobordism is stable. -/
theorem isTrackStable_holdsAlong (n : ℕ) :
    IsTrackStable (n := n) fun L₀ L₁ (S : LinkCobordism L₀ L₁) => HoldsAlong P S where
  isotopic h hS := hP.holdsAlong_isotopicB h hS
  stack hD hS hS' := hP.holdsAlong_stack hdraw hD hS hS'
  regular {L₀ L₁ Φ} h hgen := by
    obtain ⟨hs, η, hη, h0, h1⟩ := id h
    obtain ⟨D₀, hD₀⟩ := hgen 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨D₁, hD₁⟩ := hgen 1 ⟨zero_le_one, le_rfl⟩
    rw [h0 0 hη] at hD₀
    rw [h1 1 (by linarith)] at hD₁
    obtain ⟨s, hs', hk⟩ := (isTrace_track h hD₀ hD₁).exists_isRealizedBy hgen
    obtain ⟨A, B, T, hT, h⟩ := hiso _ _ _ _ _ s hk hs' fun hk' => nomatch hk'
    exact hP.holdsAlong_of_drawings hcyl hT h

/-- Holding along a cobordism is closed as positive moves ask. -/
theorem isTrackClosed_holdsAlong (hpos : HoldsOnPositiveSteps P) (n : ℕ) :
    IsTrackClosed (n := n) fun L₀ L₁ (S : LinkCobordism L₀ L₁) => HoldsAlong P S where
  toIsTrackStable := isTrackStable_holdsAlong hP hdraw hcyl hiso n
  move {L₀ L₁ Φ} h {D H} hD hH hmove := by
    obtain ⟨hs, η, hη, h0, h1⟩ := id h
    obtain ⟨c, r, t₀, ht₀, ht₀', hgen, hdisc, hkind, hclean⟩ := hmove
    let F₀ := frameOn hD
    let F₁ := frameOn hH
    have htr := isTrace_track h hD hH
    let st : MovieStep (codeOf D) (codeOf H) := (MoveKind.reidemeister,
      CarriesDart F₀ F₁ Φ (Equiv.refl _), fun j j' => (F₁.loop j').1 = (F₀.loop j).1,
      fun j d' => F₁.comp d' = (F₀.loop j).1, fun d j' => (F₁.loop j').1 = F₀.comp d)
    have hstep : IsPositiveStep F₀ F₁ (LinkCobordism.track Φ h) st :=
      ⟨Φ, Equiv.refl _, H, c, r, t₀, htr, by rw [h1 1 (by linarith)]; exact hH, ht₀, ht₀', hgen,
        by rw [h0 0 hη] at hdisc; exact hdisc, hkind,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    obtain ⟨A, B, T, hT, h⟩ := hpos _ _ _ _ _ st hstep fun hcr =>
      htr.exists_carriesDart (hclean.resolve_left fun hne =>
        hne (F₀.isMarking.numCrossings_eq.symm.trans (hcr.trans F₁.isMarking.numCrossings_eq)))
    exact hP.holdsAlong_of_drawings hcyl hT h

end Tracks

/-- A property holds of Reidemeister steps if it does along the tracks of isotopies. -/
theorem holdsOnSteps_of_track (hdraw : HasDrawnSlices)
    (htrack : ∀ {n : ℕ} {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n}, D₀.IsProjectionOf L₀ →
      D₁.IsProjectionOf L₁ → HoldsAlong P (LinkCobordism.track Φ hΦ)) :
    HoldsOnSteps P .reidemeister := by
  intro X Y F G E s hk hs _
  have hs' : IsReidemeisterStep F G E s := by
    simpa only [MovieStep.IsRealizedBy, hk] using hs
  obtain ⟨Φ, e, D, c, r, t₀, htr, hD, -, -, -, -, -, -⟩ := hs'
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  let ε := min (1 / 2) (min ε₀ ε₁)
  have hεb : ε ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hεt : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := by positivity
  obtain ⟨σ, hσ, hσI, hσmid, hσlo, hσhi, hσ0, hσ1⟩ := Knot.exists_clamp hε (min_le_left _ _)
  have hlev : ∀ t x, (x, t) ∈ E.carrier ↔ (x, σ t) ∈ E.carrier := fun t x => by
    rcases lt_or_ge t ε with h | h
    · rw [(hbot t (h.trans_le hεb)).1 x, (hbot (σ t) ((hσlo t h).trans_le hεb)).1 x]
    rcases le_or_gt t (1 - ε) with h' | h'
    · rw [hσmid t ⟨h, h'⟩]
    · rw [(htop t (show 1 - ε₁ < t by linarith)).1 x,
        (htop (σ t) (show 1 - ε₁ < σ t by linarith [hσhi t h'])).1 x]
  have hcar : ∀ t x, (x, t) ∈ E.carrier ↔ x ∈ (Φ (σ t)).carrier := fun t x => by
    rw [hlev, htr.2.2.2 _ (hσI t)]
  have h₀ : E.toSlab.IsSliceAt 0 (Φ 0).toPeriodOne := by rw [htr.2.1]; exact E.toSlab.slice_zero
  have h₁ : E.toSlab.IsSliceAt 1 (Φ 1).toPeriodOne :=
    htr.isSliceAt_toSlab ⟨zero_le_one, le_rfl⟩
  obtain ⟨E', hE'⟩ := E.exists_sameFrames_of_isSliceAt h₀ h₁
  have e0 : σ 0 = 0 := hσ0 0 (half_pos hε)
  have e1 : σ 1 = 1 := hσ1 1 (by linarith)
  let Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n :=
    fun t => Φ (σ t)
  have hΨ : IsIsotopyPath (Φ 0) (Φ 1) Ψ :=
    ⟨fun i => (htr.1 i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd), ε / 2, half_pos hε,
      fun t ht => congrArg Φ (hσ0 t ht), fun t ht => congrArg Φ (hσ1 t ht)⟩
  have hD₀ : F.diagram.IsProjectionOf (Φ 0) := by rw [htr.2.1]; exact F.isProjectionOf
  have htr₂ := isTrace_track hΨ hD₀ hD
  have htr₁ : IsTrace (frameOn hD₀) (frameOn hD) E' Ψ (Equiv.refl _) :=
    ⟨htr₂.1, htr₂.2.1, htr₂.2.2.1, fun t _ x => by rw [← hE'.carrier_eq]; exact hcar t x⟩
  have he : E'.toSlab = (LinkCobordism.track Ψ hΨ).toSlab :=
    Canon.LinkCobordism.IsTracedBy.ext (c := fun i t s => (Ψ t).toPeriodOne.curve i s)
      (fun t ht => htr₁.isSliceAt_toSlab ht) fun t ht => htr₂.isSliceAt_toSlab ht
  have hsame : E.SameFrames (LinkCobordism.track Ψ hΨ) := fun p u v =>
    (hE' p u v).trans (iff_of_eq (congrArg (fun T => T.IsPositiveFrame p u v) he))
  obtain ⟨A, hA⟩ := hdraw _ _ _ hD₀
  obtain ⟨B, hB⟩ := hdraw _ _ _ hD
  obtain ⟨T, hT⟩ := (LinkCobordism.track Ψ hΨ).exists_sameFrames_of_isSliceAt
    (M₀ := A.link) (M₁ := B.link)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder (Φ 0)).toSlab.slice_zero hA
      (LinkCobordism.track Ψ hΨ).toSlab.slice_zero)
    (Canon.LinkCobordism.IsSliceAt.transfer (LinkCobordism.cylinder (Φ 1)).toSlab.slice_zero hB
      (LinkCobordism.track Ψ hΨ).toSlab.slice_one)
  exact ⟨A, B, T, hsame.trans hT, htrack hΨ hD₀ hD A B T hT⟩

/-- A property holds of Reidemeister steps if it does of planar isotopy steps and positive
steps. -/
theorem holdsOnSteps_reidemeister (hP : IsStackClosed P) (hdraw : HasDrawnSlices)
    (hcyl : HoldsOnProducts P) (hiso : HoldsOnSteps P .isotopy) (hpos : HoldsOnPositiveSteps P) :
    HoldsOnSteps P .reidemeister :=
  holdsOnSteps_of_track hdraw (isTrackClosed_holdsAlong hP hdraw hcyl hiso hpos _).track

end FloerLinks.CyclicThird

end
