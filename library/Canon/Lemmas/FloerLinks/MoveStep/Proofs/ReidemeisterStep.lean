/-
Maps of Reidemeister steps from maps of moves in arbitrary position.
-/
import Canon.Lemmas.FloerLinks.MoveStep.DrawnMove
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.StepMaps
import Canon.Lemmas.FloerLinks.Picture.Proofs.DrawnSlices
import Canon.Lemmas.FloerLinks.PlanarStep.Proofs.Step

/-!
# Reidemeister steps as move events

The map of the move between the drawings of the two links of a positive step is the map of one move
event on the step itself.

## Main results

* `FloerLinks.MoveStep.exists_moveEvent`: positive steps are drawn.
* `FloerLinks.MoveStep.hasPositiveStepMaps`: positive steps have maps.
* `FloerLinks.MoveStep.hasStepMaps_reidemeister`: Reidemeister steps have maps.
-/

noncomputable section

open Set FoamCat Knot
open scoped Manifold ContDiff

open Diagram (PlaneDiagram)
open FloerLinks.Picture (toPlane)

namespace FloerLinks.MoveStep

variable {N : ℕ} {k : Type} [CommRing k] {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **Positive steps are drawn.**  The links at the ends of a positive step, given by the data of
`CyclicThird.IsPositiveStep`, are drawn by diagrams with a map of the move in a disc.  They are
placed alike off this disc, which covers the disc of the step and is as little larger as we like,
and the map is that of the step. -/
theorem exists_moveEvent (hmaps : MovePlacement.HasMoveMaps N)
    {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} {D : PlaneDiagram F.n} {t₀ : ℝ} (htr : IsTrace F G E Φ e)
    (hD : D.IsProjectionOf (Φ 1))
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1, (∃ D' : PlaneDiagram F.n, D'.IsProjectionOf (Φ t)) ↔ t ≠ t₀)
    (hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r)))
    (hkind : (∃ i a b u v, F.diagram.AddsKink D c r i a b u v ∨
        D.AddsKink F.diagram c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.diagram.AddsBigon D c r i j a b a' b' p q ∨
        D.AddsBigon F.diagram c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          CyclicThird.IsPositiveTriangle F.diagram i j k x y z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D₀ D₁ : GlFoam.DrawnDiagram) (U : Set (ℝ × ℝ)) (χ χ' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (h : D₀.IsUncoloured ∧ CrossingsApart D₀ ∧ Draws D₀ F.link χ)
      (h' : D₁.IsUncoloured ∧ CrossingsApart D₁ ∧ Draws D₁ (Φ 1) χ')
      (f : GradedChainMap N D₀ D₁ 0) (T : LinkCobordism F.link (Φ 1)),
      E.SameFrames T ∧ IsReidemeisterMap U f ∧ EqOn χ χ' (interior U)ᶜ ∧
      roundDisc (toPlane c) r ⊆ χ '' U ∧ χ '' U ⊆ roundDisc (toPlane c) (r + ε) ∧
      IsTracedBy (drawnLink h) (drawnLink h') T Φ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc (toPlane c) r →
        ((x, t) ∈ T.carrier ↔ x ∈ F.link.carrier)) ∧
      ∀ (k : Type) [CommRing k],
        IsMovieMap N k (drawnLink h) (drawnLink h') T (f.homologyMap k) := by
  obtain ⟨a, I, lo, hi, hA⟩ := exists_isMoveArcs hkind
  have hP : ∀ i, (![F.diagram, D] i).IsProjectionOf (![F.link, Φ 1] i) :=
    Fin.forall_fin_two.2 ⟨F.isProjectionOf, hD⟩
  obtain ⟨D₀, D₁, U, χ, χ', ⟨hu, hu'⟩, ⟨hap, hap'⟩, hd, hd', hχ, hcov, hcov', f, hf⟩ :=
    exists_draws_move hmaps hP hA hε
  obtain ⟨T, hT⟩ := E.exists_sameFrames_of_isSliceAt (M₀ := F.link) (M₁ := Φ 1)
    E.toSlab.slice_zero (htr.isSliceAt_toSlab ⟨zero_le_one, le_rfl⟩)
  have hcar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ T.carrier ↔ x ∈ (Φ t).carrier := fun t ht x => by
    rw [← hT.carrier_eq]
    exact htr.2.2.2 t ht x
  have hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ roundDisc (toPlane c) r →
      ((x, t) ∈ T.carrier ↔ x ∈ F.link.carrier) := fun t ht x hx => by
    have hout : x ∉ vertCylinder (Metric.closedBall c r) := fun hmem => hx <| by
      rw [← PlanarStep.planeHomeo_vertProj]
      exact (toPlane_mem_roundDisc hA.pair.pos).1.2 hmem
    rw [hcar t ht x]
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, θ, rfl⟩
      refine ⟨i, θ, ((hdisc t ht i θ).1 fun hmem => hout ((hdisc t ht i θ).2 hmem)).symm⟩
    · rintro ⟨i, θ, rfl⟩
      exact ⟨i, θ, (hdisc t ht i θ).1 hout⟩
  exact ⟨D₀, D₁, U, χ, χ', ⟨hu, hap, hd⟩, ⟨hu', hap', hd'⟩, f, T, hT, hf, hχ, hcov, hcov',
    ⟨htr.1, hcar⟩, hrest, fun k _ => .event (.inr (.inl ⟨U, f, Φ, t₀, hf, rfl, ⟨htr.1, hcar⟩, hχ,
      fun t ht x hx => hrest t ht x fun hmem => hx (hcov hmem),
      fun t ht hne => (hgen t ht).2 hne⟩)) (LinkCobordism.SameFrames.refl T).isotopicB⟩

/-- **Positive steps have maps.** -/
theorem hasPositiveStepMaps (hmaps : MovePlacement.HasMoveMaps N) :
    CyclicThird.HasPositiveStepMaps N k := by
  intro X Y F G E s hstep _
  obtain ⟨Φ, e, D, c, r, t₀, htr, hD, -, -, hgen, hdisc, hkind, -⟩ := hstep
  obtain ⟨D₀, D₁, U, χ, χ', h, h', f, T, hT, -, -, -, -, -, -, hmap⟩ :=
    exists_moveEvent hmaps htr hD hgen hdisc hkind one_pos
  exact ⟨drawnLink h, drawnLink h', T, hT, f.homologyMap k, hmap k⟩

/-- **Reidemeister steps have maps**, given those of the moves in arbitrary position and maps
between two drawings of one link. -/
theorem hasStepMaps_reidemeister (hcyl : MovieExist.HasSameLinkMaps N k)
    (hmaps : MovePlacement.HasMoveMaps N) : MovieExist.HasStepMaps N k .reidemeister :=
  CyclicThird.holdsOnSteps_reidemeister MovieExist.isStackClosed_hasMovieMap Picture.hasDrawnSlices
    hcyl (PlanarStep.hasStepMaps_isotopy N k fun _ _ _ hP =>
      Picture.exists_drawnLink_of_isProjectionOf hP) (hasPositiveStepMaps hmaps)

end FloerLinks.MoveStep

end
