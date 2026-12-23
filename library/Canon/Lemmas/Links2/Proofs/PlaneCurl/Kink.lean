/-
Kinks of plane diagrams in the proofs and official curls.
-/
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Links2.PlaneCurl.Kinds

/-!
# Kinks and curls in plane diagrams

The proof of the framed Reidemeister theorem inserts kinks into diagrams.  A diagram with a kink on
an arc differs from the old diagram on this arc only, and the new arc has one double point and does
not meet the rest of the diagram.  An official curl lies moreover in a round disc that contains
nothing else of the two diagrams.  So the official curls are the kinks for which there is such a
disc, and every kink is one if it is small and is not inserted at a crossing.

The standard kink of a knot diagram is given by a formula, for each turning sense of the loop and
each choice of the upper branch.  When it is small it is an official curl of the corresponding kind.
Up to the framed Reidemeister moves the diagrams with a standard kink are the diagrams with an
official curl of this kind.

## Main results

* `Published2.Links.PlaneCurl.adds_iff`: the official curls among the kinks.
* `Published2.Links.PlaneCurl.exists_pos_forall_adds`: small kinks are official curls.
* `Published2.Links.PlaneCurl.exists_pos_forall_addsOfKind`: small standard kinks are official curls
  of the same kind.
* `Published2.Links.PlaneCurl.exists_curled_iff`: up to framed moves, a standard kink and an
  official curl of the same kind give the same diagrams.
-/

open Diagram Diagram.PlaneDiagram Published2.PlaneCurl Set
open scoped Manifold

namespace Published2.Links.PlaneCurl

variable {n : ℕ} {D D' : PlaneDiagram n} {i : Fin n} {a b s t : ℝ}

/-- **Curls and kinks.**  A diagram is another diagram with an official curl added on the arc
`[a, b]` exactly when it is this diagram with a kink inserted on the arc and there is a round disc
that contains nothing but this arc of the two diagrams, where the old arc has no double point. -/
theorem adds_iff : Adds D D' i a b s t ↔
    (∃ ρ, D.IsKinkedAt D' i ((a + b) / 2) ((b - a) / 2) ρ s t) ∧ D.arcSelfMeet i a b = ∅ ∧
      ∃ c r, D.MeetsDisc c r (OnArc i a b) (InArc i a b) ∧
        D'.MeetsDisc c r (OnArc i a b) (InArc i a b) := by
  have ha : (a + b) / 2 - (b - a) / 2 = a := by ring
  have hb : (a + b) / 2 + (b - a) / 2 = b := by ring
  constructor
  · rintro ⟨c, r, h⟩
    have hs := h.mem_Ioo
    have hl : (a + b) / 2 ∈ Icc a b := ⟨by linarith [hs.1.1, hs.1.2], by linarith [hs.1.1, hs.1.2]⟩
    have hD : ∀ u ∈ Icc a b, D i u ∈ Metric.closedBall c r := fun u hu =>
      (h.1.2.1.1 i u).2 (onArc_of_mem hu)
    have hD' : ∀ u ∈ Icc a b, D' i u ∈ Metric.closedBall c r := fun u hu =>
      (h.1.2.2.1 i u).2 (onArc_of_mem hu)
    have key : ∀ p ∈ Metric.closedBall c r, p ∈ Metric.ball (D i ((a + b) / 2)) (2 * r + 1) :=
      fun p hp => by
        have h1 := dist_triangle_right p (D i ((a + b) / 2)) c
        have h2 := Metric.mem_closedBall.1 hp
        have h3 := Metric.mem_closedBall.1 (hD _ hl)
        rw [Metric.mem_ball]
        linarith
    refine ⟨⟨2 * r + 1, by linarith [hs.1.1, hs.1.2], by linarith [h.lt_add_two_pi], ?_, ?_, ?_,
      ?_⟩, h.2.1, c, r, h.1.2.1, h.1.2.2⟩
    · rw [ha, hb]
      exact h.1.1
    · rw [ha, hb]
      exact fun u hu => ⟨key _ (hD' u hu), key _ (hD u hu)⟩
    · rw [ha, hb]
      exact h.2.2
    · rw [ha, hb]
      exact fun u hu j v hv e =>
        hv ((h.1.2.2.2 j v).1 (e ▸ (h.1.2.2.2 i u).2 (inArc_of_mem hu)))
  · rintro ⟨⟨ρ, h⟩, h0, c, r, hD, hD'⟩
    have h1 := h.eq_off
    have h2 := h.selfMeet
    rw [ha, hb] at h1 h2
    exact ⟨c, r, ⟨h1, hD, hD'⟩, h0, h2⟩

/-- **Small kinks are curls.**  At a point that is not a crossing, every kink on a short window and
in a small disc is an official curl on some arc. -/
theorem exists_pos_forall_adds (D : PlaneDiagram n) (i : Fin n) (l : ℝ) (hl : D i l ∉ D.crossings) :
    ∃ ε > 0, ∀ (D' : PlaneDiagram n) (w ρ s t : ℝ), w < ε → ρ < ε →
      D.IsKinkedAt D' i l w ρ s t → ∃ a b, Adds D D' i a b s t := by
  obtain ⟨ε, hε, h⟩ := D.exists_pos_forall_addsKink i l hl one_pos
  refine ⟨ε, hε, fun D' w ρ s t hw hρ hk => ?_⟩
  obtain ⟨r, a, b, ha, -⟩ := h D' w ρ s t hw hρ hk
  exact ⟨a, b, _, r, ha⟩

/-! ### Standard kinks of knot diagrams -/

variable {D D' E : PlaneDiagram 1} {τ : Bool × Bool}

/-- **Small standard kinks are curls of the same kind.**  Let `D` be the diagram of the knot `K` and
`l` a parameter whose point is not a crossing.  Then the diagrams of `K` with a standard kink of a
given type at `l`, of any sufficiently small size, are `D` with an official curl added: the loop
turns the prescribed way, and the crossing is positive exactly if the loop turns counterclockwise
and passes under first, or clockwise and passes over first. -/
theorem exists_pos_forall_addsOfKind
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD : D.IsProjectionOf K) (τ : Bool × Bool) {l : ℝ} (hl : D 0 l ∉ D.crossings) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsKinkSize K 0 l ε (if τ.1 then 1 else -1) (if τ.2 then -1 else 1) ∧
        ∀ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D' : PlaneDiagram 1), D'.IsProjectionOf K' →
          (∀ t, K' 0 t = kinkedCurve (K 0) l ε (if τ.1 then 1 else -1) (if τ.2 then -1 else 1) t) →
            AddsOfKind τ.1 (τ.1 != τ.2) D D' := by
  have hh : (if τ.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hμ : (if τ.2 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  obtain ⟨ε₁, hε₁, hadd⟩ := D.exists_pos_forall_addsKink 0 l hl one_pos
  obtain ⟨ε₀, hε₀, hall⟩ := exists_isKinkedAt hD 0 (l := l)
    (fun j t hjt => ⟨Subsingleton.elim _ _, exists_int_of_notMem_crossings hl t
      (by rwa [Subsingleton.elim j 0] at hjt)⟩) hh hμ (half_pos hε₁)
  refine ⟨min ε₀ (ε₁ / 4), lt_min hε₀ (by linarith), fun ε hε hle => ?_⟩
  obtain ⟨hsize, K₁, D₁, x₀, hK₁, -, hD₁, -, -, hk, hdet, hover⟩ :=
    hall ε hε (hle.trans (min_le_left _ _))
  refine ⟨hsize, fun K' D' hD' hK' => ?_⟩
  obtain rfl : K' = K₁ := Knot.Link.ext fun j t => by
    rw [Subsingleton.elim j 0, hK', hK₁]
  obtain rfl : D' = D₁ := hD'.diagram_eq hD₁
  obtain ⟨r, a, b, h, -⟩ := hadd D' (2 * ε) (ε₁ / 2) _ _
    (by linarith [hle.trans (min_le_right _ _)]) (by linarith) hk
  rw [addsOfKind_iff_isForwardMove]
  refine ⟨_, r, 0, a, b, _, _, h, ?_, ?_⟩
  · rw [hdet]
    split_ifs with h1 <;> simp [h1]
  · rw [hover]
    cases τ.1 <;> cases τ.2 <;> simp

/-- Every knot diagram has a standard kink of every type that is an official curl of the same
kind. -/
theorem exists_curled_addsOfKind (τ : Bool × Bool) (D : PlaneDiagram 1) :
    ∃ D', D.Curled τ D' ∧ AddsOfKind τ.1 (τ.1 != τ.2) D D' := by
  obtain ⟨D', h, h'⟩ := exists_curled_isForwardMove Curled
    (exists_curled_addsKink Curled exists_curled_isKinkedAt_lt) τ D
  refine ⟨D', h, addsOfKind_iff_isForwardMove.2 ?_⟩
  rwa [show (τ.1 != (τ.1 != τ.2)) = τ.2 by cases τ.1 <;> cases τ.2 <;> rfl]

/-- A standard kink and an official curl of the same kind give diagrams that differ by framed
Reidemeister moves. -/
theorem framedReidemeisterEquivalent_of_curled (h : D.Curled τ D')
    (h' : AddsOfKind τ.1 (τ.1 != τ.2) D E) : D'.FramedReidemeisterEquivalent E := by
  obtain ⟨D₁, h₁, h₁'⟩ := exists_curled_addsOfKind τ D
  rw [addsOfKind_iff_isForwardMove] at h' h₁'
  refine (h.framedReidemeisterEquivalent h₁).trans _ _ _ ?_
  refine OrientedReidemeisterEquivalent.framedReidemeisterEquivalent_of_writhe_eq
    (.trans _ D _ (.rel _ _ (.inr ⟨_, .inr h₁'⟩)) (.rel _ _ (.inr ⟨_, .inl h'⟩))) ?_
  rw [h₁'.writhe_inl, h'.writhe_inl]

/-- **Standard kinks and curls.**  Up to the framed Reidemeister moves, the diagrams that arise from
a knot diagram by a standard kink of a given type are those that arise from it by an official curl
of the same kind. -/
theorem exists_curled_iff (τ : Bool × Bool) (D E : PlaneDiagram 1) :
    (∃ D', D.Curled τ D' ∧ D'.FramedReidemeisterEquivalent E) ↔
      ∃ D', AddsOfKind τ.1 (τ.1 != τ.2) D D' ∧ D'.FramedReidemeisterEquivalent E := by
  obtain ⟨D₁, h₁, h₁'⟩ := exists_curled_addsOfKind τ D
  constructor
  · rintro ⟨D', h, hE⟩
    exact ⟨D₁, h₁', (h₁.framedReidemeisterEquivalent h).trans _ _ _ hE⟩
  · rintro ⟨D', h, hE⟩
    exact ⟨D₁, h₁, (framedReidemeisterEquivalent_of_curled h₁ h).trans _ _ _ hE⟩

end Published2.Links.PlaneCurl
