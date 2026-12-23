/-
The diagrams that generate all diagrams.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.FreeLine
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Keeps

/-!
# Diagrams built from simple ones

A choice of submodules of a lasagna algebra that the empty diagrams and those with one ball keep,
and for which two balls of a diagram may be merged, is kept by every diagram.  This is an induction
on the number of balls.  A diagram without balls gets one in a place off its surface.

## Main results

* `Lasagna.Theory.keeps_of_isEmpty`: diagrams without balls.
* `Lasagna.Theory.keeps_of_merge`: all diagrams.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

variable {k : Type} [CommRing k] {N : ℕ} {P : Theory.{0} k N} {G : ∀ K p, Submodule k (P.space K p)}

/-- The open unit ball has room for a ball off the surface. -/
theorem Surface.exists_ball_disjoint (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    ∃ b : Ball (Manifold.Orientation.euclidean 4), b.image ⊆ ball 0 1 ∧
      Disjoint S.carrier b.image := by
  obtain ⟨y, -, hy, δ, hδ, h⟩ := S.exists_tube_disjoint (ε := 1 / 2) (by norm_num)
  have hr : 0 < min (δ / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
  have hb (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ closedBall 0 1) :
      ‖min (δ / 2) (1 / 4) • p‖ ≤ min (δ / 2) (1 / 4) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (by simpa using hp)
  refine ⟨.affine y _ hr, ?_, disjoint_right.2 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)
    linarith [hb p hp, min_le_right (δ / 2) (1 / 4)]
  · rintro _ ⟨p, hp, rfl⟩ hS
    have h0 : EuclideanSpace.single (0 : Fin 4) (0 : ℝ) = 0 := by
      ext i
      simp
    refine h 0 (y + min (δ / 2) (1 / 4) • p) ?_ (by rwa [h0, zero_add])
    rw [dist_self_add_left]
    linarith [hb p hp, min_le_left (δ / 2) (1 / 4)]

/-- A surface crosses a ball that it misses along the empty link. -/
theorem Surface.crosses_empty {S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    {b : Ball (Manifold.Orientation.euclidean 4)} (h : Disjoint S.carrier b.image) :
    S.Crosses b SphereLink.empty := by
  refine ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
  rw [OrientedFramedLink.carrier_empty, image_empty, ← disjoint_iff_inter_eq_empty]
  refine h.mono_right ?_
  rintro _ ⟨p, rfl⟩
  exact mem_image_of_mem _ (sphere_subset_closedBall p.2)

namespace Theory

variable {T : SphereLink}

/-- One ball, whatever its name. -/
theorem keeps_of_unique
    (hone : ∀ (K T : SphereLink) (E : Diagram (fun _ : Unit => K) T), P.Keeps G E)
    {ι : Type} [Fintype ι] [Unique ι] {L : ι → SphereLink} (D : Diagram L T) : P.Keeps G D :=
  Keeps.of_relabel (@hone (L default) T (D.reindex (Equiv.ofUnique Unit ι)))
    (Equiv.ofUnique Unit ι) (fun _ => rfl) (fun _ => rfl) rfl

/-- No balls: one is put in a place off the surface. -/
theorem keeps_of_isEmpty
    (hempty : ∀ (T : SphereLink) (E : Diagram (fun e : Empty => (e.elim : SphereLink)) T),
      E.surface.carrier = ∅ → P.Keeps G E)
    (hone : ∀ (K T : SphereLink) (E : Diagram (fun _ : Unit => K) T), P.Keeps G E)
    {ι : Type} [Fintype ι] [IsEmpty ι] {L : ι → SphereLink} (D : Diagram L T) : P.Keeps G D := by
  obtain ⟨b, hb, hd⟩ := D.surface.exists_ball_disjoint
  obtain ⟨D₁, D₂, h, -, -, -, -, -, h₁, -⟩ := D.exists_insertion_of_crosses_outer b _ hb isEmptyElim
    (Surface.crosses_empty hd)
  let := Unique.mk' (Option ι)
  let e : Empty ⊕ ι ≃ ι := Equiv.emptySum Empty ι
  have hL : Sum.elim (fun e : Empty => (e.elim : SphereLink)) L = fun i => L (e i) := by
    funext i
    rcases i with i | i
    · exact i.elim
    · rfl
  have hb : Sum.elim (fun e : Empty => e.elim) D.ball = fun i => D.ball (e i) := by
    funext i
    rcases i with i | i
    · exact i.elim
    · rfl
  obtain ⟨D', hb', hs'⟩ : ∃ D' : Diagram (Sum.elim (fun e : Empty => (e.elim : SphereLink)) L) T,
      D'.ball = (fun i => D.ball (e i)) ∧ D'.surface = D.surface := by
    rw [hL]
    exact ⟨D.reindex e, rfl, rfl⟩
  rw [hb, ← hb', ← hs'] at h
  intro o
  exact Keeps.of_relabel (Keeps.of_isInsertion
    (@hempty _ D₁ (image_eq_empty.1 (h₁.trans hd.inter_eq)))
    (@keeps_of_unique _ _ _ _ _ _ hone _ _ _ _ D₂) h) e (congrFun hL) (congrFun hb') hs'

/-- All diagrams, if two balls may be merged. -/
theorem keeps_of_merge
    (hempty : ∀ (T : SphereLink) (E : Diagram (fun e : Empty => (e.elim : SphereLink)) T),
      E.surface.carrier = ∅ → P.Keeps G E)
    (hone : ∀ (K T : SphereLink) (E : Diagram (fun _ : Unit => K) T), P.Keeps G E)
    (htwo : ∀ (κ : Type) [Fintype κ],
      (∀ (L : Option κ → SphereLink) (T : SphereLink) (E : Diagram L T), P.Keeps G E) →
        ∀ (L : Bool ⊕ κ → SphereLink) (T : SphereLink) (E : Diagram L T), P.Keeps G E)
    {ι : Type} [Fintype ι] {L : ι → SphereLink} (D : Diagram L T) : P.Keeps G D := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι T with
  | _ n ih =>
    match n with
    | 0 =>
      have := Fintype.card_eq_zero_iff.1 hn
      exact @keeps_of_isEmpty _ _ _ _ _ _ hempty hone _ _ _ _ D
    | 1 =>
      obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hn
      let : Unique ι := ⟨⟨x⟩, hx⟩
      exact @keeps_of_unique _ _ _ _ _ _ hone _ _ _ _ D
    | n + 2 =>
      have e : Bool ⊕ Fin n ≃ ι := Fintype.equivOfCardEq (by simp [hn, add_comm])
      intro o
      exact Keeps.of_relabel (@htwo (Fin n) _
        (fun L T E => @ih (n + 1) (by lia) _ _ _ _ E (by simp)) _ _ (D.reindex e)) e
          (fun _ => rfl) (fun _ => rfl) rfl

end Theory

end Lasagna

end
