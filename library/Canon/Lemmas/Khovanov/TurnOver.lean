/-
The Khovanov cube of a diagram turned over.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.Ladybug
import Canon.Khovanov.LadybugLeft
import Canon.Lemmas.Diagram.TurnOverCircles

/-!
# The Khovanov cube of a diagram turned over

Seen from the other side of the sphere, a diagram `D` is the diagram `D.turnOver`.  The states,
their circles and hence the Khovanov generators are the same, and so is the Khovanov
differential.  A ladybug configuration stays a ladybug configuration, but a right turn seen from
the other side is a left turn: the right pair of the configuration in `D.turnOver` is the left
pair of the configuration in `D`.

## Main definitions

* `KhovanovB.turnOverLabel`: a labelling of the circles of a state, as a labelling of the circles
  of the same state of the diagram turned over.
* `KhovanovB.EnhancedState.turnOver`: a Khovanov generator, as a generator of the diagram turned
  over.

## Main results

* `KhovanovB.EnhancedState.qDegree_turnOver`, `KhovanovB.differentialCoeff_turnOver`: the degree
  and the coefficients of the differential are the same.
* `KhovanovB.isLadybug_turnOver_iff`: the ladybug configurations are the same.
* `KhovanovB.ladybugMatched_turnOver_iff`: the ladybug matching of the right pair of the diagram
  turned over is the matching of the left pair of the diagram.
-/

namespace KhovanovB

open Diagram

variable (D : PD)

/-- A labelling of the circles of a state of a diagram, as a labelling of the circles of the same
state of the diagram turned over. -/
def turnOverLabel (s : D.State) : (D.Circle s → Bool) ≃ (D.turnOver.Circle s → Bool) :=
  Equiv.arrowCongr (D.turnOverCircle s) (Equiv.refl Bool)

/-- A circle of the diagram turned over carries the label of the circle that it is. -/
theorem turnOverLabel_turnOverCircle (s : D.State) (l : D.Circle s → Bool) (C : D.Circle s) :
    turnOverLabel D s l (D.turnOverCircle s C) = l C := by
  simp [turnOverLabel]

/-- A labelling of the circles of the diagram turned over labels a circle of the diagram as the
circle that it is. -/
theorem turnOverLabel_symm_apply (s : D.State) (l : D.turnOver.Circle s → Bool)
    (C : D.Circle s) : (turnOverLabel D s).symm l C = l (D.turnOverCircle s C) := by
  simp [turnOverLabel]

/-- The circle of the diagram turned over through the reflected dart carries the label of the
circle through the dart. -/
theorem turnOverLabel_dartCircle (s : D.State) (l : D.Circle s → Bool) (d : D.Dart) :
    turnOverLabel D s l (D.turnOver.dartCircle s (D.turnOverDart d)) = l (D.dartCircle s d) := by
  rw [← D.turnOverCircle_dartCircle, turnOverLabel_turnOverCircle]

/-- A Khovanov generator of a diagram, as a generator of the diagram turned over: the same state
with the same labels. -/
def EnhancedState.turnOver {D : PD} (x : EnhancedState D) : EnhancedState D.turnOver :=
  ⟨x.state, turnOverLabel D x.state x.label⟩

/-- Turning the diagram over keeps the degree of a Khovanov generator. -/
theorem EnhancedState.qDegree_turnOver {D : PD} (x : EnhancedState D) :
    x.turnOver.qDegree = x.qDegree := by
  obtain ⟨s, l⟩ := x
  have h : ∀ b : Bool, (Finset.univ.filter fun C => turnOverLabel D s l C = b).card =
      (Finset.univ.filter fun C => l C = b).card := fun b =>
    (Finset.card_equiv (D.turnOverCircle s) fun C => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, turnOverLabel_turnOverCircle]).symm
  show ((Finset.univ.filter fun C => turnOverLabel D s l C = false).card : ℤ) -
      (Finset.univ.filter fun C => turnOverLabel D s l C = true).card +
      EnhancedState.height (D := D.turnOver) ⟨s, turnOverLabel D s l⟩ = _
  rw [h false, h true]
  rfl

/-- Turning the diagram over keeps the matrices of the edge maps of the cube of smoothings. -/
theorem edgeIncidence_turnOver (m Δ : Bool → Bool → Bool → ℤ) (c : D.Crossing)
    (x y : EnhancedState D) :
    edgeIncidence m Δ D.turnOver c x.turnOver y.turnOver = edgeIncidence m Δ D c x y := by
  obtain ⟨s, l⟩ := x
  obtain ⟨t, l'⟩ := y
  have hC : ∀ (u : D.State) (d : D.Dart),
      D.turnOver.dartCircle u (D.turnOverDart d) = D.turnOverCircle u (D.dartCircle u d) :=
    fun u d => (D.turnOverCircle_dartCircle u d).symm
  have h0 : ∀ u : D.State,
      D.turnOver.dartCircle u (c, 0) = D.turnOverCircle u (D.dartCircle u (c, 0)) := fun u => by
    rw [← hC]
    simp [PD.turnOverDart]
  have h2 : ∀ u : D.State,
      D.turnOver.dartCircle u (c, 2) = D.turnOverCircle u (D.dartCircle u (c, 2)) := fun u => by
    rw [← hC]
    have : (-2 : ZMod 4) = 2 := by decide
    simp [PD.turnOverDart, this]
  have hL : ∀ (u : D.State) (k : Fin D.loops),
      D.turnOver.loopCircle u k = D.turnOverCircle u (D.loopCircle u k) := fun _ _ => rfl
  have hcond : (∀ d : D.turnOver.Dart,
        D.turnOver.dartCircle s d ≠ D.turnOver.dartCircle s (c, 0) →
        D.turnOver.dartCircle s d ≠ D.turnOver.dartCircle s (c, 2) →
        turnOverLabel D t l' (D.turnOver.dartCircle t d) =
          turnOverLabel D s l (D.turnOver.dartCircle s d)) ↔
      ∀ d : D.Dart, D.dartCircle s d ≠ D.dartCircle s (c, 0) →
        D.dartCircle s d ≠ D.dartCircle s (c, 2) →
        l' (D.dartCircle t d) = l (D.dartCircle s d) := by
    rw [← D.turnOverDart.forall_congr_right]
    simp only [hC, h0, h2, turnOverLabel_turnOverCircle, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  unfold edgeIncidence
  simp only [EnhancedState.turnOver, hcond]
  simp only [h0, h2, hL, turnOverLabel_turnOverCircle, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Turning the diagram over keeps the coefficients of the Khovanov differential. -/
theorem differentialCoeff_turnOver (x y : EnhancedState D) :
    differentialCoeff D.turnOver x.turnOver y.turnOver = differentialCoeff D x y := by
  unfold differentialCoeff incidence cubeIncidence
  exact Finset.sum_congr rfl fun c _ => by
    rw [edgeIncidence_turnOver]
    rfl

/-- The ladybug configurations of the diagram turned over are those of the diagram. -/
theorem isLadybug_turnOver_iff (s : D.State) (a b : D.Crossing) :
    IsLadybug D.turnOver s a b ↔ IsLadybug D s a b := by
  have hC : ∀ (u : D.State) (c : D.Crossing) (i : ZMod 4),
      D.turnOver.dartCircle u (c, i) = D.turnOverCircle u (D.dartCircle u (c, -i)) :=
    fun u c i => by
      rw [D.turnOverCircle_dartCircle]
      simp [PD.turnOverDart]
  have h2 : (-2 : ZMod 4) = 2 := by decide
  unfold IsLadybug
  simp only [hC, ne_eq, EmbeddingLike.apply_eq_iff_eq, neg_zero, h2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => ⟨fun h i j => ?_, fun h i j => h (-i) (-j)⟩
  have := h (-i) (-j)
  rwa [neg_neg, neg_neg] at this

/-- **The right pair seen from the other side is the left pair.**  The ladybug matching of the
diagram turned over, made with the right pair, matches two circles exactly when the matching of
the left pair of the diagram matches them. -/
theorem ladybugMatched_turnOver_iff (s : D.State) (a b : D.Crossing)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    LadybugMatched D.turnOver s a b (D.turnOverCircle (Function.update s a true) Z₁)
        (D.turnOverCircle (Function.update s b true) Z₂) ↔
      LadybugMatchedLeft D s a b Z₁ Z₂ := by
  have hC : ∀ (u : D.State) (i : ZMod 4),
      D.turnOver.dartCircle u (a, i) = D.turnOverCircle u (D.dartCircle u (a, -i)) :=
    fun u i => by
      rw [D.turnOverCircle_dartCircle]
      simp [PD.turnOverDart]
  have hS : ∀ i : ZMod 4, D.turnOver.smooth s (a, i) = (a, i + 1) ↔
      D.smooth s (a, -i) = (a, -i - 1) := fun i => by
    have h := D.turnOver_smooth_turnOverDart s (a, -i)
    have e1 : D.turnOverDart (a, -i) = (a, i) := by simp [PD.turnOverDart]
    have e2 : ((a, i + 1) : D.turnOver.Dart) = D.turnOverDart (a, -i - 1) := by
      simp [PD.turnOverDart, add_comm]
    rw [e1] at h
    rw [h, e2, EmbeddingLike.apply_eq_iff_eq]
  unfold LadybugMatched LadybugMatchedLeft
  simp only [hC, hS, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨-i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨-i, by rwa [neg_neg]⟩

end KhovanovB
