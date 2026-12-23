/-
Links and plane diagrams with the parameters of their circles shifted.
-/
import Canon.Knot.CobordismCylinder
import Canon.Diagram.Presents
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.Reparam

/-!
# Shifting the parameters of a link

The link `L.shift c` is the link `L` with the parameter of its `i`-th component shifted by
`c i`: the same oriented closed curves, run from other starting points.  It has the points and
the velocities of `L`, its vertical projection is the shifted plane diagram
`Diagram.PlaneDiagram.shift`, and a code placed on a plane diagram is placed on the shifted
diagram at the shifted parameters.

## Main definitions

* `Knot.Link.shift`: the link with shifted parameters.

## Main results

* `Knot.Link.carrier_shift`, `Knot.Link.velocityAt_shift`: the points and the velocities.
* `Diagram.PlaneDiagram.IsProjectionOf.shift`: the projection of the shifted link.
* `Diagram.PD.IsMarking.shift`: a placed code on the shifted diagram.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The link `L` with the parameter of its `i`-th component shifted by `c i`: its `i`-th
component is `t ↦ L i (t + c i)`. -/
def shift (L : Link I M n) (c : Fin n → ℝ) : Link I M n :=
  L.reparam (fun i t => t + c i) (fun _ => contDiff_id.add contDiff_const)
    (fun i t => by
      rw [deriv_add_const, deriv_id'']
      exact one_pos)
    (fun i t => by ring)

/-- The components of the shifted link. -/
theorem shift_apply (L : Link I M n) (c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    L.shift c i t = L i (t + c i) := rfl

/-- The shifted link has the points of the link. -/
theorem carrier_shift (L : Link I M n) (c : Fin n → ℝ) : (L.shift c).carrier = L.carrier :=
  L.carrier_reparam _ _ _ _

/-- Shifting the parameters of a link does not change its velocity at any point. -/
theorem velocityAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Link 𝓘(ℝ, F) F n) (c : Fin n → ℝ) (x : F) :
    (L.shift c).velocityAt x = L.velocityAt x := by
  by_cases h : ∃ i s, L i s = x
  · obtain ⟨i, s, rfl⟩ := h
    have h1 : L i s = (L.shift c) i (s - c i) := by rw [shift_apply, sub_add_cancel]
    have h2 : deriv ((L.shift c) i) (s - c i) = deriv (L i) s := by
      have h3 : (L.shift c) i = fun t => L i (t + c i) := rfl
      rw [h3, deriv_comp_add_const, sub_add_cancel]
    rw [L.velocityAt_apply]
    conv_lhs => rw [h1]
    rw [(L.shift c).velocityAt_apply, h2]
  · have h' : ¬ ∃ j s, (L.shift c) j s = x := fun ⟨j, s, hjs⟩ => h ⟨j, s + c j, hjs⟩
    rw [Link.velocityAt, dif_neg h', Link.velocityAt, dif_neg h]

end Link

end Knot

namespace Diagram

/-- Shifting both parameters back does not change which parameter points are the same point. -/
theorem sameParam_sub_iff {n : ℕ} (c : Fin n → ℝ) {i j : Fin n} {s t : ℝ} :
    SameParam i j (s - c i) (t - c j) ↔ SameParam i j s t := by
  have h := PlaneDiagram.sameParam_add_iff c (i := i) (j := j) (s := s - c i) (t := t - c j)
  rw [sub_add_cancel, sub_add_cancel] at h
  exact h.symm

namespace PlaneDiagram

variable {n : ℕ}

/-- The shifted diagram of a link is the vertical projection of the shifted link. -/
theorem IsProjectionOf.shift {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (c : Fin n → ℝ) : (D.shift c).IsProjectionOf (L.shift c) :=
  ⟨fun i t => h.1 i (t + c i), fun i j s t he hne =>
    h.2 i j (s + c i) (t + c j) he fun hs => hne ((sameParam_add_iff c).1 hs)⟩

end PlaneDiagram

/-- A code placed on a plane diagram is placed on the diagram with shifted parameters, every
dart on the same component and at the parameter shifted back. -/
theorem PD.IsMarking.shift {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
    {comp : P.Dart → Fin n} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par)
    (c : Fin n → ℝ) : P.IsMarking o (D.shift c) comp (fun d => par d - c (comp d)) := by
  have e : ∀ d, (D.shift c) (comp d) (par d - c (comp d)) = D (comp d) (par d) := fun d => by
    rw [PlaneDiagram.shift_apply, sub_add_cancel]
  have e' : ∀ d, deriv ((D.shift c) (comp d)) (par d - c (comp d)) =
      deriv (D (comp d)) (par d) := fun d => by
    have h3 : (D.shift c) (comp d) = fun t => D (comp d) (t + c (comp d)) := rfl
    rw [h3, deriv_comp_add_const, sub_add_cancel]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun d => ⟨(h1 d).1, ?_⟩, fun x => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, ?_,
    fun d hd => ?_, ?_⟩
  · show par (P.opp d) - c (comp (P.opp d)) = par d - c (comp d)
    rw [(h1 d).1, (h1 d).2]
  · show (D.shift c) (comp (x, 0)) (par (x, 0) - c (comp (x, 0))) =
      (D.shift c) (comp (x, 1)) (par (x, 1) - c (comp (x, 1)))
    rw [e, e]
    exact (h2 x).1
  · exact fun hs => (h2 x).2 ((sameParam_sub_iff c).1 hs)
  · rw [h3 x, PlaneDiagram.shift_isOver_iff, sub_add_cancel]
  · show o.out (x, 0) = o.out (x, 1) ↔
      0 < planeDet (deriv ((D.shift c) (comp (x, 0))) (par (x, 0) - c (comp (x, 0))))
        (deriv ((D.shift c) (comp (x, 1))) (par (x, 1) - c (comp (x, 1))))
    rw [e', e']
    exact h4 x
  · rw [PlaneDiagram.crossings_shift]
    have hf : (fun x : P.Crossing => (D.shift c) (comp (x, 0)) (par (x, 0) - c (comp (x, 0)))) =
        fun x => D (comp (x, 0)) (par (x, 0)) := funext fun x => e (x, 0)
    rw [hf]
    exact h5
  · obtain ⟨δ, hδ, hs, hθ⟩ := h6 d hd
    refine ⟨δ, hδ, ?_, fun θ hθ' => ?_⟩
    · obtain ⟨hc, k, hk⟩ := hs
      refine ⟨hc, k, ?_⟩
      show par (P.edge d) - c (comp (P.edge d)) - (par d - c (comp d) + δ) = k * (2 * Real.pi)
      rw [hc]
      linarith
    · show (D.shift c) (comp d) (par d - c (comp d) + θ) ∉ (D.shift c).crossings
      rw [PlaneDiagram.crossings_shift, PlaneDiagram.shift_apply]
      have : par d - c (comp d) + θ + c (comp d) = par d + θ := by ring
      rw [this]
      exact hθ θ hθ'
  · rw [h7]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [PlaneDiagram.crossings_shift]
    constructor
    · intro hi t
      exact hi (t + c i)
    · intro hi t
      have := hi (t - c i)
      rwa [PlaneDiagram.shift_apply, sub_add_cancel] at this

end Diagram
