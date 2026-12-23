/-
Two links with the standard diagram of the Whitehead link are isotopic.
-/
import Canon.Lemmas.Diagram.NumberedUnique.Marking
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Knot.WhiteheadLink.Code

/-!
# The symmetries of the Whitehead link

Links with the standard diagram of the Whitehead link are isotopic, whatever the numbers and the
directions of their components are.  Half a turn about the crossing of one component with itself
carries the standard diagram to itself; it reverses this component and keeps the direction of the
other one.  After a curl has been added and a strand has been pulled across a crossing, each
component crosses itself once, and half a turn exchanges the two components.

## Main results

* `Knot.WhiteheadLink.isotopicB_of_isDiagramOf`: one diagram, one link, with all symmetries.
-/

open Diagram Diagram.PD Hyperbolic.IsWhiteheadStructure
open scoped Manifold

namespace Knot.WhiteheadLink

/-! ### A diagram that is the same for both components -/

/-- The table of the arcs of the standard diagram with a curl added. -/
def curlArcs : Fin 6 → Fin 4 → Fin 6 × ZMod 4 :=
  ![![(2, 3), (5, 3), (1, 1), (3, 0)], ![(3, 1), (0, 2), (2, 1), (4, 0)],
    ![(4, 1), (1, 2), (5, 0), (0, 0)], ![(0, 3), (1, 0), (4, 3), (4, 2)],
    ![(1, 3), (2, 0), (3, 3), (3, 2)], ![(2, 2), (5, 2), (5, 1), (0, 1)]]

/-- The standard diagram with a curl added. -/
def curled (b : Bool) : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 6 × ZMod 4 => curlArcs d.1 d.2) :=
    ⟨isPlanarPairing_of_table (by decide)
      [0, 1, 2, 3, 4, 3, 2, 5, 0, 5, 2, 1, 0, 3, 4, 6, 4, 5, 0, 6, 1, 2, 7, 2]
      [0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 2, 2, 3, 1, 1, 0, 2, 1, 2, 1, 1, 3, 0, 4]
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3), (3, 3), (5, 2)]
      [0, 1, 3, 0, 0, 3] [0, 1, 1, 1, 2, 1] (by decide +kernel)⟩
  ⟨6, fun d => curlArcs d.1 d.2, by decide, by decide, PD.overOfOdd fun _ => !b,
    PD.overOfOdd_rot _, 0⟩

/-- The table of the arcs of the diagram in which each component crosses itself once. -/
def evenArcs : Fin 6 → Fin 4 → Fin 6 × ZMod 4 :=
  ![![(1, 2), (2, 2), (2, 1), (5, 1)], ![(3, 1), (2, 3), (0, 0), (4, 0)],
    ![(5, 2), (0, 2), (0, 1), (1, 1)], ![(5, 3), (1, 0), (4, 3), (4, 2)],
    ![(1, 3), (5, 0), (3, 3), (3, 2)], ![(4, 1), (0, 3), (2, 0), (3, 0)]]

/-- A diagram of the Whitehead link in which each component crosses itself once. -/
def even (b : Bool) : PD :=
  haveI : Fact (IsPlanarPairing fun d : Fin 6 × ZMod 4 => evenArcs d.1 d.2) :=
    ⟨isPlanarPairing_of_table (by decide)
      [0, 1, 2, 3, 4, 5, 1, 0, 5, 3, 2, 1, 6, 5, 4, 7, 4, 0, 6, 7, 6, 0, 3, 5]
      [0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 1, 1, 0, 3, 1, 0, 2, 2, 2, 1, 1, 3, 1, 2]
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (3, 0), (3, 3)]
      [0, 2, 1, 1, 0, 1] [0, 1, 1, 2, 2, 1] (by decide +kernel)⟩
  ⟨6, fun d => evenArcs d.1 d.2, by decide, by decide, PD.overOfOdd fun _ => !b,
    PD.overOfOdd_rot _, 0⟩

/-- The crossings of the standard diagram among those of the diagram with a curl. -/
def old : (b : Bool) → (standard b).Crossing → (curled b).Crossing
  | true => (Fin.castSucc : Fin 5 → Fin 6)
  | false => (Fin.castSucc : Fin 5 → Fin 6)

/-- A curl is added to the standard diagram. -/
theorem isReidemeisterMove_curled (b : Bool) : (standard b).IsReidemeisterMove (curled b) := by
  refine Or.inl (Or.inl ?_)
  cases b
  · exact ⟨false, ((5 : Fin 6), 1), by decide, by decide, old false, 0, by decide⟩
  · exact ⟨true, ((5 : Fin 6), 1), by decide, by decide, old true, 0, by decide⟩

/-- A strand is pulled across a crossing. -/
theorem isReidemeisterMove_even (b : Bool) : (curled b).IsReidemeisterMove (even b) := by
  refine Or.inr (Or.inr (Or.inl ?_))
  cases b <;>
  exact ⟨((0 : Fin 6), 0), ((5 : Fin 6), 3), ((2 : Fin 6), 2), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, rfl, Equiv.refl (Fin 6), 0, by decide, by decide⟩

/-! ### The two half turns -/

variable {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}

/-- The darts of a code are parted by the two components that it draws. -/
theorem comp_eq_iff {P : PD} {o : P.Orientation} {D : PlaneDiagram 2} {comp : P.Dart → Fin 2}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) {part : P.Dart → Bool}
    (he : ∀ d, part (P.edge d) = part d) (hp : ∀ d, part (P.opp d) = part d) {a b : P.Dart}
    (hab : part a ≠ part b) (d d' : P.Dart) : comp d = comp d' ↔ part d = part d' := by
  have h1 : ∀ {d d'}, comp d = comp d' → part d = part d' := fun {d d'} h =>
    (StateCircles.circleSetoid_le (r := Setoid.ker part) (fun x => (he x).symm)
      fun x => (hp x).symm) (hm.rel_of_comp_eq h)
  refine ⟨h1, fun h => by_contra fun hne => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, part x ≠ part d := by
    by_cases h2 : part a = part d
    · exact ⟨b, fun h3 => hab (h2.trans h3.symm)⟩
    · exact ⟨a, h2⟩
  have h3 : comp x ≠ comp d := fun h4 => hx (h1 h4)
  have h5 : comp x ≠ comp d' := fun h4 => hx ((h1 h4).trans h.symm)
  omega

/-- The order of two reversals does not matter. -/
theorem reorient_comm (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    (ε δ : Fin 2 → Bool) : (L.reorient ε).reorient δ = (L.reorient δ).reorient ε := by
  simp only [Link.reorient_reorient, Bool.xor_comm]

/-- Renumbering after a reversal. -/
theorem reorient_reindex (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    (ε : Fin 2 → Bool) (σ : Equiv.Perm (Fin 2)) :
    (L.reorient ε).reindex σ = (L.reindex σ).reorient fun i => ε (σ i) := by
  rw [Link.reindex_reorient]
  simp

/-- Half a turn that keeps the two components of a code and reverses one of them. -/
theorem exists_isotopicB_reorient {P : PD} {e : P.Crossing ≃ P.Crossing} {r : P.Crossing → ZMod 4}
    (φ : P.IsIsoVia P e r) (o : P.Orientation) {part : P.Dart → Bool} {a b : P.Dart}
    (ha : part a = true) (hb : part b = false) (he : ∀ d, part (P.edge d) = part d)
    (hp : ∀ d, part (P.opp d) = part d) (hφ : ∀ d, part (φ.dartEquiv.symm d) = part d)
    (ho : ∀ d, o.out d = (o.out (φ.dartEquiv.symm d) != part d))
    (h : ∃ o, P.IsDiagramOf o L) : ∃ i, L.IsotopicB (L.reorient fun j => decide (j = i)) := by
  obtain ⟨_, hL⟩ := h
  obtain ⟨ε, D, ⟨comp, par, hm⟩, hD⟩ := hL.exists_reorient o
  have hc := comp_eq_iff hm he hp (a := a) (b := b) (by simp [ha, hb])
  obtain ⟨σ, hσ, h1⟩ := hm.exists_isotopicB_reorient (φ.isMarking hm) hD hD
    (fun j => decide (j = comp a)) fun d => by
      rw [IsIsoVia.mapOrientation_out_apply, ho d]
      simp only [hc, hφ, ha, Bool.decide_eq_true]
  have hne : comp a ≠ comp b := by simp [hc, ha, hb]
  obtain rfl : σ = 1 := Equiv.ext fun j => by
    obtain rfl | rfl : j = comp a ∨ j = comp b := by omega
    exacts [(hσ a).trans ((hc _ _).2 (hφ a)), (hσ b).trans ((hc _ _).2 (hφ b))]
  have h2 := h1.reorient ε
  rw [Link.reindex_one, Link.reorient_reorient_self, reorient_comm L ε,
    Link.reorient_reorient_self] at h2
  exact ⟨_, h2⟩

/-- Half a turn that exchanges the two components of a code. -/
theorem exists_isotopicB_reindex {P : PD} {e : P.Crossing ≃ P.Crossing} {r : P.Crossing → ZMod 4}
    (φ : P.IsIsoVia P e r) (o : P.Orientation) {part : P.Dart → Bool} (a : P.Dart)
    (he : ∀ d, part (P.edge d) = part d) (hp : ∀ d, part (P.opp d) = part d)
    (hφ : ∀ d, part (φ.dartEquiv.symm d) = !part d) (ho : ∀ d, o.out d = o.out (φ.dartEquiv.symm d))
    (h : ∃ o, P.IsDiagramOf o L) :
    ∃ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Bool), (∀ i, σ i ≠ i) ∧
      L.IsotopicB ((L.reindex σ).reorient ε) := by
  obtain ⟨_, hL⟩ := h
  obtain ⟨ε, D, ⟨comp, par, hm⟩, hD⟩ := hL.exists_reorient o
  have hc := comp_eq_iff hm he hp (a := a) (b := φ.dartEquiv.symm a) (by simp [hφ])
  obtain ⟨σ, hσ, h1⟩ := hm.exists_isotopicB_reorient (φ.isMarking hm) hD hD (fun _ => false)
    fun d => by rw [IsIsoVia.mapOrientation_out_apply, ← ho d, Bool.bne_false]
  have hne : ∀ d, σ (comp d) ≠ comp d := fun d => by simp [hσ, hc, hφ]
  refine ⟨σ, fun i => xor (ε (σ i)) (ε i), fun i => ?_, ?_⟩
  · have h2 := hne a
    have h3 : comp (φ.dartEquiv.symm a) ≠ comp a := by simp [hc, hφ]
    obtain rfl | rfl : i = comp a ∨ i = comp (φ.dartEquiv.symm a) := by omega
    exacts [hne _, hne _]
  · have h2 := h1.reorient ε
    rw [Link.reorient_false, Link.reorient_reorient_self] at h2
    rwa [reorient_reindex, Link.reorient_reorient] at h2

/-- Half a turn of the standard diagram reverses the component that crosses itself. -/
theorem exists_isotopicB_reorient_of_isDiagramOf {b : Bool}
    (h : ∃ o, (standard b).IsDiagramOf o L) :
    ∃ i, L.IsotopicB (L.reorient fun j => decide (j = i)) := by
  cases b <;>
  exact exists_isotopicB_reorient (e := (Equiv.swap 0 4 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)))
    (r := (![2, 2, 0, 0, 2] : Fin 5 → ZMod 4)) ⟨rfl, by decide, by decide⟩
    ⟨fun d => decide (d.2 = 0 ∨ d.2 = (![1, 1, 1, 3, 3] : Fin 5 → ZMod 4) d.1), by decide,
      by decide, fun k => k.elim0⟩
    (part := fun d => (![![true, false, true, false], ![true, true, true, true],
      ![false, true, false, true], ![false, true, false, true],
      ![true, false, true, false]] : Fin 5 → Fin 4 → Bool) d.1 d.2)
    (a := ((0 : Fin 5), 0)) (b := ((0 : Fin 5), 1)) rfl rfl (by decide) (by decide) (by decide)
    (by decide) h

/-- Half a turn of the other diagram exchanges the two components. -/
theorem exists_isotopicB_reindex_of_isDiagramOf {b : Bool}
    (h : ∃ o, (standard b).IsDiagramOf o L) :
    ∃ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → Bool), (∀ i, σ i ≠ i) ∧
      L.IsotopicB ((L.reindex σ).reorient ε) := by
  have h' := (Checks.CodeMoves.exists_isDiagramOf_iff_of_isReidemeisterMove
    (isReidemeisterMove_even b)).1 ((Checks.CodeMoves.exists_isDiagramOf_iff_of_isReidemeisterMove
      (isReidemeisterMove_curled b)).1 h)
  cases b <;>
  exact exists_isotopicB_reindex
    (e := (Equiv.swap 0 2 * Equiv.swap 1 5 * Equiv.swap 3 4 : Equiv.Perm (Fin 6))) (r := 0)
    ⟨rfl, by decide, by decide⟩
    ⟨fun d => decide (d.2 = 0 ∨ d.2 = (![1, 1, 1, 3, 3, 1] : Fin 6 → ZMod 4) d.1), by decide,
      by decide, fun k => k.elim0⟩
    (part := fun d => (![![true, false, true, false], ![true, true, true, true],
      ![false, true, false, true], ![false, true, false, true], ![true, false, true, false],
      ![false, false, false, false]] : Fin 6 → Fin 4 → Bool) d.1 d.2)
    ((0 : Fin 6), 0) (by decide) (by decide) (by decide) (by decide) h'

/-- **One diagram, one link.**  Two links with the standard diagram of the Whitehead link are
isotopic, whatever the numbers and the directions of their components are. -/
theorem isotopicB_of_isDiagramOf {b : Bool} (h : ∃ o, (standard b).IsDiagramOf o L)
    (h' : ∃ o, (standard b).IsDiagramOf o L') : L.IsotopicB L' := by
  obtain ⟨i, hi⟩ := exists_isotopicB_reorient_of_isDiagramOf h
  obtain ⟨σ, ε, hσ, hs⟩ := exists_isotopicB_reindex_of_isDiagramOf h
  -- each component may be reversed
  have h1 : ∀ j, L.IsotopicB (L.reorient fun k => decide (k = j)) := fun j => by
    by_cases hj : j = i
    · exact hj ▸ hi
    · have h2 := (hi.reindex σ).reorient ε
      have h3 : (fun k => decide (σ k = i)) = fun k => decide (k = j) := funext fun k => by
        have := hσ k
        exact decide_eq_decide.2 (by omega)
      rw [reorient_reindex, h3, reorient_comm] at h2
      exact hs.trans (h2.trans (hs.symm.reorient _))
  have h2 : ∀ δ, L.IsotopicB (L.reorient δ) := fun δ => by
    have h3 : ∀ (c : Bool) (j : Fin 2), L.IsotopicB (L.reorient fun k => c && decide (k = j)) :=
      fun c j => by
        cases c
        · simpa using .refl L
        · simpa using h1 j
    have h4 := (h3 (δ 1) 1).trans ((h3 (δ 0) 0).reorient _)
    rw [Link.reorient_reorient] at h4
    convert h4 using 2
    funext k
    fin_cases k <;> simp
  obtain ⟨o, hL⟩ := h
  obtain ⟨o', hL'⟩ := h'
  obtain ⟨δ, hδ⟩ := hL.exists_reorient o'
  obtain ⟨τ, hτ⟩ := hδ.equivalent hL'
  refine .trans ?_ hτ
  by_cases h3 : τ = 1
  · rw [h3, Link.reindex_one]
    exact h2 δ
  · have h4 : ∀ σ τ : Equiv.Perm (Fin 2), (∀ i, σ i ≠ i) → τ ≠ 1 → τ = σ := by decide
    have h5 := hs.reorient ε
    rw [Link.reorient_reorient_self] at h5
    exact h4 σ τ hσ h3 ▸ (h2 ε).trans (h5.trans ((h2 δ).reindex σ))

/-- Two links of the 3-sphere with the standard diagram of the Whitehead link are isotopic. -/
theorem isotopicB_of_isDiagramOfSphere {b : Bool}
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h : ∃ o, (standard b).IsDiagramOfSphere o K) (h' : ∃ o, (standard b).IsDiagramOfSphere o K') :
    K.IsotopicB K' := by
  obtain ⟨o, L, hK, hL⟩ := h
  obtain ⟨o', L', hK', hL'⟩ := h'
  exact hK.trans ((isotopicB_of_isDiagramOf ⟨o, hL⟩ ⟨o', hL'⟩).toSphere.trans hK'.symm)

end Knot.WhiteheadLink
