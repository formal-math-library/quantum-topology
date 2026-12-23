/-
Diagrams that are switched sides of a standard third move inside the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveSides
import Canon.Lemmas.FloerLinks.TangleMaps.Basic
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Agree

/-!
# Switched sides

A diagram is a switched side when, switched at some of the three crossings in the disc, it is a
side of the standard positive third move there.  The switched crossings are exactly the negative
ones, switching one of them with a crossing outside gives the side switched there, and twins of
diagrams that agree outside still agree there.

* `KhovanovStudies.LasagnaBraid.IsSwitchedSide`: switched sides, with the signs of their crossings.
* `KhovanovStudies.LasagnaBraid.IsSwitchedSide.twin`: the twins of switched sides.
* `KhovanovStudies.LasagnaBraid.agreeOutside_twins`: twins agree outside.
-/

open GlFoam FoamCat FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

namespace KhovanovStudies.LasagnaBraid

variable {l : Bool} {w : Fin 3 → Bool} {E F : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}

/-- The crossings `m + i` with `w i`. -/
def switchedPlaces (E : DrawnDiagram) (m : ℕ) (w : Fin 3 → Bool) : Finset (Fin E.numCrossings) :=
  Finset.univ.filter fun c => ∃ i : Fin 3, (c : ℕ) = m + i ∧ w i = true

/-- Membership at a crossing inside. -/
theorem mem_switchedPlaces {c : Fin E.numCrossings} {i : Fin 3} (hc : (c : ℕ) = m + i) :
    c ∈ switchedPlaces E m w ↔ w i = true := by
  simp only [switchedPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun h => ⟨i, hc, h⟩⟩
  rintro ⟨j, hj, h⟩
  obtain rfl : i = j := Fin.ext (by omega)
  exact h

/-- The switched crossings are inside. -/
theorem le_of_mem_switchedPlaces {c : Fin E.numCrossings} (hc : c ∈ switchedPlaces E m w) :
    m ≤ (c : ℕ) := by
  obtain ⟨i, hi, -⟩ := (Finset.mem_filter.1 hc).2
  omega

/-- **Switched side.**  Switched at the crossings `m + i` with `w i`, the diagram is in the disc a
side of the standard third move. -/
def IsSwitchedSide (l : Bool) (w : Fin 3 → Bool) (E : DrawnDiagram) (m : ℕ) : Prop :=
  SameInside (side l) (switchAt E (switchedPlaces E m w)) disc 0 m

/-- Three crossings are inside. -/
theorem IsSwitchedSide.numCrossings (h : IsSwitchedSide l w E m) : E.numCrossings = m + 3 :=
  numCrossings_side (E := switchAt E (switchedPlaces E m w)) h

/-- The crossings inside are numbered `m`, `m + 1` and `m + 2`. -/
theorem IsSwitchedSide.exists_place (h : IsSwitchedSide l w E m) {c : Fin E.numCrossings}
    (hc : m ≤ (c : ℕ)) : ∃ i : Fin 3, (c : ℕ) = m + i :=
  ⟨⟨c - m, by have := c.isLt; have := h.numCrossings; omega⟩, by
    show (c : ℕ) = m + ((c : ℕ) - m); omega⟩

/-- The negative crossings inside are the switched ones. -/
theorem IsSwitchedSide.isPositive_iff (h : IsSwitchedSide l w E m) {c : Fin E.numCrossings}
    {i : Fin 3} (hc : (c : ℕ) = m + i) : E.IsPositive c ↔ w i = false := by
  have hp := (node_side (E := switchAt E (switchedPlaces E m w)) h i).2
  have e : splitSide (E := switchAt E (switchedPlaces E m w)) h (.inr i) = c :=
    Fin.ext ((val_splitSide_inr _ i).trans hc.symm)
  rw [e, isPositive_switchAt] at hp
  cases hw : w i
  · rw [if_neg (by rw [mem_switchedPlaces hc, hw]; exact Bool.false_ne_true)] at hp
    exact iff_of_true hp rfl
  · rw [if_pos ((mem_switchedPlaces hc).2 hw)] at hp
    exact iff_of_false hp (by simp)

/-- **The signs inside.** -/
theorem IsSwitchedSide.crossingSign (h : IsSwitchedSide l w E m) {c : Fin E.numCrossings}
    {i : Fin 3} (hc : (c : ℕ) = m + i) : E.crossingSign c = if w i then -1 else 1 := by
  have hp := h.isPositive_iff hc
  cases hw : w i <;> simp [DrawnDiagram.crossingSign, hp, hw]

/-- A switched side passes to a diagram that is the same inside. -/
theorem IsSwitchedSide.of_sameInside (h : IsSwitchedSide l w E m)
    (hs : SameInside E F disc m m') : IsSwitchedSide l w F m' :=
  FloerLinks.TangleMaps.sameInside_trans h
    (sameInside_switchAt hs fun c c' hmc he => by
      obtain ⟨i, hi⟩ := h.exists_place hmc
      rw [mem_switchedPlaces hi, mem_switchedPlaces (c := c') (i := i) (by omega)])

/-- **Twins of switched sides.**  Switched at a crossing inside and one outside, a switched side
is the side switched there. -/
theorem IsSwitchedSide.twin (h : IsSwitchedSide l w E m) {x y : Fin E.numCrossings} {i : Fin 3}
    (hx : (x : ℕ) = m + i) (hy : (y : ℕ) < m) :
    IsSwitchedSide l (Function.update w i (!w i)) (switchAt E {x, y}) m := by
  refine FloerLinks.TangleMaps.sameInside_trans h
    ⟨rfl, rfl, fun (c : Fin E.numCrossings) (c' : Fin E.numCrossings) hmc he => ?_⟩
  obtain rfl : c = c' := Fin.ext (by omega)
  obtain ⟨j, hj⟩ := h.exists_place hmc
  have hpair : c ∈ ({x, y} : Finset _) ↔ j = i := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Fin.ext (by omega)
      · omega
    · rintro rfl
      exact .inl (Fin.ext (by omega))
  set E' := switchAt E {x, y}
  have hQ := mem_switchedPlaces (w := w) hj
  have hQ' := mem_switchedPlaces (E := E') (w := Function.update w i (!w i)) hj
  suffices key : (switchAt E (switchedPlaces E m w)).overEdge c =
        (switchAt E' (switchedPlaces E' m (Function.update w i (!w i)))).overEdge c ∧
      (switchAt E (switchedPlaces E m w)).underEdge c =
        (switchAt E' (switchedPlaces E' m (Function.update w i (!w i)))).underEdge c from
    ⟨congrArg E.tail key.1, congrArg E.head key.1, congrArg E.tail key.2, congrArg E.head key.2⟩
  by_cases hji : j = i
  · obtain ⟨ho, hu⟩ := switchAt_of_mem (D := E) (hpair.2 hji)
    subst hji
    rw [Function.update_self] at hQ'
    cases hw : w j
    · have h₁ := switchAt_of_notMem (mt hQ.1 (by simp [hw]))
      have h₂ := switchAt_of_mem (hQ'.2 (by simp [hw]))
      rw [hw] at h₂
      exact ⟨h₁.1.trans (hu.symm.trans h₂.1.symm), h₁.2.trans (ho.symm.trans h₂.2.symm)⟩
    · have h₁ := switchAt_of_mem (hQ.2 hw)
      have h₂ := switchAt_of_notMem (mt hQ'.1 (by simp [hw]))
      rw [hw] at h₂
      exact ⟨h₁.1.trans (ho.symm.trans h₂.1.symm), h₁.2.trans (hu.symm.trans h₂.2.symm)⟩
  · obtain ⟨ho, hu⟩ := switchAt_of_notMem (D := E) (mt hpair.1 hji)
    rw [Function.update_of_ne hji] at hQ'
    by_cases hw : w j = true
    · have h₁ := switchAt_of_mem (hQ.2 hw)
      have h₂ := switchAt_of_mem (hQ'.2 hw)
      exact ⟨h₁.1.trans (hu.symm.trans h₂.1.symm), h₁.2.trans (ho.symm.trans h₂.2.symm)⟩
    · have h₁ := switchAt_of_notMem (mt hQ.1 hw)
      have h₂ := switchAt_of_notMem (mt hQ'.1 hw)
      exact ⟨h₁.1.trans (ho.symm.trans h₂.1.symm), h₁.2.trans (hu.symm.trans h₂.2.symm)⟩

/-- A crossing that is kept outside has one sign. -/
theorem crossingSign_eq_of_agreeOutside (h : AgreeOutside E F U m) {y : Fin E.numCrossings}
    {y' : Fin F.numCrossings} (hy' : (y' : ℕ) = y) (hy : (y : ℕ) < m) :
    F.crossingSign y' = E.crossingSign y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2.2.2.2.2.2.2.2 y y' hy'.symm hy
  obtain ⟨-, hp⟩ := node_congr h₁ h₂ h₃ h₄
  unfold DrawnDiagram.crossingSign
  split_ifs with a b b <;> first | rfl | exact absurd (hp.2 a) b | exact absurd (hp.1 b) a

/-- **Twins agree outside** when their waiting crossings are one. -/
theorem agreeOutside_twins (h : AgreeOutside E F U m) {x y : Fin E.numCrossings}
    {x' y' : Fin F.numCrossings} (hx : m ≤ (x : ℕ)) (hx' : m ≤ (x' : ℕ))
    (hy' : (y' : ℕ) = y) : AgreeOutside (switchAt E {x, y}) (switchAt F {x', y'}) U m :=
  agreeOutside_switchAt h fun c c' he hlt => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

/-- A switched side from one whose switched crossings are inside. -/
theorem isSwitchedSide_of_sameInside {Q : Finset (Fin E.numCrossings)}
    (hQ : ∀ c ∈ Q, m ≤ (c : ℕ)) (h : SameInside (side l) (switchAt E Q) disc 0 m) :
    ∃ w, IsSwitchedSide l w E m := by
  have hn : E.numCrossings = m + 3 := numCrossings_side (E := switchAt E Q) h
  refine ⟨fun i => decide ((⟨m + i, by omega⟩ : Fin E.numCrossings) ∈ Q), ?_⟩
  suffices e : switchedPlaces E m
      (fun i => decide ((⟨m + i, by omega⟩ : Fin E.numCrossings) ∈ Q)) = Q by
    unfold IsSwitchedSide
    rwa [e]
  ext c
  by_cases hc : m ≤ (c : ℕ)
  · have hi : (c : ℕ) - m < 3 := by have := c.isLt; omega
    rw [mem_switchedPlaces (i := ⟨c - m, hi⟩) (by show (c : ℕ) = m + (c - m); omega),
      decide_eq_true_iff]
    exact iff_of_eq (congrArg (· ∈ Q) (Fin.ext (by show m + ((c : ℕ) - m) = c; omega)))
  · exact iff_of_false (mt le_of_mem_switchedPlaces hc) (mt (hQ c) hc)

end KhovanovStudies.LasagnaBraid
