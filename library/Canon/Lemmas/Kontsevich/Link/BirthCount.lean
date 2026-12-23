/-
The numbers of critical points of the components of a link on the two sides of a birth.
-/
import Canon.Lemmas.Kontsevich.Link.Window
import Canon.Lemmas.Kontsevich.Invariance.BirthCount

/-!
# The numbers of critical points at a birth on a link

A step between links is, on each component, a step between knots, so links joined by steps have
the same number of critical points of the height on each component
(`Kontsevich.LinkInvariance.MorseJoined.numCritical_eq`).  At a birth on the component `i`, a
link that is joined by steps to the link `F u` of the side of the pair and is a modification,
inside the window, of the link `F v` of the other side shows that the component `i` gains two
critical points, by the count for knots applied to it, and that the other components keep
their numbers of critical points (`Kontsevich.LinkInvariance.numCritical_eq_add_two_of_hybrid`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

variable {k : ℕ}

/-- The components of two links one step apart are knots one step apart. -/
theorem MorseStep.component {L L' : Link3 k} (h : MorseStep L L') (i : Fin k) :
    Invariance.MorseStep (L.component i) (L'.component i) := by
  obtain ⟨G, a, b, S, hG, hab, rfl, rfl, hM, hS⟩ := h
  exact ⟨fun u => (G u).component i, a, b, S, hG.component i, hab, rfl, rfl,
    fun u hu => isMorse_component (hM u hu) i, fun u hu huS => (hS u hu huS).component i⟩

/-- The components of two links joined by steps are knots joined by steps. -/
theorem MorseJoined.component {L L' : Link3 k} (h : MorseJoined L L') (i : Fin k) :
    Invariance.MorseJoined (L.component i) (L'.component i) := by
  induction h with
  | rel x y h => exact (h.component i).joined
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Links joined by steps have the same number of critical points of the height on each
component. -/
theorem MorseJoined.numCritical_eq {L L' : Link3 k} (h : MorseJoined L L') (i : Fin k) :
    numCritical L i = numCritical L' i :=
  (h.component i).numCritical_eq

/-- Along a smooth family of Morse links over an interval of times the number of critical points
of the height on each component does not change. -/
theorem numCritical_eq_of_isMorse_family {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {a b : ℝ}
    (hab : a ≤ b) (hM : ∀ u ∈ Icc a b, (F u).IsMorse) (j : Fin k) :
    numCritical (F a) j = numCritical (F b) j :=
  Invariance.numCritical_eq_of_isMorse_family (hF.component j) hab
    fun u hu => isMorse_component (hM u hu) j

/-- **The count at a birth on a link.**  Let `u` be a time on the side of the pair and `v` a time
on the other side, both in the range of a window of the birth on the component `i`, and let the
link `L₁` be joined by steps to `F u`, be a modification of the Morse link `F v` inside the
window, coincide on the component `i` with `F u` on the inner half of the window, and have no
critical point of the height on the collar.  Then the component `i` of `F u` has two more
critical points than that of `F v`, and the other components have as many critical points in
`F u` as in `F v`. -/
theorem numCritical_eq_add_two_of_hybrid {F : ℝ → Link3 k} {e : ℝ} {i : Fin k}
    {s₀ r ρ ν₀ ν₁ d c η : ℝ} (hW : IsFoldWindow F e i s₀ r ρ ν₀ ν₁ d c η) {u v : ℝ}
    (hu : |u - e| ≤ ρ) (hv : |v - e| ≤ ρ) (hub : (u - e) * birthSign F e i s₀ < 0)
    (hvb : 0 < (v - e) * birthSign F e i s₀) (hMv : (F v).IsMorse) {L₁ : Link3 k}
    (hstep : MorseJoined (F u) L₁) {μ₀ μ₁ κ c₀ η' : ℝ}
    (hmod : IsWindowModif (F v) L₁ i s₀ r μ₀ μ₁ κ c₀ η')
    (hin : ∀ s, |s - s₀| ≤ r / 2 → L₁ i s = F u i s)
    (hcol : ∀ s, r / 2 ≤ |s - s₀| → |s - s₀| ≤ r →
      0 < iteratedDeriv 3 ((F e).height i) s₀ * deriv (L₁.height i) s) :
    numCritical (F u) i = numCritical (F v) i + 2 ∧
      ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j := by
  refine ⟨Invariance.numCritical_eq_add_two_of_hybrid hW.fold hu hv hub hvb
    (isMorse_component hMv i) (hstep.component i) hmod.modif hin hcol, fun j hj => ?_⟩
  have hheight : L₁.height j = (F v).height j := by
    funext s
    change L₁ j s 2 = F v j s 2
    rw [hmod.eq_other j hj s]
  rw [hstep.numCritical_eq j, numCritical, numCritical, hheight]

end LinkInvariance

end Kontsevich

end
