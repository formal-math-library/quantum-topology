/-
Limits of discs with two positive ends and one parameter: buildings of at most two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoLevels

/-!
# Discs with two positive ends and one parameter

If the degrees of a disc with two positive ends differ by at most two, sequences of such discs
converge to buildings of at most two levels.

## Main results

* `KnotContact.Compactness.IsSetting.nonempty_starLimit_of_sides`: the theorem.
-/

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {k : ℕ} {a : ℕ → Fin k → ℝ} {c : ι} {e : Fin k → ι}

/-- **Discs with two positive ends and one parameter.**  If every disc that is no cylinder, with
positive ends at infinity or at a puncture with sides, has a top of larger degree than its other
ends together, discs with two positive ends whose degrees differ by at most two converge to
buildings of at most two levels. -/
theorem IsSetting.nonempty_starLimit_of_sides (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀)
    (hL₁ : IsLagrangianCone L₁) (hL : Disjoint L₀ L₁) {deg : ι → ℤ}
    (hdeg : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e w →
      (0 < V.action c ∧ (∀ i, 0 < V.action (e i)) ∨ ∃ i, HasSides V L₀ L₁ b e i w) →
        (m = 1 → ∑ i, V.action (e i) < V.action c) → ∑ i, deg (e i) < deg c)
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (hc : 0 < V.action c) {i₀ : Fin k} (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n))
    (hi : deg c ≤ ∑ i, deg (e i) + 2) :
    Nonempty (StarLimit 𝒯 L R V T a u c e) := by
  obtain ⟨φ, ρ, r, hφ, hB, hi₀⟩ := h.exists_isBuilding_of_sides hL₀ hL₁ hL ha hu hs
  obtain ⟨D, hD⟩ := IsSidedDegree.exists_hasTwoLevels hdeg h hL₀ hL₁ hB hi₀
    (fun i hi' he => hc.not_gt (he ▸ hi' i₀ ▸ hi₀.action_neg)) hi
  exact D.nonempty_starLimit h ha hu hφ hD

end KnotContact.Compactness
