/-
Discs with two positive ends converge to buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeads

/-!
# Discs with two positive ends

A sequence of discs with a positive end at infinity and another one at a puncture has a subsequence
that converges to a building.

## Main results

* `KnotContact.Compactness.IsSetting.exists_isBuilding_of_sides`: a subsequence converges.
-/

open Filter Set

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {k : ℕ} {a : ℕ → Fin k → ℝ} {c : ι} {e : Fin k → ι}

/-- Discs with two positive ends converge to a building, up to a subsequence. -/
theorem IsSetting.exists_isBuilding_of_sides (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀)
    (hL₁ : IsLagrangianCone L₁) (hL : Disjoint L₀ L₁) (ha : ∀ n, StrictMono (a n))
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) {i₀ : Fin k}
    (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n)) :
    ∃ (φ : ℕ → ℕ) (ρ : ℕ → ℝ) (r : ℕ → Fin k → ℝ), StrictMono φ ∧
      IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) (fun _ => 0) ρ c (fun n => a (φ n))
        r e ∧
      IsTwoHeaded V L₀ L₁ (fun n => u (φ n)) (fun _ => 0) ρ (fun n => a (φ n)) r e i₀ := by
  have h0 (n : ℕ) : ∃ e' : ℝ → ι, (∀ i, e' (a n i) = e i) ∧
      HasCylinderEnds (T n) L R V (Finset.univ.image (a n)) c e' (u n) := by
    obtain ⟨-, Z, e', hZ, he', hw⟩ := (hu n).2
    obtain rfl : Finset.univ.image (a n) = Z := Finset.coe_injective (by simpa using hZ)
    exact ⟨e', he', hw⟩
  choose e' he' hw using h0
  obtain ⟨ρ, r, hc, -⟩ := IsCluster.of_isDisc (fun n => (hu n).1) ha he' hw
  have hsplit : HasSplitEdges L₀ L₁ u (fun _ => 0) ρ a r i₀ := .of_forall fun n s _ hsr => by
    have h1 : ∀ i, s ≠ a n i := fun i hi => by
      have h2 := hsr i
      rw [hi, sub_self, abs_zero] at h2
      exact (hc.size_pos n i).not_ge h2
    exact ⟨fun h2 => (hs n).right s h2 h1, fun h2 => (hs n).left s h2 h1⟩
  obtain ⟨φ, hφ, hB⟩ := hc.exists_isBuilding_of_neg h (hs 0).action_neg (hs 0).action_pos hL₀ hL₁ hL
    hsplit
  exact ⟨φ, fun n => ρ (φ n), fun n => r (φ n), hφ, hB, (hs 0).action_neg, (hs 0).action_pos,
    hφ.tendsto_atTop.eventually hsplit⟩

end KnotContact.Compactness
