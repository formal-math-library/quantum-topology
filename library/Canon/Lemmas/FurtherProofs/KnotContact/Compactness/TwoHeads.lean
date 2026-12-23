/-
Compactness for curves with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Building

/-!
# Compactness with two positive ends

## Main results

* `KnotContact.Compactness.IsCluster.exists_isBuilding_of_neg`: compactness with two positive ends.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι}

/-- **Compactness with two positive ends.**  Let one small end of a cluster have negative action, and
let the edges right of it and left of it lie in disjoint parts of the boundary.  A subsequence
converges to a building. -/
theorem IsCluster.exists_isBuilding_of_neg (h : IsSetting 𝒯 L R V) [Finite κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {i₀ : κ} (_ : V.action (e i₀) < 0)
    (hpos : ∀ i ≠ i₀, 0 < V.action (e i)) (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁)
    (hL : Disjoint L₀ L₁) (hside : ∀ᶠ n in atTop, ∀ s : ℝ, |s - x n| ≤ ρ n →
      (∀ i, r n i ≤ |s - p n i|) → (p n i₀ < s → u n s ∈ L₁) ∧ (s < p n i₀ → u n s ∈ L₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n))
      (fun n => x (φ n)) (fun n => ρ (φ n)) c (fun n => p (φ n)) (fun n => r (φ n)) e := by
  have heq : ∀ i, V.action (e i) < 0 → i = i₀ := fun i hi =>
    by_contra fun h1 => (hpos i h1).not_gt hi
  refine hc.exists_isBuilding_of_isSided h ⟨fun i hi j hj => (heq i hi).trans (heq j hj).symm,
    fun i hi => ⟨L₀, L₁, hL₀, hL₁, hL, ?_⟩⟩
  rwa [heq i hi]

end KnotContact.Compactness
