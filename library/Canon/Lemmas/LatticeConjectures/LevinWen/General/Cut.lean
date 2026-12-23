import Canon.Lemmas.LatticeConjectures.LevinWen.General.Net

/-!
# Cutting an edge of a string operator

A loop may be cut at one of its edges: it is the sum of the open strings with equal bonds at the
two ends of the cut.

## Main results

* `LatticeConjectures.LevinWenNet.net_eq_sum_cut`
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  [Fintype V] [DecidableEq V]

/-- The glued darts left after the edge of `d₀` has been cut. -/
def cutDarts (Γ : CombinatorialMapB D V E F) (gl : Finset D) (d₀ : D) : Finset D :=
  (gl.erase d₀).erase (Γ.flip d₀)

/-- The bonds `β` with the bond `b` at both ends of the edge of `d₀`. -/
def cutBonds (Γ : CombinatorialMapB D V E F) (β : D → Bond T) (d₀ : D) (b : Bond T) (d : D) :
    Bond T :=
  if d = d₀ ∨ d = Γ.flip d₀ then b else β d

omit [Fintype V] [DecidableEq V] in
/-- The glued darts after a cut are the glued darts off the edge that was cut. -/
theorem mem_cutDarts {gl : Finset D} {d₀ d : D} :
    d ∈ cutDarts Γ gl d₀ ↔ d ∈ gl ∧ d ≠ d₀ ∧ d ≠ Γ.flip d₀ := by
  simp only [cutDarts, Finset.mem_erase]
  tauto

/-- A glued edge may be cut, with a sum over the bond at the cut. -/
theorem net_eq_sum_cut {W : Finset V} {gl : Finset D} {d₀ : D} (h₀ : d₀ ∈ gl)
    (h₁ : Γ.flip d₀ ∈ gl) (σ : D → M) (β : D → Bond T) :
    net T Γ dir W gl σ β =
      ∑ b : Bond T, net T Γ dir W (cutDarts Γ gl d₀) σ (cutBonds Γ β d₀ b) := by
  ext y' y
  rw [Matrix.sum_apply]
  simp only [net, Matrix.of_apply]
  by_cases hW : ∀ v, v ∉ W → y' v = y v
  · simp only [if_pos hW]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single (g d₀)]
    · refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨hg, hβ⟩
        refine ⟨fun d hd => hg d (mem_cutDarts.1 hd).1, fun d hd => ?_⟩
        unfold cutBonds
        split_ifs with h
        · rcases h with rfl | rfl
          exacts [rfl, hg d₀ h₀]
        · exact hβ d fun hgl =>
            hd (mem_cutDarts.2 ⟨hgl, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩)
      · rintro ⟨hg, hβ⟩
        have hcut : ∀ d, d ∉ gl → g d = β d := fun d hd => by
          rw [hβ d fun h => hd (mem_cutDarts.1 h).1]
          simp [cutBonds, show d ≠ d₀ from fun e => hd (e ▸ h₀),
            show d ≠ Γ.flip d₀ from fun e => hd (e ▸ h₁)]
        have hend : g (Γ.flip d₀) = g d₀ := by
          rw [hβ (Γ.flip d₀) fun h => (mem_cutDarts.1 h).2.2 rfl]
          simp [cutBonds]
        refine ⟨fun d hd => ?_, hcut⟩
        by_cases e0 : d = d₀
        · rw [e0, hend]
        by_cases e1 : d = Γ.flip d₀
        · rw [e1, Γ.flip_flip, hend]
        exact hg d (mem_cutDarts.2 ⟨hd, e0, e1⟩)
    · intro b _ hb
      refine if_neg fun h => hb ?_
      have := h.2 d₀ fun hd => (mem_cutDarts.1 hd).2.1 rfl
      simp [cutBonds] at this
      exact this.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [if_neg hW]

end LatticeConjectures.LevinWenNet
