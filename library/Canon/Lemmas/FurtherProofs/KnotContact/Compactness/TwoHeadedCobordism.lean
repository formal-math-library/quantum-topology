/-
Limits of discs of a cobordism with two positive ends and one parameter.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedLevels

/-!
# Discs of a cobordism with two positive ends

If the two positive ends of discs of a cobordism are of lowest degree, and the degrees differ by at
most one, the discs converge to buildings of at most two levels or to chains of three discs.

## Main results

* `KnotContact.Compactness.IsSetting.nonempty_starLimit_or`: the theorem.
-/

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {k : ℕ} {a : ℕ → Fin k → ℝ} {c : ι} {e : Fin k → ι}

/-- **Discs of a cobordism with two positive ends and one parameter.**  The cylinders in `A` are
those of the upper end.  Let each disc that is no cylinder lie in one of the two ends, and then have
a top of larger degree, or between them, with its positive ends in `A` and the others not, and then
a top of at least the degree.  If the two positive ends are of lowest degree, discs of the last sort
whose degrees differ by at most one converge to buildings of at most two levels or to chains of
three discs. -/
theorem IsSetting.nonempty_starLimit_or (h : IsSetting 𝒯 L R V) (hL₀ : IsLagrangianCone L₀)
    (hL₁ : IsLagrangianCone L₁) (hL : Disjoint L₀ L₁) {deg : ι → ℤ} {A : Set ι}
    (hdeg : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e w →
      (0 < V.action c ∧ (∀ i, 0 < V.action (e i)) ∨ ∃ i, HasSides V L₀ L₁ b e i w) →
        (m = 1 → ∑ i, V.action (e i) < V.action c) →
        (∀ i, e i ∈ A ↔ c ∈ A) ∧ ∑ i, deg (e i) < deg c ∨
          (c ∈ A ↔ 0 < V.action c) ∧ (∀ i, e i ∈ A ↔ V.action (e i) < 0) ∧ ∑ i, deg (e i) ≤ deg c)
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (hc : 0 < V.action c) {i₀ : Fin k} (hs : ∀ n, HasSides V L₀ L₁ (a n) e i₀ (u n))
    (hlast : ∀ i, i ≤ i₀) (hcA : c ∈ A) (heA : ∀ i, e i ∈ A ↔ i = i₀)
    (hi : deg c ≤ ∑ i, deg (e i) + 1)
    (hfirst : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (e' : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e' w → (∀ i, e' i ∈ A ∧ 0 < V.action (e' i)) →
        m = 1 ∧ ∑ i, V.action (e' i) = V.action c)
    (hsecond : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c' : ι) (e' : Fin m → ι) (w : ℂ → Phase)
      (i : Fin m), IsEndDisc T L R V b c' e' w → HasSides V L₀ L₁ b e' i w → V.action c' < 0 →
        c' ∈ A → (∀ i, e' i ∈ A) → e' i = e i₀ → m = 1 ∧ ∑ i, V.action (e' i) = V.action c') :
    Nonempty (StarLimit 𝒯 L R V T a u c e) ∨ ∃ s : ChainLimit 𝒯 L R V 2 T a u c e,
      0 < V.action (s.chord 0) ∧ V.action (s.chord 1) < 0 ∧ ∀ i, s.chord i ∉ A := by
  obtain ⟨φ, ρ, r, hφ, hB, hi₀⟩ := h.exists_isBuilding_of_sides hL₀ hL₁ hL ha hu hs
  exact (IsSidedLevelDegree.hasTwoLevels_or hdeg h hL₀ hL₁ hB hi₀ heA hfirst hsecond hcA hc hi).imp
    (fun ⟨D, hD⟩ => D.nonempty_starLimit h ha hu hφ hD)
    fun ⟨_, hD⟩ => hD.exists_chainLimit h ha hu hφ hlast

end KnotContact.Compactness
