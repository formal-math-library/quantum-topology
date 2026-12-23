/-
Drawn links along parallels of which two turn back.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ParallelPicture

/-!
# Pictures of parallels that turn back

A drawn link runs along parallels of the curves of a plane diagram, but two neighbouring parallels
of one curve are cut open at a short interval and turn back at its ends.

## Main definitions

* `FoamCat.IsTurnedPicture`: such drawn links.
-/

noncomputable section

open Diagram Set

namespace FoamCat

variable {r : ℕ}

/-- The parallels `g` and `g + 1` of the curve `i₀` may be left at the parameters between
`θ₁ - δ / 2` and `θ₁`. -/
def turnGap (i₀ : Fin r) (g : ℕ) (θ₁ δ : ℝ) (i : Fin r) (n : ℕ) : Set ℝ :=
  {θ | i = i₀ ∧ (n = g ∨ n = g + 1) ∧ ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Ioo (θ₁ - δ / 2) θ₁}

/-- From the end of the turn on to its beginning the parallels are not left. -/
theorem notMem_turnGap {i₀ i : Fin r} {g n : ℕ} {θ₁ δ θ : ℝ}
    (hθ : θ ∈ Icc θ₁ (θ₁ - δ / 2 + 2 * Real.pi)) : θ ∉ turnGap i₀ g θ₁ δ i n := by
  rintro ⟨-, -, k, hk⟩
  have hpi := Real.two_pi_pos
  have h2 : (k : ℝ) < 0 := by
    by_contra hk0
    linarith [mul_nonneg (not_lt.1 hk0) hpi.le, hk.2, hθ.1]
  have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast h2 : k < 0)
  have h4 := mul_le_mul_of_nonneg_right h3 hpi.le
  linarith [hk.1, hθ.2]

/-- **The drawn link runs along parallels of which two turn back**: the parallels `g` and `g + 1` of
the curve `i₀` are cut open before the parameter `θ₁`, and there each end of the one is joined to
that of the other. -/
structure IsTurnedPicture (Z : Canon.DrawnDiagram) (D : PlaneDiagram r) (z : Fin r → ℝ → ℝ)
    (ε δ : ℝ) (m : Fin r → ℕ) (lev : Fin r → ℕ → ℝ) (i₀ : Fin r) (g : ℕ) (θ₁ : ℝ) : Prop extends
    IsParallelPicture Z D z ε δ m lev (turnGap i₀ g θ₁ δ) where
  lt : g + 1 < m i₀
  δ_lt : δ < 4 * Real.pi
  exists_turns : ∃ C : Bool → Set (EuclideanSpace ℝ (Fin 3)),
    (∀ b, IsPreconnected (C b) ∧ C b ⊆ Z.link.image ∧
      (∀ P ∈ C b, ∃ s θ, |s| ≤ ε ∧ θ ∈ Icc (θ₁ - δ / 2) θ₁ ∧ ribbonPoint D z i₀ s θ = P) ∧
      ∀ n, n = g ∨ n = g + 1 →
        ribbonPoint D z i₀ (lev i₀ n) (if b then θ₁ else θ₁ - δ / 2) ∈ C b) ∧
    ∀ s ∈ Icc (lev i₀ (g + 1)) (lev i₀ g), ∀ θ ∈ Ioo (θ₁ - δ / 2) θ₁,
      ribbonPoint D z i₀ s θ ∈ Z.link.image → ∃ b, ribbonPoint D z i₀ s θ ∈ C b

end FoamCat

end
