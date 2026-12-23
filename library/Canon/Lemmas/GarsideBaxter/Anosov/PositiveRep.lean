/-
Positive representations of cocompact groups are Borel-Anosov.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Assembly
import Canon.Lemmas.GarsideBaxter.Anosov.Coding
import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap

/-!
# Positive representations are Borel–Anosov

The coding of a cocompact hyperbolic structure gives chains of intervals, and a positive map makes
each step of such a chain totally positive in the frames of the intervals.

## Main statements

* `GarsideBaxter.Anosov.isBorelAnosov_of_isPositiveRep`: the theorem.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.Anosov

/-- **A positive representation of a cocompact group is Borel–Anosov.** -/
theorem isBorelAnosov_of_isPositiveRep {m : ℕ} {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}
    (h₀ : IsDiscreteFaithful ρ₀) {C : Set SL(2, ℝ)} (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {S : Set Γ} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {ρ : Γ →* RealPGL m}
    (hρ : IsPositiveRep ρ₀ ρ) : IsBorelAnosov S ρ := by
  obtain ⟨g, hg⟩ := exists_frames hρ
  obtain ⟨T, Δ, L, hT, hchain⟩ := exists_coding h₀ hC hcov hgen
  refine isBorelAnosov_of_chains hS hgen T Δ g L fun γ => ?_
  obtain ⟨n, δ, δ', ε, t, hδ, hδ', ht, hstep, hγ, hlen⟩ := hchain γ
  refine ⟨n, δ, δ', ε, t, hδ, hδ', ht, fun i => ⟨(hstep i).1, fun A hA => ?_⟩, hγ, hlen⟩
  obtain ⟨M, hM, hord⟩ := (hstep i).2
  obtain ⟨s, hs⟩ := hg (ε i) M hM (t i) (t (i + 1)) (hT _ (ht i)) (hT _ (ht (i + 1))) hord A hA
  exact ⟨s, hs⟩

end GarsideBaxter.Anosov
