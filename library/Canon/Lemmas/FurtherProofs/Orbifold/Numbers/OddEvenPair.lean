/-
A function and a one-form which are odd under one involution and even under another one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.OddPair

/-!
# An odd and even unit pair

Two commuting involutions act on an oriented Riemannian three-manifold, such that no point is fixed
by both.  So there are a function and a one-form which change their signs under the first
involution, keep them under the second one and do not vanish together.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_odd_even_pair`: the function and the one-form.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.InstantonKnot.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **A unit pair which is odd under one involution and even under another one**, if the two
involutions and their product move the regular points and have no common fixed points. -/
theorem MetricFrame.exists_odd_even_pair [CompactSpace (Cover I X)] (T : MetricFrame I X 3)
    {σ τ ρ : Move I X} (hσ : (move σ).source = univ) (hτ : (move τ).source = univ)
    (hρ : (move ρ).source = univ) (hσσ : ∀ y, move σ (move σ y) = y)
    (hττ : ∀ y, move τ (move τ y) = y) (hστ : ∀ y, move σ (move τ y) = move ρ y)
    (hτσ : ∀ y, move τ (move σ y) = move ρ y) (hrσ : ∀ y ∈ regular, move σ y ≠ y)
    (hrρ : ∀ y ∈ regular, move ρ y ≠ y) (h0 : ∀ y, move σ y = y → move τ y ≠ y) :
    ∃ (f : Cover I X → ℝ) (v : Cover I X → PiLp 2 fun _ : Fin 3 => ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
      (trivial T.cover ℝ).forms.IsSmooth v ∧ (∀ y, f y ^ 2 + ‖v y‖ ^ 2 = 1) ∧
        ∀ y ∈ regular, (f (move σ y) = -f y ∧ v (move σ y) = -v y) ∧
          f (move τ y) = f y ∧ v (move τ y) = v y := by
  have hρρ (y) : move ρ (move ρ y) = y := by rw [← hτσ y, ← hστ, hττ, hσσ]
  obtain ⟨f, hf, hfσ, hfτ, hf0⟩ := exists_odd_even_regular
    (contMDiffOn_univ.1 (hσ ▸ contMDiffOn_move σ)) hσσ
    (contMDiffOn_univ.1 (hτ ▸ contMDiffOn_move τ)) hττ (fun y => (hστ y).trans (hτσ y).symm) h0
    (fun y => T.finrank_eqLocus_le hσ hσσ hrσ) fun y hy => by
      rw [show move σ ∘ move τ = move ρ from funext hστ]
      exact T.finrank_eqLocus_le hρ hρρ hrρ ((hστ y).symm.trans hy)
  obtain ⟨g, v, hg, hv, hgv, h⟩ := T.exists_unit_pair hf hf0
  exact ⟨g, v, hg, hv, hgv, fun y hy =>
    ⟨by simpa using h σ (-1) hσ (by norm_num) (by simpa using hfσ) y hy,
      by simpa using h τ 1 hτ (by norm_num) (by simpa using hfτ) y hy⟩⟩

end FurtherProofs.Orbifold
