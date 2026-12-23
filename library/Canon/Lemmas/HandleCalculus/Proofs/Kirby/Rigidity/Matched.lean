/-
Closed tubes of two nodes matched in one parametrised level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Matching

/-!
# Matched tubes

Two nodes, of possibly different four-manifolds, whose levels are parametrised by one manifold,
have matched tubes if there the closed tubes agree up to numbering and parameters.

## Main definitions

* `HandleCalculus.AreTubesMatched j j' N N'`: the tubes are matched.

## Main results

* `HandleCalculus.AreTubesMatched.of_haveSameTubes`: another node with the same closed tubes.
-/

noncomputable section

open scoped Manifold ContDiff

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  {Y : Type*} {j : Y → M} {j' : Y → M'} {A N : Cerf.Node M} {N' : Cerf.Node M'}

/-- In the parametrisations `j` and `j'` of the levels the closed tubes of `N` and of `N'` agree,
up to numbering, rotations and reflections of the parameters. -/
def AreTubesMatched (j : Y → M) (j' : Y → M') (N : Cerf.Node M) (N' : Cerf.Node M') : Prop :=
  ∃ e : Fin N.count ≃ Fin N'.count, ∀ i,
    ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧ (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖w‖ ≤ 1 → ∃ y, j y = N.tube i (a + ε * s, σ w) ∧ j' y = N'.tube (e i) (s, w)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M'] in
/-- A node with the same closed tubes as a matched one is matched. -/
theorem AreTubesMatched.of_haveSameTubes (hA : HaveSameTubes A N)
    (h : AreTubesMatched j j' N N') : AreTubesMatched j j' A N' := by
  obtain ⟨-, -, e, he⟩ := hA
  obtain ⟨e', he'⟩ := h
  refine ⟨e.trans e', fun i => ?_⟩
  obtain ⟨a, ε, σ, hε, hσ, h1⟩ := he i
  obtain ⟨a', ε', σ', hε', hσ', h2⟩ := he' (e i)
  refine ⟨a + ε * a', ε * ε', σ ∘ σ', ?_, ?_, fun s w hw => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    exacts [.inl rfl, .inr rfl, .inr rfl, .inl (funext Complex.conj_conj)]
  · obtain ⟨y, hy, hy'⟩ := h2 s w hw
    refine ⟨y, ?_, hy'⟩
    rw [hy, h1 _ _ (by rcases hσ' with rfl | rfl <;> simpa using hw)]
    congr 1
    exact Prod.ext (by ring) rfl

end HandleCalculus

end
