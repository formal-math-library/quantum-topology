/-
A concentration of energy leaves a non-constant curve of the limit structure on the plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleExists
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleLimit
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Ghost

/-!
# The first bubble that is not constant

At a point where curves on the plane lose energy a bubble forms, and it takes the value of the
outer limit at infinity.  If it is constant it has a point of concentration again, where the
amount of energy has dropped, so after finitely many steps some bubble is not constant.

## Main results

* `FloerTheory.GenericPaths.exists_nonconstant_plane_of_isBubbleSeq`: the non-constant curve.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.GenericPaths

open Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **A non-constant curve behind a concentration.**  Below a positive quantum, where at least the
quantum concentrates in curves on the plane some curve of the limit structure on the plane is not
constant, has finite energy and tends at infinity to the value of the outer limit. -/
theorem exists_nonconstant_plane_of_isBubbleSeq (h : IsCurveSetting L e Ω J) :
    ∃ ħ₀ > 0, ∀ ħ ∈ Ioc 0 ħ₀, ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ρ v w m,
      IsBubbleSeq L e Ω (J ∘ Option.map φ) univ ρ v w m → ħ ≤ m →
        ∃ u : ℝ × ℝ → X, IsHolomorphicOn L (J none) univ univ u ∧
          energyOn Ω e univ u univ ≠ ⊤ ∧ Tendsto u (cocompact (ℝ × ℝ)) (𝓝 (w 0)) ∧
            ∃ z, u z ≠ w 0 := by
  obtain ⟨ħ₀, hħ₀, hnode⟩ := h.exists_bubbleNode
  refine ⟨ħ₀, hħ₀, fun ħ hħ => ?_⟩
  suffices key : ∀ (n : ℕ) (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ρ v w m,
      IsBubbleSeq L e Ω (J ∘ Option.map φ) univ ρ v w m → ħ ≤ m → bubbleRank ħ univ m ≤ n →
        ∃ u : ℝ × ℝ → X, IsHolomorphicOn L (J none) univ univ u ∧
          energyOn Ω e univ u univ ≠ ⊤ ∧ Tendsto u (cocompact (ℝ × ℝ)) (𝓝 (w 0)) ∧
            ∃ z, u z ≠ w 0 from
    fun φ hφ ρ v w m hv hm => key _ φ hφ ρ v w m hv hm le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ hφ ρ v w m hv hm hn
    obtain ⟨ψ, p, δ, u, B, mass, hψ, hnd⟩ := hnode ħ hħ φ hφ univ ρ v w m hv hm
    have htend : Tendsto u (cocompact (ℝ × ℝ)) (𝓝 (w 0)) := by
      simpa using hnd.tendsto_limit_cocompact h.target.isClosedEmbedding.isInducing
    by_cases hne : ∃ z, u z ≠ w 0
    · exact ⟨u, hnd.holomorphic, hnd.energy_ne_top, htend, hne⟩
    simp only [not_exists, not_not] at hne
    -- a constant bubble has a point of concentration
    have hE : energyOn Ω e univ u univ = 0 :=
      energyOn_eq_zero_of_eqOn_const isClosed_univ isOpen_univ fun x _ => hne x
    obtain ⟨z, hz⟩ : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hB
      have := hnd.mass_eq
      rw [hE, hB] at this
      simp at this
      linarith [hħ.1]
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    obtain ⟨N, S', ρ', hin, hout, hchild⟩ :=
      hnd.exists_isBubbleSeq_child (J := (J ∘ Option.map φ) ∘ Option.map ψ)
        (by rw [reindex_comp]; exact h.comp (hφ.comp hψt)) (hv.comp hψt) hħ.1 hz
    have hzc : z ∈ scalingCentres (univ : Set (ℝ × ℝ)) := by simp [scalingCentres_univ]
    obtain rfl := hin hzc
    rw [reindex_comp, reindex_comp] at hchild
    have hN : Tendsto (fun k => k + N) atTop atTop := tendsto_add_atTop_nat N
    have hlt : bubbleRank ħ (univ : Set (ℝ × ℝ)) (mass z) < n :=
      (bubbleRank_lt hħ.1 (hnd.le_mass z hz) (hnd.mass_le hħ.1.le hz)
        (hnd.mass_le_sub z hz) hin hout).trans_le hn
    obtain ⟨u', hu', hfin', htend', hne'⟩ :=
      ih _ hlt _ ((hφ.comp hψt).comp hN) _ _ _ _ hchild (hnd.le_mass z hz) le_rfl
    have h0 : (u ∘ affineMap z 1) 0 = w 0 := hne _
    rw [h0] at htend' hne'
    exact ⟨u', hu', hfin', htend', hne'⟩

end FloerTheory.GenericPaths
