/-
Disjoint arcs make a one-manifold.
-/
import Canon.FloerAnalysis.SpinCFour

/-!
# One-manifolds of disjoint arcs

Finitely many embedded arcs, interior but for their ends and disjoint from each other, make a
one-manifold.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.isEmbeddedOneManifold_range`: the one-manifold.
* `FloerTheory.NegativeDefinite.injective_mfderivWithin_of_comp`: an arc with a function of
  non-zero derivative along it is immersed.
-/

open Set Function Topology FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite

namespace SpinC

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- **Disjoint arcs make a one-manifold.** -/
theorem isEmbeddedOneManifold_range {A : Type} [Fintype A] (γ : A → ℝ → X)
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i) (Icc 0 1))
    (himm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (γ i) (Icc 0 1) s))
    (hint : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (𝓡∂ 4).IsInteriorPoint (γ i s))
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, γ i s = γ j u → i = j ∧ s = u) :
    IsEmbeddedOneManifold (⋃ i, γ i '' Icc 0 1) := by
  let e := (Fintype.equivFin A).symm
  let c₀ : Fin 0 → Circle → X := fun q => q.elim0
  let g : Fin (Fintype.card A) × Icc (0 : ℝ) 1 ⊕ Fin 0 × Circle → X :=
    Sum.elim (fun q => γ (e q.1) q.2) fun q => c₀ q.1 q.2
  have hgi : Injective g := by
    rintro (⟨i, s, hs⟩ | q) (⟨j, u, hu⟩ | q') h
    · obtain ⟨hij, rfl⟩ := hinj (e i) (e j) s hs u hu h
      obtain rfl := e.injective hij
      rfl
    all_goals first | exact q.1.elim0 | exact q'.1.elim0
  have hgc : Continuous g := Continuous.sumElim
    (continuous_prod_of_discrete_left.2 fun i =>
      (hγ (e i)).continuousOn.comp_continuous continuous_subtype_val fun s => s.2)
    continuous_of_discreteTopology
  refine ⟨Fintype.card A, 0, fun i => γ (e i), c₀, fun i => ⟨hγ _, himm _⟩, fun q => q.elim0,
    fun i => hint _, fun q => q.elim0, (hgc.isClosedEmbedding hgi).isEmbedding, ?_⟩
  refine subset_antisymm (iUnion_subset fun i => ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨.inl (e.symm i, ⟨s, hs⟩), by simp⟩
  · rintro _ ⟨⟨i, s⟩ | q, rfl⟩
    · exact mem_iUnion.2 ⟨e i, s.1, s.2, rfl⟩
    · exact q.1.elim0

end SpinC

/-- A curve seen by a function with a derivative other than zero is immersed. -/
theorem injective_mfderivWithin_of_comp {E H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    {h : ℝ → A} {L : A → ℝ} {r : ℝ → ℝ} {c s : ℝ} {S : Set ℝ}
    (hS : UniqueDiffWithinAt ℝ S s) (hh : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I h S s)
    (hL : MDifferentiableAt I 𝓘(ℝ, ℝ) L (h s)) (he : L ∘ h =ᶠ[𝓝[S] s] r) (hs : s ∈ S)
    (hr : HasDerivAt r c s) (hc : c ≠ 0) : Injective (mfderivWithin 𝓘(ℝ, ℝ) I h S s) := by
  have h1 := mfderiv_comp_mfderivWithin (f := h) s hL hh hS.uniqueMDiffWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (L ∘ h) S s
      (ContinuousLinearMap.toSpanSingleton ℝ c) :=
    ((hr.hasDerivWithinAt.congr_of_eventuallyEq he
      (he.eq_of_nhdsWithin hs)).hasFDerivWithinAt).hasMFDerivWithinAt
  rw [h2.mfderivWithin hS.uniqueMDiffWithinAt] at h1
  have h3 : Injective (ContinuousLinearMap.toSpanSingleton ℝ c) := smul_left_injective ℝ hc
  have h4 : Injective ((mfderiv I 𝓘(ℝ, ℝ) L (h s)).comp
      (mfderivWithin 𝓘(ℝ, ℝ) I h S s)) := h1 ▸ h3
  exact h4.of_comp (f := mfderiv I 𝓘(ℝ, ℝ) L (h s))

end FloerTheory.NegativeDefinite

end
