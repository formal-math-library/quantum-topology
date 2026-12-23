import Canon.FurtherProofs.OoguriVafa

/-!
# The ambient space of a brane, and the count for one perturbation

Brane data force the ambient manifold to have real dimension six and the brane to be a Lagrangian
for a symplectic form that tames the almost complex structure; the symplectic form of a count tames
it as well. For each small generic perturbation the count is, up to high powers of `z`, the sum of
the contributions of the solutions of this perturbation.

## Main results

* `Supplements.finrank_eq_six_of_brane`, `exists_isLagrangianEmbedding_of_brane`
* `Supplements.isTamed_of_isCount`
* `Supplements.exists_sum_sub_mem_orderSubgroup`
-/

open AlgebraicTopology FurtherProofs.OoguriVafa Set SkeinCount
open scoped Manifold ContDiff

namespace Supplements

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

section Brane

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
  {𝔰 : Manifold.SpinStructureB o p₀}

/-- A brane is a Lagrangian submanifold for a symplectic form that tames the almost complex
structure. -/
theorem exists_isLagrangianEmbedding_of_brane (B : Brane J i 𝔰) :
    ∃ σ : SymplecticForm 𝓘(ℝ, E) X, σ.IsTamed J ∧ σ.IsLagrangianEmbedding (𝓡 3) i :=
  B.chain.isFourChain.exists_isLagrangianEmbedding

/-- A manifold with a brane has real dimension six. -/
theorem finrank_eq_six_of_brane (B : Brane J i 𝔰) : Module.finrank ℝ E = 6 := by
  obtain ⟨σ, -, -, h, -⟩ := exists_isLagrangianEmbedding_of_brane B
  rw [h, finrank_euclideanSpace_fin]

end Brane

variable {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}

/-- The symplectic form of a count tames the almost complex structure. -/
theorem isTamed_of_isCount {S : Set (BareMap (range i))} {x : CompletedSkein F}
    (h : IsCount B σ hJ S x) : σ.IsTamed J := by
  obtain ⟨_, _, _, _, _, h'⟩ := h
  obtain ⟨Λ, _⟩ := (h' 0).1.exists
  exact Λ.isTamed

variable {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y : CountSkein F}

/-- **The count for one perturbation.** There are regular perturbations as small as wished, and for
each sufficiently small one, `Λ`, the count `y` is the sum of the contributions of the solutions of
`Λ` in the class `A`, up to isomorphism, with an error of order at least `1 - n` in `z`. Only the
finitely many solutions of Euler characteristic at least `n` enter the sum. Regular is meant for the
class `d` of the counted curves. -/
theorem exists_sum_sub_mem_orderSubgroup (h : IsOpenCurveCount B σ hJ A y) (n : ℤ) :
    ∃ d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2,
      (∀ v ∈ IsOpenCurveCount.curves A, HasClass (range i) v.toFun d) ∧
      (∃ᶠ (Λ : Perturbation σ J (range i)) in smallPerturbations σ J (range i),
        IsRegular B Λ hJ (ofClass d) n) ∧
      ∀ᶠ (Λ : Perturbation σ J (range i)) in smallPerturbations σ J (range i),
        IsRegular B Λ hJ (ofClass d) n →
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (t : Fin m → CountSkein F),
          IsListOf {v ∈ IsOpenCurveCount.curves A | (∃ k, v.IsHolomorphic (Λ.branch v k)) ∧
            n ≤ eulerCharacteristic v.carrier} u ∧
          (∀ k, HasTerm B Λ (u k) hJ (t k)) ∧ y - ∑ k, t k ∈ orderSubgroup F (1 - n) := by
  obtain ⟨_, d, f, hd, hf, h'⟩ := h
  have hf' : ∀ᶠ (Λ : Perturbation σ J (range i)) in smallPerturbations σ J (range i),
      CompletedSkein.of y = f Λ := Filter.Germ.coe_eq.1 hf
  refine ⟨d, hd, (h' n).1, ?_⟩
  filter_upwards [(h' n).2, hf'] with Λ hΛ hy hr
  obtain ⟨m, u, t, hu, ht, hs⟩ := hΛ hr
  have e : solutions Λ (IsOpenCurveCount.curves A) n =
      {v ∈ IsOpenCurveCount.curves A | (∃ k, v.IsHolomorphic (Λ.branch v k)) ∧
        n ≤ eulerCharacteristic v.carrier} := by
    ext v
    exact ⟨fun ⟨hv, ⟨_, hk, _⟩, hn⟩ => ⟨hv, hk, hn⟩, fun ⟨hv, hk, hn⟩ => ⟨hv, ⟨d, hk, hd hv⟩, hn⟩⟩
  rw [← hy] at hs
  exact ⟨m, u, t, e ▸ hu, ht, QuotientAddGroup.eq_iff_sub_mem.1 hs⟩

end Supplements
