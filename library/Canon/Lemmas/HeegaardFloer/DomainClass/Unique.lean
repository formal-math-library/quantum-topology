/-
The homology class of a periodic domain is the cap product with the class of a dual map.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.HeegaardFloer.DomainClass.Dual

/-!
# The class of a periodic domain and its dual map

Let `φ` be a periodic domain of a pointed Heegaard diagram and let `θ` be a map to the circle
dual to `φ`.  Every class `H(φ)`, whatever the discs and chains, is the cap product of the class of
`θ` with the fundamental class.

## Main results

* `HeegaardFloer.IsDomainClass.eq_cycleClass_capChain`: the statement above.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex AlgebraicTopology Manifold3
open Manifold HeegaardFloer.HasChernPairing FloerAnalysis.SpinAdmissible
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {g k : ℕ} {H₁ H₂ : Set M}

omit [CompactSpace M] in
/-- The points of finitely many circles form a closed set. -/
theorem isClosed_circleSet {n : ℕ} {c : Fin n → Circle → M} (hc : ∀ i, Topology.IsEmbedding (c i)) :
    IsClosed (circleSet c) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (hc i).continuous).isClosed

/-- The lower and the upper circles of a pointed diagram meet in finitely many points. -/
theorem finite_inter_circleSet {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (hD : IsPointedHeegaardDiagram g k H₁ H₂ α β w) : (circleSet α ∩ circleSet β).Finite := by
  have hK : IsCompact (circleSet α ∩ circleSet β) :=
    ((isClosed_circleSet hD.lower_isEmbedding).inter
      (isClosed_circleSet hD.upper_isEmbedding)).isCompact
  refine hK.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun p hp => ?_))
  obtain ⟨c, hc, hc0, hcAB⟩ := hD.transverse p hp
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 c.open_source
  have h0 : (0 : ℂ) ∈ c.target := hc ▸ Metric.mem_ball_self one_pos
  have hpO : p ∈ O := by
    have h : c.symm 0 ∈ Subtype.val ⁻¹' O := hOc ▸ c.map_target h0
    exact hc0 ▸ h
  refine Filter.inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [hO.mem_nhds hpO] with q hq hqp hqAB
  obtain ⟨i, hi⟩ := mem_iUnion.1 hqAB.1
  have hqc : (⟨q, hD.lower_subset i hi⟩ : ↥(H₁ ∩ H₂)) ∈ c.source := hOc ▸ hq
  have hz := hcAB _ (hc ▸ c.map_source hqc)
  rw [c.left_inv hqc] at hz
  refine hqp ?_
  have h : c ⟨q, hD.lower_subset i hi⟩ = 0 := Complex.ext (hz.2.1 hqAB.2) (hz.1.1 hqAB.1)
  rw [mem_singleton_iff, ← hc0, ← h, c.left_inv hqc]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {φ : M → ℤ} {θ : M → ℂ}

/-- **The class of a periodic domain is the cap product of the class of a dual map with the
fundamental class.** -/
theorem IsDomainClass.eq_cycleClass_capChain {h : (singularHomologyB ℤ 2).obj (TopCat.of M)}
    (hh : IsDomainClass o H₁ H₂ α β φ h) (hD : IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (hθ : Continuous θ) (hdual : IsDual H₁ H₂ α β φ θ) {f : M → ℝ}
    (hf : ∀ x, θ x = Circle.exp (2 * Real.pi * f x)) {b : singularCochain M ℤ 1}
    (hb : IsLiftCochain θ f b) {z : singularChain M 3} (hz : IsFundamentalCycle o z) :
    h = cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (capChain 2 1 3 b z)) := by
  classical
  obtain ⟨F₁, F₂, m₁, m₂, c, d₁, d₂, hF₁, hF₂, hm₁, hm₂, hm, hc, hcm, hd₁, hd₂, hcd, rfl⟩ := hh
  obtain ⟨f₁, f₂, hf₁, hf₂, e₁, e₂, e₁₂⟩ := exists_surface_lifts hdual
  have hn : ∀ x, ‖θ x‖ = 1 := fun x => by rw [hf]; exact Circle.norm_coe _
  -- lifts at all points
  let g₁ : M → ℝ := ((H₁ ∩ H₂) \ circleSet α).piecewise f₁ f
  let g₂ : M → ℝ := ((H₁ ∩ H₂) \ circleSet β).piecewise f₂ f
  have h₁ : ∀ x, θ x = Circle.exp (2 * Real.pi * g₁ x) := fun x => by
    by_cases hx : x ∈ (H₁ ∩ H₂) \ circleSet α
    · rw [show g₁ x = f₁ x from piecewise_eq_of_mem _ _ _ hx, e₁ x hx]
    · rw [show g₁ x = f x from piecewise_eq_of_notMem _ _ _ hx, hf]
  have h₂ : ∀ x, θ x = Circle.exp (2 * Real.pi * g₂ x) := fun x => by
    by_cases hx : x ∈ (H₁ ∩ H₂) \ circleSet β
    · rw [show g₂ x = f₂ x from piecewise_eq_of_mem _ _ _ hx, e₂ x hx]
    · rw [show g₂ x = f x from piecewise_eq_of_notMem _ _ _ hx, hf]
  obtain ⟨b₂, hb₂⟩ := exists_isLiftCochain hθ h₂
  have hb₂₀ := hb₂.singularCoboundary_eq_zero hθ hn
  have hd₁' : d₁ ∈ singularChainsIn M H₁ 2 :=
    singularChainsIn_mono (iUnion_subset fun i => (hF₁.1 i).2.1) 2 hd₁
  have hd₂' : d₂ ∈ singularChainsIn M H₂ 2 :=
    singularChainsIn_mono (iUnion_subset fun i => (hF₂.1 i).2.1) 2 hd₂
  have hu : singularChainBoundary M 2 d₁ ∈ singularChainsIn M (circleSet α) 1 := by
    have h1 : singularChainBoundary M 2 d₁ = -singularChainBoundary M 2 (c + d₂) := by
      rw [← add_eq_zero_iff_eq_neg, ← map_add, ← hcd]
      congr 1
      abel
    have h2 : singularChainBoundary M 2 d₁ ∈ singularChainsIn M H₂ 1 := by
      rw [h1]
      exact neg_mem (singularChainBoundary_mem_singularChainsIn (n := 2)
        (add_mem (singularChainsIn_mono inter_subset_right 2 hc) hd₂'))
    refine singularChainsIn_mono (fun q hq => ?_) 1 (mem_singularChainsIn_inter
      (singularChainBoundary_mem_singularChainsIn (n := 2) hd₁) h2)
    by_contra hqα
    exact notMem_range_of_isDiscSystem hF₁ hq.2 hqα hq.1
  have hv : singularChainBoundary M 2 d₂ ∈ singularChainsIn M (circleSet β) 1 := by
    have h1 : singularChainBoundary M 2 d₂ = -singularChainBoundary M 2 (c + d₁) := by
      rw [← add_eq_zero_iff_eq_neg, ← map_add, ← hcd, add_comm]
    have h2 : singularChainBoundary M 2 d₂ ∈ singularChainsIn M H₁ 1 := by
      rw [h1]
      exact neg_mem (singularChainBoundary_mem_singularChainsIn (n := 2)
        (add_mem (singularChainsIn_mono inter_subset_left 2 hc) hd₁'))
    refine singularChainsIn_mono (fun q hq => ?_) 1 (mem_singularChainsIn_inter
      (singularChainBoundary_mem_singularChainsIn (n := 2) hd₂) h2)
    by_contra hqβ
    exact notMem_range_of_isDiscSystem hF₂ hq.2 hqβ hq.1
  have hm₀ : singularChainBoundary M 3 (m₁ + m₂) = 0 := IsFundamentalCycle.boundary_eq_zero hm
  have hz₀ : singularChainBoundary M 3 z = 0 := IsFundamentalCycle.boundary_eq_zero hz
  have hφ : ∀ p ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), g₁ p - g₂ p = φ p := fun p hp => by
    rw [← e₁₂ p hp]
    exact congrArg₂ (· - ·) (piecewise_eq_of_mem _ _ _ ⟨hp.1, fun h => hp.2 (Or.inl h)⟩)
      (piecewise_eq_of_mem _ _ _ ⟨hp.1, fun h => hp.2 (Or.inr h)⟩)
  obtain ⟨w₁, hw₁⟩ := exists_boundary_eq_sub_capChain hD.isHeegaardSplitting
    (isClosed_circleSet hD.lower_isEmbedding) (isClosed_circleSet hD.upper_isEmbedding)
    (finite_inter_circleSet hD) (iUnion_subset hD.lower_subset) (iUnion_subset hD.upper_subset)
    hθ h₁ h₂ (hf₁.congr fun x hx => piecewise_eq_of_mem _ _ _ hx)
    (hf₂.congr fun x hx => piecewise_eq_of_mem _ _ _ hx) hb₂ hm₁ hm₂ hm₀ hc
    (fun p hp => ⟨φ p, hφ p hp, hcm p hp⟩) hd₁' hd₂' hu hv hcd
  -- the cochains of different lifts
  choose l hl using fun x => exists_int_sub_of_exp_eq ((hf x).symm.trans (h₂ x))
  have hl' := hb.singularCoboundary_functionCochain hb₂ hθ hn fun x => (hl x).symm
  have hb₀ := hb.singularCoboundary_eq_zero hθ hn
  obtain ⟨w₂, hw₂⟩ := exists_singularChainBoundary_eq_capChain_sub_left 2 1 3 rfl
    (α := b₂) (α' := b) (mem_singularCoboundaries_succ_iff.2 ⟨_, hl'⟩) (m₁ + m₂) hm₀
  obtain ⟨w₃, hw₃⟩ := exists_singularChainBoundary_eq_capChain_sub_right 2 1 3 rfl b hb₀
    (μ := m₁ + m₂) (μ' := z) (IsFundamentalCycle.exists_boundary_eq_sub hz hm)
  refine (cycleClass_symm_eq_iff _ _ hcd
    (singularChainBoundary_capChain_eq_zero 2 1 3 rfl b hb₀ z hz₀)).2 ⟨w₁ + w₂ + w₃, ?_⟩
  rw [map_add, map_add, hw₁, hw₂, hw₃]
  abel

end HeegaardFloer
