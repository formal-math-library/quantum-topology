/-
The homology and the cohomology of a manifold vanish above its dimension.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.Duality.UniversalCoefficient
import Mathlib.Algebra.Module.CharacterModule

/-!
# Homology and cohomology above the dimension

Let each point of a Hausdorff space `X` have an open neighbourhood homeomorphic to `ℝⁿ`.  Then `X`
has no singular homology above the degree `n`, whether it is compact or not (Hatcher, Proposition
3.29).  With any coefficients it has no singular cohomology above the degree `n + 1`: a group of
coefficients lies in a divisible group, where a cocycle above the degree `n` is a coboundary.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace FurtherNotions.PerverseDescent

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
  (hX : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)))
include hX

omit [T2Space X] in
/-- A locally Euclidean space is locally compact. -/
theorem weaklyLocallyCompactSpace_of_euclidean : WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    obtain ⟨U, hU, hx, ⟨φ⟩⟩ := hX x
    have : LocallyCompactSpace U := φ.isClosedEmbedding.locallyCompactSpace
    obtain ⟨K, hK, hx'⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
    exact ⟨Subtype.val '' K, hK.image continuous_subtype_val,
      hU.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hx'⟩

/-- **A manifold has no homology above its dimension.** -/
theorem exists_boundary_eq_of_lt {i : ℕ} (hi : n < i) {c : singularChain X i}
    (hc : singularChainBoundary X i c = 0) :
    ∃ b : singularChain X (i + 1), singularChainBoundary X (i + 1) b = c := by
  have := weaklyLocallyCompactSpace_of_euclidean hX
  -- the simplices of the cycle lie in an open set `U` with compact closure
  have hK : IsCompact (⋃ σ ∈ c.support, Set.range (SingularSimplex.toMap σ)) :=
    c.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
  obtain ⟨U, hU, hKU, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hcU : c ∈ singularChainsIn X U i := (mem_singularChainsIn_iff c).2 fun σ hσ t =>
    hKU (Set.mem_iUnion₂.2 ⟨σ, hσ, Set.mem_range_self t⟩)
  -- the boundaries from the degrees `i + 1` and `i + 2`, with the degrees of their values
  obtain ⟨d₁, hd₁⟩ : ∃ d : singularChain X (i + 1) →ₗ[ℤ] singularChain X i,
      d = singularChainBoundary X (i + 1) := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d : singularChain X (i + 1 + 1) →ₗ[ℤ] singularChain X (i + 1),
      d = singularChainBoundary X (i + 1 + 1) := ⟨_, rfl⟩
  have hdd (e) : d₁ (d₂ e) = 0 := by
    rw [hd₁, hd₂]
    exact singularChainBoundary_singularChainBoundary i e
  have hmem {S : Set X} {e : singularChain X (i + 1)} (he : e ∈ singularChainsIn X S (i + 1)) :
      d₁ e ∈ singularChainsIn X S i := by
    rw [hd₁]
    exact singularChainBoundary_mem_singularChainsIn (n := i + 1) he
  -- up to a chain away from the closure, the cycle is a boundary
  obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isCompact hcl fun x _ => hX x).1 i hi c
    (hc ▸ Submodule.zero_mem _)
  rw [← hd₁] at hw
  -- the chain `w` has its boundary away from the frontier
  have hfr : (frontier U)ᶜ = U ∪ (closure U)ᶜ := by
    rw [hU.frontier_eq, Set.sdiff_eq, Set.compl_inter, compl_compl, Set.union_comm]
  have hb : d₁ w ∈ singularChainsIn X (frontier U)ᶜ i := by
    rw [hw, hfr]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.zero_mem _)
      (singularChainsIn_mono Set.subset_union_left i hcU))
      (singularChainsIn_mono Set.subset_union_right i hu)
  rw [hd₁] at hb
  obtain ⟨w', u', hu', hw'⟩ := (isLocallyDetected_of_isCompact
    (hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure) fun x _ => hX x).1 (i + 1)
    (hi.trans i.lt_succ_self) w hb
  rw [← hd₂] at hw'
  rw [hfr] at hu'
  -- the remainder splits, and its part in `U` has the boundary `c`
  have hdis : Disjoint U (closure U)ᶜ := Set.disjoint_compl_right_iff_subset.2 subset_closure
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_disjoint hU
    isClosed_closure.isOpen_compl hdis hu'
  have h : d₁ a - c = u - d₁ b := by
    have := hdd w'
    rw [hw', map_sub, map_sub, map_zero, hw, map_add] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  refine ⟨a, ?_⟩
  rw [← hd₁, ← sub_eq_zero]
  refine eq_zero_of_mem_singularChainsIn_of_disjoint hdis (Submodule.sub_mem _ (hmem ha) hcU) ?_
  rw [h]
  exact Submodule.sub_mem _ hu (hmem hb)

/-- Above the dimension of a manifold, each cocycle with divisible coefficients is a coboundary. -/
theorem exists_coboundary_eq_of_baer {D : Type*} [AddCommGroup D] (hD : Module.Baer ℤ D) {m : ℕ}
    (hm : n < m + 1) {φ : singularCochain X D (m + 1)}
    (hφ : singularCoboundary ℤ X D (m + 1) φ = 0) :
    ∃ χ : singularCochain X D m, singularCoboundary ℤ X D m χ = φ := by
  obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℤ) (S := (∅ : Set X)) hD (φ := φ)
    fun z hz => by
      rw [mem_relativeCycles] at hz
      obtain ⟨b, rfl⟩ := exists_boundary_eq_of_lt hX hm (c := z)
        (eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) hz hz)
      rw [← linearCombination_singularCoboundary_eq (R := ℤ), hφ]
      exact Finsupp.linearCombination_zero_apply ℤ b
  exact ⟨χ, hχ⟩

/-- **Above the degree `n + 1`, each cocycle of an `n`-manifold is a coboundary**, for all
coefficients. -/
theorem exists_coboundary_eq {A : Type*} [AddCommGroup A] {m : ℕ} (hm : n < m + 1)
    {φ : singularCochain X A (m + 1 + 1)} (hφ : singularCoboundary ℤ X A (m + 1 + 1) φ = 0) :
    ∃ χ : singularCochain X A (m + 1), singularCoboundary ℤ X A (m + 1) χ = φ := by
  -- a change of coefficients commutes with the coboundary
  have comm {B C : Type _} [AddCommGroup B] [AddCommGroup C] (g : B →+ C) {k : ℕ}
      (ψ : singularCochain X B k) :
      singularCoboundary ℤ X C k (g ∘ ψ) = g ∘ singularCoboundary ℤ X B k ψ := by
    funext σ
    simp [singularCoboundary]
  -- the coefficients lie in a divisible group
  let D := CharacterModule A → AddCircle (1 : ℚ)
  let ι : A →+ D := ⟨⟨fun a χ => χ a, funext fun χ => map_zero χ⟩, fun a b => funext fun χ =>
    map_add χ a b⟩
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun a ha =>
    CharacterModule.eq_zero_of_character_apply fun χ => congrFun ha χ
  let p : D →+ D ⧸ ι.range := QuotientAddGroup.mk' ι.range
  obtain ⟨ψ, hψ⟩ := exists_coboundary_eq_of_baer hX (Module.Baer.of_divisible D)
    (hm.trans m.succ.lt_succ_self) (φ := ι ∘ φ) (by rw [comm, hφ]; exact funext fun _ => map_zero ι)
  have : DivisibleBy (D ⧸ ι.range) ℤ :=
    (QuotientAddGroup.mk'_surjective ι.range).divisibleBy _ fun _ _ => rfl
  obtain ⟨χ, hχ⟩ := exists_coboundary_eq_of_baer hX (Module.Baer.of_divisible (D ⧸ ι.range))
    hm (φ := p ∘ ψ) (by
      rw [comm, hψ]
      exact funext fun σ => (QuotientAddGroup.eq_zero_iff _).2 ⟨φ σ, rfl⟩)
  choose χ' hχ' using fun σ => QuotientAddGroup.mk'_surjective ι.range (χ σ)
  -- up to the coboundary of a lift, the cochain `ψ` has its values in `A`
  have hmem (σ) : ψ σ - singularCoboundary ℤ X D m χ' σ ∈ ι.range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    have h := congrFun (comm p χ') σ
    rw [show p ∘ χ' = χ from funext hχ', hχ] at h
    exact (map_sub p _ _).trans (sub_eq_zero.2 h)
  choose θ hθ using hmem
  refine ⟨θ, funext fun σ => hι ?_⟩
  have h := congrFun (comm ι θ) σ
  rw [show ι ∘ θ = ψ - singularCoboundary ℤ X D m χ' from funext hθ, map_sub, hψ,
    ← LinearMap.comp_apply, singularCoboundary_comp_singularCoboundary, LinearMap.zero_apply,
    sub_zero] at h
  exact h.symm

/-- **An `n`-manifold has no cohomology above the degree `n + 1`**, for all coefficients. -/
theorem subsingleton_singularCohomologyB {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] {j : ℕ} (hj : n + 1 < j) : Subsingleton (singularCohomologyB R X A j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + 1 := ⟨j - 2, by omega⟩
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨χ, hχ⟩ := exists_coboundary_eq hX (by omega : n < m + 1) (φ := φ) hφ
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨χ, hχ⟩)

end FurtherNotions.PerverseDescent
