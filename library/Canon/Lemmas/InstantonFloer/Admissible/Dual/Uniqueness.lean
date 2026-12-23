/-
A class of degree two modulo two of a closed oriented 3-manifold is zero if its products are.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.DualityOnto
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.InstantonFloer.Admissible.Dual.FundamentalChain
import Canon.Lemmas.SingularCohomology.ModTwoPairing
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.TopManifold.ModTwoFundamental.Detect
import Canon.Lemmas.TopManifold.ModTwoFundamental.LocalClass

/-!
# The dual class modulo two is unique

Let `Y` be a closed oriented 3-manifold and `α` a cocycle of degree two modulo two.  If the product
of `α` with every cocycle of degree one modulo two is zero on the fundamental class, then `α` is a
coboundary.  So a cocycle is determined, up to a coboundary, by these products.

## Main results

* `InstantonFloer.Admissible.IsModTwoFundamentalChain.linearCombination_eq`: cocycles of top degree
  have the same value on all fundamental chains modulo two.
* `InstantonFloer.Admissible.mem_singularCoboundariesB_of_forall_cup_eq_zero`: the uniqueness.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

section Value

variable {F : Type} [TopologicalSpace F] [CompactSpace F] [T2Space F] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) F]

/-- A cocycle of top degree modulo two has the same value on all fundamental chains. -/
theorem IsModTwoFundamentalChain.linearCombination_eq {b b' : singularChain F (n + 1)}
    (hb : IsModTwoFundamentalChain b) (hb' : IsModTwoFundamentalChain b')
    {φ : singularCochain F (ZMod 2) (n + 1)}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) F (ZMod 2) (n + 1)) :
    Finsupp.linearCombination ℤ φ b = Finsupp.linearCombination ℤ φ b' := by
  have : SecondCountableTopology F := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin (n + 1))) F
  have hF := TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := n + 1) (X := F)
  have hB : TopManifold.boundary (n + 1) F = univᶜ :=
    TopManifold.boundary_eq_empty_of_chartedSpace.trans compl_univ.symm
  have hcyc : ∀ {c : singularChain F (n + 1)}, IsModTwoCycle (univᶜ : Set F) c → ∀ x,
      IsModTwoCycle ({x}ᶜ : Set F) c := fun ⟨e, s, hs, h⟩ x =>
    ⟨e, s, singularChainsIn_mono (by simp) _ hs, h⟩
  have hsub : IsModTwoCycle (univᶜ : Set F) (b - b') := by
    obtain ⟨⟨e, s, hs, h⟩, -⟩ := hb
    obtain ⟨⟨e', s', hs', h'⟩, -⟩ := hb'
    exact ⟨e - e', s - s', sub_mem hs hs', by rw [map_sub, h, h', smul_sub]; abel⟩
  have h0 : modTwoClass (univᶜ : Set F) (n + 1) (b - b') = 0 := by
    rw [← hB] at hsub ⊢
    refine TopManifold.eq_zero_of_forall_pairRestriction_eq_zero (ZMod 2) hF _ fun x hx => ?_
    refine (map_modTwoClass (subset_compl_singleton_iff.2 hx) hsub).trans ?_
    rw [modTwoClass_sub (hcyc hb.1 x) (hcyc hb'.1 x), sub_eq_zero]
    exact TopManifold.eq_of_ne_zero_modTwo hF hx (hb.2 x) (hb'.2 x)
  rw [← sub_eq_zero, ← map_sub]
  exact linearCombination_eq_zero_of_modTwoClass_eq_zero hsub h0
    ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => (hτ (Classical.arbitrary _) trivial).elim,
      LinearMap.mem_ker.1 hφ⟩

end Value

section Closed

/-- The value of a cocycle modulo two on the cap product of an integral cochain with a cycle is
that of the cup product. -/
private theorem linearCombination_capChain_eq_cochainCup {X : Type} [TopologicalSpace X]
    {a : singularCochain X ℤ 1} {α : singularCochain X (ZMod 2) 2} {ν : singularChain X 3}
    (ha : (Int.castAddHom (ZMod 2) ∘ a : singularCochain X (ZMod 2) 1) ∈
      singularCocyclesB (ZMod 2) X (ZMod 2) 1) (hα : α ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2)
    (hν : singularChainBoundary X 3 ν = 0) :
    Finsupp.linearCombination ℤ α (capChain 2 1 3 a ν) = Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 (Int.castAddHom (ZMod 2) ∘ a) α) ν := by
  have h1 := cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul (ZMod 2) (ZMod 2)) ha hα
  obtain ⟨ψ, hψ⟩ := (mem_singularCoboundaries_succ (n := 2)).1 h1
  have h2 : Finsupp.linearCombination ℤ (singularCoboundary (ZMod 2) X (ZMod 2) 2 ψ) ν = 0 := by
    rw [linearCombination_singularCoboundary_eq, hν, map_zero]
  rw [hψ, linearCombination_sub_fun, linearCombination_smul_cochain, sub_eq_zero] at h2
  rw [linearCombination_capChain, cochainCup_eq_cochainCupAux]
  refine Eq.trans ?_ h2.symm
  norm_num
  congr 2
  funext s
  simp [cochainCupAux_apply, mul_comm]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- **Uniqueness of the dual class modulo two.**  A cocycle of degree two modulo two of a closed
oriented 3-manifold is a coboundary if its products with the cocycles of degree one are zero on the
fundamental class. -/
theorem mem_singularCoboundariesB_of_forall_cup_eq_zero (o : Manifold.Orientation (𝓡 3) Y)
    {μ : singularChain Y 3} (hμ : IsModTwoFundamentalChain μ) {α : singularCochain Y (ZMod 2) 2}
    (hα : α ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 2)
    (h : ∀ φ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 1,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ α) μ = 0) :
    α ∈ singularCoboundariesB (ZMod 2) Y (ZMod 2) 2 := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o finrank_euclideanSpace_fin
  refine mem_singularCoboundaries_of_forall_linearCombination_eq_zero fun c e hc => ?_
  have he : singularChainBoundary Y 1 e = 0 := by
    have h1 : singularChainBoundary Y 1 ((2 : ℤ) • e) = 0 := by
      rw [← hc]
      exact singularChainBoundary_singularChainBoundary 0 c
    rw [map_zsmul] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  -- the chain is the cap product of a cocycle modulo two, up to a boundary and an even chain
  obtain ⟨a, β, f, d, ha, hf⟩ :=
    ComparisonTheorems.QuadraticLinking.exists_capChain_sub_eq hν hc he
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hφ : (Int.castAddHom (ZMod 2) ∘ a : singularCochain Y (ZMod 2) 1) ∈
      singularCocyclesB (ZMod 2) Y (ZMod 2) 1 := by
    refine LinearMap.mem_ker.2 ?_
    rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ, ha]
    exact funext fun σ => by simp [h2]
  have hcap : Finsupp.linearCombination ℤ α (capChain 2 1 3 a ν) = 0 := by
    have h1 := linearCombination_capChain_eq_cochainCup hφ hα hν.boundary_eq_zero
    have h3 := cochainCup_mem_singularCocycles (LinearMap.mul (ZMod 2) (ZMod 2)) hφ hα
    have h4 := isModTwoFundamentalChain_of_isFundamentalCycle hν
    exact h1.trans ((h4.linearCombination_eq hμ h3).trans (h _ hφ))
  have hbd : Finsupp.linearCombination ℤ α (singularChainBoundary Y 3 f) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ZMod 2), LinearMap.mem_ker.1 hα]
    simp
  have h3 := congrArg (Finsupp.linearCombination ℤ α) hf
  rw [map_sub, map_add, map_zsmul, hcap, hbd] at h3
  simpa [two_zsmul, ← two_nsmul, h2] using h3

end Closed

end InstantonFloer.Admissible
