/-
Integral chains that represent the fundamental class modulo two of a closed manifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Evaluation
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.TopManifold.ModTwoClass
import Canon.Lemmas.TopManifold.ModTwoFundamental.LocalClass

/-!
# Fundamental chains modulo two

Every closed manifold, orientable or not, has a fundamental class modulo two.  It is handled through
the integral chains that represent it: their boundary is even, and their local class modulo two is
different from zero at every point.

## Main definitions

* `InstantonFloer.Admissible.IsModTwoFundamentalChain`: these chains.

## Main results

* `InstantonFloer.Admissible.exists_isModTwoFundamentalChain`: every closed manifold has one.
* `InstantonFloer.Admissible.IsModTwoFundamentalChain.exists_singularChainBoundary_eq`: two of them
  differ by a boundary and an even chain.
* `InstantonFloer.Admissible.isModTwoFundamentalChain_of_isFundamentalCycle`: the fundamental cycles
  of an orientation are such chains.
-/

open AlgebraicTopology Set
open scoped Manifold

noncomputable section

namespace InstantonFloer.Admissible

variable {F : Type} [TopologicalSpace F] {n : ℕ}

/-- The integral chain `b` represents the fundamental class modulo two of the closed manifold `F` of
dimension `n + 1`: it is a cycle modulo two, and its local class is not zero at any point. -/
def IsModTwoFundamentalChain (b : singularChain F (n + 1)) : Prop :=
  IsModTwoCycle (univᶜ : Set F) b ∧ ∀ x : F, modTwoClass ({x}ᶜ : Set F) (n + 1) b ≠ 0

/-- Every closed manifold has a fundamental chain modulo two. -/
theorem exists_isModTwoFundamentalChain [CompactSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) F] :
    ∃ b : singularChain F (n + 1), IsModTwoFundamentalChain b := by
  have : SecondCountableTopology F := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin (n + 1))) F
  have hB : TopManifold.manifoldBoundary (n + 1) F = univᶜ :=
    TopManifold.boundary_eq_empty_of_chartedSpace.trans compl_univ.symm
  obtain ⟨z, hz⟩ := TopManifold.exists_modTwo_class_ne_zero
    (TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace (n := n + 1) (X := F))
  obtain ⟨y, hy, rfl⟩ := exists_cycleClass (ZMod 2) (n + 1) z
  obtain ⟨b, rfl⟩ := modTwoChain_surjective y
  have hb : IsModTwoCycle (TopManifold.manifoldBoundary (n + 1) F) b := by
    refine exists_of_modTwoChain_eq_zero ?_
    rw [modTwoChain_singularChainBoundary]
    exact (isCycle_succ_iff (ZMod 2) n _).1 hy
  refine ⟨b, hB ▸ hb, fun x h0 => ?_⟩
  have hx : TopManifold.manifoldBoundary (n + 1) F ⊆ {x}ᶜ := by simp [hB]
  exact hz x (by simp [hB]) (fun _ h => hx h) ((map_modTwoClass hx hb).trans h0)

/-- Two fundamental chains modulo two of a closed manifold differ by a boundary and an even
chain. -/
theorem IsModTwoFundamentalChain.exists_singularChainBoundary_eq [CompactSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) F] {b b' : singularChain F (n + 1)}
    (hb : IsModTwoFundamentalChain b) (hb' : IsModTwoFundamentalChain b') :
    ∃ (w : singularChain F (n + 2)) (d : singularChain F (n + 1)),
      singularChainBoundary F (n + 2) w = b - b' - (2 : ℤ) • d := by
  have : SecondCountableTopology F := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin (n + 1))) F
  have hF : TopManifold.IsTopologicalManifold (n + 1) F := .of_chartedSpace_euclideanSpace
  have hB (x : F) : x ∉ TopManifold.boundary (n + 1) F := by
    rw [TopManifold.boundary_eq_empty_of_chartedSpace]
    exact notMem_empty x
  obtain ⟨e, h⟩ := isModTwoCycle_univ_compl_iff.1 hb.1
  obtain ⟨e', h'⟩ := isModTwoCycle_univ_compl_iff.1 hb'.1
  have hd : singularChainBoundary F (n + 1) (b - b') = (2 : ℤ) • (e - e') := by
    rw [map_sub, h, h', smul_sub]
  have hm {c : singularChain F (n + 1)} {e : singularChain F n}
      (h : singularChainBoundary F (n + 1) c = (2 : ℤ) • e) (S : Set F) : IsModTwoCycle S c :=
    ⟨e, 0, zero_mem _, by rw [h, add_zero]⟩
  obtain ⟨w, d, s, hs, hw⟩ := exists_of_modTwoClass_eq_zero (hm hd univᶜ) <| by
    refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts (ZMod 2) (fun x => by
      obtain ⟨Φ, hΦ⟩ := hF.exists_halfSpace_chart x
      exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩)
        isCompact_univ).2 _ fun x hx => ?_
    refine (map_modTwoClass (compl_subset_compl.2 (subset_univ _)) (hm hd _)).trans ?_
    rw [modTwoClass_sub (hm h _) (hm h' _),
      TopManifold.eq_of_ne_zero_modTwo hF (hB x) (hb.2 x) (hb'.2 x), sub_self]
  exact ⟨w, d, by rw [hw, eq_zero_of_mem_singularChainsIn_univ_compl hs, add_zero]⟩

/-- The fundamental cycles of an oriented closed manifold are fundamental chains modulo two. -/
theorem isModTwoFundamentalChain_of_isFundamentalCycle [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) F] [IsManifold (𝓡 (n + 1)) 1 F]
    {o : Manifold.Orientation (𝓡 (n + 1)) F} {b : singularChain F (n + 1)}
    (hb : Manifold.IsFundamentalCycle o b) : IsModTwoFundamentalChain b := by
  have h0 : singularChainBoundary F (n + 1) b = 0 := hb.boundary_eq_zero
  have hm (S : Set F) : IsModTwoCycle S b := ⟨0, 0, zero_mem _, by rw [h0, smul_zero, add_zero]⟩
  refine ⟨hm _, fun x hx => ?_⟩
  obtain ⟨w, d, s, hs, hw⟩ := exists_of_modTwoClass_eq_zero (hm _) hx
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
  -- the half of the chain is a relative cycle
  have hd : singularChainBoundary F (n + 1) d ∈ singularChainsIn F {x}ᶜ n := by
    have h1 : (2 : ℤ) • singularChainBoundary F (n + 1) d =
        -singularChainBoundary F (n + 1) s := by
      have h2 : singularChainBoundary F (n + 1) (singularChainBoundary F (n + 2) w) = 0 :=
        singularChainBoundary_singularChainBoundary _ w
      rw [hw, map_sub, map_add, h0, map_smul, zero_sub, neg_eq_zero] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have h2 : (2 : ℤ) • singularChainBoundary F (n + 1) d ∈ singularChainsIn F {x}ᶜ n :=
      h1 ▸ neg_mem (singularChainBoundary_mem_singularChainsIn (n := n + 1) hs)
    rw [mem_singularChainsIn_iff] at h2 ⊢
    exact fun σ hσ => h2 σ ((Finsupp.support_smul_eq two_ne_zero).ge hσ)
  have h1 : relChainClass ({x}ᶜ : Set F) (n + 1) b =
      (2 : ℤ) • relChainClass ({x}ᶜ : Set F) (n + 1) d := by
    rw [← relChainClass_zsmul (n := n + 1) hd]
    exact relChainClass_eq_of_homologousRel (n := n + 1) (h0 ▸ zero_mem _)
      ⟨-w, -s, neg_mem hs, by rw [map_neg, hw]; abel⟩
  have h2 := hb.span_relChainClass x
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_top (x := μ))
  let e : ℤ ≃ₗ[ℤ] homologyAlong ℤ ({x} : Set F) (n + 1) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ μ) hμ
  have h3 : r * e.symm (relChainClass ({x}ᶜ : Set F) (n + 1) b) = 1 :=
    (e.symm.map_smul r _).symm.trans ((congrArg e.symm hr).trans
      ((LinearEquiv.symm_apply_eq e).2 (LinearMap.toSpanSingleton_apply_one ℤ _ μ).symm))
  rw [h1, map_zsmul, smul_eq_mul, mul_left_comm] at h3
  omega

end InstantonFloer.Admissible
