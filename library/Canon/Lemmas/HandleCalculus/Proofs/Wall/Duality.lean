/-
Poincaré duality in the middle degree of a closed four-manifold over the half-space model.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularCohomology.KroneckerTwo
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed

/-!
# The intersection form of a closed four-manifold

A closed oriented four-manifold, charted over the half-space and without boundary, has exactly one
intersection form on its second homology.  It is symmetric, it takes on `x` and `y` the value on
`y` of a cocycle with cap class `x`, and it is unimodular when the first homology vanishes: the
map to the dual group is bijective.

## Main results

* `HandleCalculus.Wall.exists_isCapClass`: surjectivity of duality in degree two.
* `HandleCalculus.Wall.existsUnique_form`: the intersection form.
* `HandleCalculus.Wall.form_symm`, `HandleCalculus.Wall.form_bijective`: symmetry and
  unimodularity.
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The second integral homology of a space. -/
abbrev H₂ (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] [BoundarylessManifold (𝓡∂ 4) M]
  {o : Manifold.Orientation (𝓡∂ 4) M}

omit [IsManifold (𝓡∂ 4) 1 M] in
/-- A cocycle of a manifold without boundary is a relative cocycle. -/
theorem mem_relativeCocycles_of_mem {q : ℕ} {α : singularCochain M ℤ q}
    (hα : α ∈ singularCocyclesB ℤ M ℤ q) :
    α ∈ relativeCocycles ℤ M ℤ ((𝓡∂ 4).boundary M) q := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun s hs => ?_, hα⟩
  have h := hs (stdSimplex.vertex 0)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h.elim

/-- A fundamental cycle of a manifold without boundary is a cycle. -/
theorem boundary_fundamentalCycle {n : ℕ} {μ : singularChain M n}
    (hμ : Manifold.IsFundamentalCycle o μ) : singularChainBoundary M n μ = 0 := by
  have h := hμ.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) h h

variable [T2Space M] [CompactSpace M]

/-- **Surjectivity of duality**: on a closed oriented four-manifold every class of second homology
is the cap product of a fundamental cycle with a cocycle. -/
theorem exists_isCapClass {μ : singularChain M (2 + 2)} (hμ : Manifold.IsFundamentalCycle o μ)
    (x : H₂ M) :
    ∃ α : relativeCocycles ℤ M ℤ ((𝓡∂ 4).boundary M) 2,
      Manifold.IsHomologyIntersectionForm.IsCapClass μ α.1 x := by
  have hE := (Manifold.OverEuclidean.isFundamentalCycle_iff (m := 4) o μ).2 hμ
  have : T2Space (Manifold.OverEuclidean 4 M) := ‹T2Space M›
  have : CompactSpace (Manifold.OverEuclidean 4 M) := ‹CompactSpace M›
  obtain ⟨hμW, hac⟩ := (Manifold.IsFundamentalCycle.toOther hE).isAcyclicOn_capTheory (m := 2) ℤ
  have hμb : singularChainBoundary M (2 + 2) μ = 0 := boundary_fundamentalCycle hμ
  have hμ0 : (Canon.EdgeTwist.trivial M ℤ).boundary 3
      (Canon.scalarChain ℤ (2 + 2) (otherChainEquiv M (2 + 2) μ)) = 0 := by
    rw [← mapChain_eq_scalarChain, ← mapChain_boundary, hμb, map_zero]
  obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ M).homologyπ 2)) x
  set z := singularChainLinearEquivFinsupp ℤ M 2 (((singularChainComplexB ℤ M).iCycles 2).hom d)
  have hz : singularChainBoundary M 2 z = 0 := by
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := M) 1) _).trans ?_
    refine (congrArg (singularChainLinearEquivFinsupp ℤ M 1) ?_).trans (map_zero _)
    exact congrArg (fun f => f.hom d) ((singularChainComplexB ℤ M).iCycles_d 2 1)
  -- a cocycle whose front cap product is homologous to the cycle
  obtain ⟨φ, hφ, u, hu⟩ := Canon.EdgeTwist.exists_cap_sub_eq_boundary (k := 2) (j := 1) hμ0 hac
    (show 2 + (1 + 1) = 2 + 2 from rfl)
    (Canon.manifoldBoundary_eq_empty_iff.2
      (Canon.manifoldInterior_eq_univ_of_chartedSpace
        (M := Manifold.OverEuclidean 4 M)))
    (z := mapChain 2 z) (by rw [← mapChain_boundary, hz, map_zero])
  rw [← mapChain_eq_scalarChain] at hu
  set α : singularCochain M ℤ 2 := fun s => φ (SingularSimplex.toMap s)
  have hα : α ∈ singularCocyclesB ℤ M ℤ 2 := by
    refine mem_singularCocycles_iff.2 (funext fun s => ?_)
    have h := congrFun (coboundary_comp_ofMap (R := ℤ) α) (SingularSimplex.toMap s)
    simp only [α, SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
    rw [← h, hφ]
    rfl
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (reversal_sub_mem_singularCoboundaries hα)
  have hrev : (fun σ => reversal 2 α (SingularSimplex.ofMap σ)) =
      φ + (Canon.EdgeTwist.trivial M ℤ).coboundary 1 fun σ => ψ (SingularSimplex.ofMap σ) := by
    rw [coboundary_comp_ofMap, hψ]
    funext σ
    simp [α]
  have hb := (Canon.EdgeTwist.trivial M ℤ).boundary_cap (k := 1) (m := 2)
    (fun σ => ψ (SingularSimplex.ofMap σ)) (mapChain (2 + 2) μ)
  rw [Canon.EdgeTwist.trivial_inv,
    show (Canon.EdgeTwist.trivial M ℤ).boundary (1 + 2) (mapChain (2 + 2) μ) = 0 by
      rw [← mapChain_boundary, hμb, map_zero],
    map_zero] at hb
  obtain ⟨A, hA⟩ : ∃ A, singularChainBoundary M 3 A =
      frontCapChain 2 2 (2 + 2) (reversal 2 α) μ - z := by
    refine ⟨(mapChain 3).symm (u + (Canon.EdgeTwist.trivial M ℤ).cap
      (show 1 + (2 + 1) = 1 + 2 + 1 from rfl) (fun σ => ψ (SingularSimplex.ofMap σ))
        (mapChain (2 + 2) μ)), (mapChain 2).injective ?_⟩
    rw [mapChain_boundary, LinearEquiv.apply_symm_apply, map_add, hu, hb, map_sub,
      mapChain_frontCapChain rfl, hrev, map_add, LinearMap.add_apply]
    simp only [pow_one, neg_smul, one_smul, zero_sub, neg_neg]
    abel
  have hf : singularChainBoundary M 2 (frontCapChain 2 2 (2 + 2) (reversal 2 α) μ) = 0 := by
    have h := congrArg (singularChainBoundary M 2) hA
    rw [singularChainBoundary_singularChainBoundary, map_sub, hz, sub_zero] at h
    exact h.symm
  obtain ⟨v, hv⟩ := exists_boundary_eq_capChain_sub_frontCap 1 2 3 rfl hα hμb hf
  have hcap : singularChainBoundary M 2 (capChain 2 2 (2 + 2) α μ) = 0 :=
    singularChainBoundary_capChain_eq_zero 2 2 (2 + 2) rfl α hα μ hμb
  refine ⟨⟨α, mem_relativeCocycles_of_mem hα⟩,
    (Manifold.IsHomologyIntersectionForm.isCapClass_iff (mem_relativeCocycles_of_mem hα)
      hμ.2.1).2 ?_⟩
  refine Eq.trans ?_ ((cycleClass_symm_eq_iff z _ hz hcap).2 ⟨-(v + A), ?_⟩)
  · rw [LinearEquiv.symm_apply_apply, (cycleClass_iCycles _ 2 d).2]
  · rw [map_neg, map_add, hv, hA]
    norm_num

omit [BoundarylessManifold (𝓡∂ 4) M] in
/-- Fundamental cycles of a closed four-manifold differ by boundaries. -/
theorem rigid (μ μ' : singularChain M (2 + 2)) (h : Manifold.IsFundamentalCycle o μ)
    (h' : Manifold.IsFundamentalCycle o μ') :
    ∃ v ∈ singularChainsIn M ((𝓡∂ 4).boundary M) (2 + 2),
      ∃ w : singularChain M (2 + 2 + 1), singularChainBoundary M (2 + 2 + 1) w = μ - μ' - v :=
  Manifold.IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace (m := 2) h h'

omit [BoundarylessManifold (𝓡∂ 4) M] in
/-- A closed oriented four-manifold has a fundamental cycle. -/
theorem exists_fundamentalCycle (o : Manifold.Orientation (𝓡∂ 4) M) :
    ∃ μ : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ := by
  have := Manifold.secondCountableTopology_of_halfSpace (M := M) 4
  exact Manifold.exists_isFundamentalCycle_halfSpace (m := 2) o

/-- **The intersection form of a closed oriented four-manifold** exists and is unique. -/
theorem existsUnique_form (o : Manifold.Orientation (𝓡∂ 4) M) :
    ∃! Q : LinearMap.BilinForm ℤ (H₂ M), Manifold.IsHomologyIntersectionForm o Q :=
  Manifold.existsUnique_isHomologyIntersectionForm_halfSpace o fun _ hμ x =>
    exists_isCapClass hμ x

variable {Q : LinearMap.BilinForm ℤ (H₂ M)}

/-- The value of the form is that of a cocycle dual to the first class on the second. -/
theorem form_apply (hQ : Manifold.IsHomologyIntersectionForm o Q) {μ : singularChain M (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle o μ) {α : singularCocyclesB ℤ M ℤ 2} {x : H₂ M}
    (hα : Manifold.IsHomologyIntersectionForm.IsCapClass μ α.1 x) (y : H₂ M) :
    Q x y = singularCocycleEval ℤ 2 α y :=
  hQ.apply_eq_singularCocycleEval rigid hμ
    (α := ⟨α.1, mem_relativeCocycles_of_mem α.2⟩) hα y

/-- The form is symmetric. -/
theorem form_symm (hQ : Manifold.IsHomologyIntersectionForm o Q) (x y : H₂ M) :
    Q x y = Q y x := by
  obtain ⟨μ, hμ⟩ := exists_fundamentalCycle o
  obtain ⟨α, hα⟩ := exists_isCapClass hμ x
  obtain ⟨β, hβ⟩ := exists_isCapClass hμ y
  rw [hQ.2 μ α β x y hμ hα hβ, hQ.2 μ β α y x hμ hβ hα,
    Manifold.linearCombination_cochainCup_comm_of_mem_relativeCocycles hμ.2.1 α.2 β.2]
  norm_num

/-- **Poincaré duality**: the form of a closed four-manifold without first homology is
unimodular. -/
theorem form_bijective [PathConnectedSpace M]
    (hH : Subsingleton ((singularChainsOver ℤ M).homology 1))
    (hQ : Manifold.IsHomologyIntersectionForm o Q) : Function.Bijective Q := by
  obtain ⟨μ, hμ⟩ := exists_fundamentalCycle o
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨α, hα⟩ := exists_isCapClass hμ x
    have h0 : singularCohomologyB.kronecker ℤ M ℤ 2
        (Submodule.Quotient.mk ⟨α.1, α.2.2⟩) = 0 := LinearMap.ext fun y => by
      refine (form_apply hQ hμ (α := ⟨α.1, α.2.2⟩) hα y).symm.trans ?_
      rw [hx]
    rw [← map_zero (singularCohomologyB.kronecker ℤ M ℤ 2)] at h0
    obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1
      ((Submodule.Quotient.mk_eq_zero _).1
        ((singularCohomologyB.kronecker_two_bijective ℤ M ℤ hH).1 h0))
    have hzero : ∃ w, singularChainBoundary M (2 + 1) w = capChain 2 2 (2 + 2) α.1 μ - 0 := by
      refine ⟨(-1 : ℤ) ^ (2 + 1) • capChain (2 + 1) 1 (2 + 2) ψ μ, ?_⟩
      rw [map_smul, sub_zero, ← capChain_singularCoboundary 2 1 (2 + 2) rfl ψ μ
        (boundary_fundamentalCycle hμ)]
      exact congrArg (fun φ => capChain 2 2 (2 + 2) φ μ) hψ
    rw [hα.eq_cycleClass, (cycleClass_symm_eq_iff _ 0
      (singularChainBoundary_capChain_eq_zero 2 2 (2 + 2) rfl α.1 α.2.2 μ
        (boundary_fundamentalCycle hμ)) (map_zero _)).2 hzero,
      map_zero (singularChainLinearEquivFinsupp ℤ M 2).symm]
    exact cycleClass_zero ℤ 2
  · intro f
    obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq f
    obtain ⟨x, hx⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass (p := 2)
      (mem_relativeCocycles_of_mem φ.2) hμ.2.1
    exact ⟨x, LinearMap.ext fun y => (form_apply hQ hμ hx y).trans (LinearMap.congr_fun hφ y)⟩

end HandleCalculus.Wall
