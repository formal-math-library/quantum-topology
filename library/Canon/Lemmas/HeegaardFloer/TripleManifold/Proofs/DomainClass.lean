/-
Two-cycles of the four-manifold of a pointed triple and triply periodic domains.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.BoundaryClass
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.SecondHomology
import Canon.Lemmas.HeegaardFloer.TwoHandleTriple.Proofs.PeriodicChain
import Canon.Lemmas.RelativeCohomology.IntegralDetection

/-!
# Two-cycles of the four-manifold of a pointed triple

Every two-cycle of the four-manifold of a pointed triple has a unique boundary in the circles of the
three families, and this is the boundary of a triply periodic domain.

## Main definitions

* `FloerAnalysis.TripleManifold.circles hT`: the circles of the three families.

## Main results

All names are in the namespace `FloerAnalysis.TripleManifold`.

* `exists_hasCircleBoundary`, `HasCircleBoundary.unique`: existence and uniqueness of the boundary.
* `HasCircleBoundary.exists_hasPeriodicBoundary`: the domain with this boundary.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] [T2Space X] {h : Space ι ≃ₜ X}

/-- The three families of a pointed triple consist of attaching circles. -/
theorem isAttachingFamily (hT : IsPointedTriple a b c z) (i : Fin 3) :
    IsAttachingFamily (![a, b, c] i) z := by
  fin_cases i
  exacts [hT.2.1, hT.2.2.1, hT.2.2.2.1]

/-- The circles of the three families of a pointed triple. -/
def circles (hT : IsPointedTriple a b c z) (i : Fin 3) (k : Fin d) : C(Circle, S) :=
  circleMap ((isAttachingFamily hT i).1 k)

/-- Attaching circles are independent in the homology of the surface. -/
theorem eq_zero_of_boundary_eq_sum (hS : Surface.IsOfType S d 0 0) {g : Fin d → Circle → S}
    (hg : IsAttachingFamily g z) {j : Fin d → ℤ} {v : singularChain S 2}
    (hv : singularChainBoundary S 2 v = ∑ k, j k • loopChain (circleMap (hg.1 k))) : j = 0 := by
  have := hS.compactSpace
  obtain ⟨u, hu⟩ := exists_dual_maps hg
  funext i
  have h1 := sum_degree_eq_zero_of_boundary hS hv (cls (u i))
  simpa [degree_cls, hu] using h1

/-- There are open sets around the pieces of the four-manifold of a triple. -/
theorem exists_isSideCover_of_isHandlebodyOf (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) : ∃ U V H, IsSideCover h U V H := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty X := ⟨edge h z⟩
  have : CompactSpace (Manifold3.handlebody d) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody d)
  obtain ⟨ρ, G, hρ⟩ := TopManifold.exists_isCollarSqueeze (n := 3)
    (TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      Manifold3.exists_handlebody_halfSpaceChart d x)
  refine exists_isSideCover (fun i => (hι i).isEmbedding.injective) hρ fun i => ?_
  rw [Manifold3.boundary_handlebody]
  exact Set.ext fun u => (hι i).mem_range_iff u

variable {ζ : singularChain X 2} {j j' : Fin 3 → Fin d → ℤ}

/-- **Every two-cycle** is made of a chain of the surface with boundary in the circles and of chains
in the pieces of the sides. -/
theorem exists_hasCircleBoundary (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (hζ : singularChainBoundary X 2 ζ = 0) :
    ∃ j, HasCircleBoundary h (circles hT) ζ j := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  obtain ⟨U, V, H, hc⟩ := exists_isSideCover_of_isHandlebodyOf (h := h) hT hι
  exact hc.exists_hasCircleBoundary (fun i => (hι i).isEmbedding) (fun i γ w hγ hw =>
    IsHandlebodyOf.exists_eq_sum_loopChain_add (ι := ⟨ι i, (hι i).isEmbedding.continuous⟩) (hι i)
      hT.1 (isAttachingFamily hT i) hγ hw) hζ

/-- A cycle off the piece of a side has no boundary in its circles. -/
theorem HasCircleBoundary.eq_zero_of_mem (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (hj : HasCircleBoundary h (circles hT) ζ j)
    {i : Fin 3} (hζ : ζ ∈ singularChainsIn X (part h {i}ᶜ) 2) : j i = 0 := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  obtain ⟨U, V, H, hc⟩ := exists_isSideCover_of_isHandlebodyOf (h := h) hT hι
  obtain ⟨v, hv⟩ := hc.exists_boundary_eq_sum (fun i => (hι i).isEmbedding) hj hζ
  exact eq_zero_of_boundary_eq_sum hT.1 (isAttachingFamily hT i) hv

/-- **The boundary in the circles is unique.** -/
theorem HasCircleBoundary.unique (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (hj : HasCircleBoundary h (circles hT) ζ j)
    (hj' : HasCircleBoundary h (circles hT) ζ j') : j = j' := by
  have h1 := hj.combination 1 (-1) hj'
  rw [one_smul, one_smul, neg_one_smul, neg_one_smul, add_neg_cancel] at h1
  exact add_neg_eq_zero.1 (funext fun i => h1.eq_zero_of_mem hT hι (i := i) (Submodule.zero_mem _))

/-- The boundary in the circles is a linear map on the two-cycles. -/
theorem exists_linearMap_hasCircleBoundary (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) :
    ∃ J : relativeCycles X (∅ : Set X) 2 →ₗ[ℤ] (Fin 3 → Fin d → ℤ),
      ∀ ζ : relativeCycles X (∅ : Set X) 2, HasCircleBoundary h (circles hT) ζ (J ζ) := by
  choose J hJ using fun ζ : relativeCycles X (∅ : Set X) 2 =>
    exists_hasCircleBoundary (h := h) hT hι
      (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ζ)
  refine ⟨(AddMonoidHom.mk' J fun ζ ζ' => ?_).toIntLinearMap, hJ⟩
  have h1 := (hJ ζ).combination 1 1 (hJ ζ')
  simp only [one_smul] at h1
  exact (hJ (ζ + ζ')).unique hT hι h1

omit [T2Space X] in
/-- The boundary in the circles of a two-cycle is the boundary of a triply periodic domain. -/
theorem HasCircleBoundary.exists_hasPeriodicBoundary (hT : IsPointedTriple a b c z)
    (hj : HasCircleBoundary h (circles hT) ζ j) :
    ∃ P, HasPeriodicBoundary a b c z P (j 0) (j 1) (j 2) := by
  obtain ⟨p, -, -, hp, -⟩ := hj
  refine exists_periodicBoundary hT (LinearMap.ext fun u => ?_)
  have h1 := sum_degree_eq_zero_of_boundary hT.1 (ι := Fin 3 × Fin d)
    (hp.trans (Fintype.sum_prod_type fun x : Fin 3 × Fin d =>
      j x.1 x.2 • loopChain (circles hT x.1 x.2)).symm) u
  rw [Fintype.sum_prod_type, Fin.sum_univ_three] at h1
  simp only [LinearMap.add_apply, circleSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact h1

/-- The two-cycles of a domain have the boundary of the domain in the circles. -/
theorem IsDomainCycle.hasCircleBoundary_circles [ChartedSpace (EuclideanHalfSpace 4) X]
    (hT : IsPointedTriple a b c z) (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i))
    (hζ : IsDomainCycle h a b c (j 0) (j 1) (j 2) ζ) : HasCircleBoundary h (circles hT) ζ j := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  exact IsDomainCycle.hasCircleBoundary (g := circles hT) (fun i => (hι i).isEmbedding) hζ

end FloerAnalysis.TripleManifold
