/-
Two-chains of a surface bounded by the circles of a triply periodic domain, and discs as two-chains.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.CobordismDegree.SurfacePeriods
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Triply periodic domains as chains

The boundary of a triply periodic domain, a combination of circles of the three families, is the
boundary of a singular two-chain of the surface.  A circle that bounds a disc is the boundary of a
two-chain on the disc.

## Main results

* `FloerTheory.CobordismDegree.exists_boundary_eq_of_hasPeriodicBoundary`: the chain of the surface.
* `FloerTheory.CobordismDegree.exists_boundary_eq_loopChain_of_disc`: the chain of a disc.
-/

open AlgebraicTopology Bruschlinsky FloerTheory.AbsoluteGrading FloerAnalysis FundamentalGroup Set
  SingularSimplex
open scoped Manifold

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The chain of a closed curve is the simplex of its loop. -/
theorem loopChain_eq_single {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    loopChain γ = Finsupp.single (ofPath (circleLoop γ)) 1 := by
  rw [loopChain]
  refine congrArg (Finsupp.single · 1) (ext_toMap fun s => ?_)
  rw [toMap_ofPath]
  show γ (Circle.loopSimplex s) = _
  rw [Circle.loopSimplex_apply]
  rfl

/-- A combination of closed curves of a closed surface bounds when its degrees on all maps to the
circle vanish. -/
theorem exists_boundary_eq_of_forall_degree {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {ι : Type*} (s : Finset ι) (n : ι → ℤ) (c : ι → C(Circle, S))
    (h : ∀ u : H1 S, ∑ i ∈ s, n i * degree (c i) u = 0) :
    ∃ p : singularChain S 2, singularChainBoundary S 2 p = ∑ i ∈ s, n i • loopChain (c i) := by
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨E, b, hb, -⟩ := exists_coordinates hS x
  choose q hq using fun i => exists_representsLoop x (c i)
  refine exists_boundary_eq_sum_loopChain s n c q (fun i _ => hq i)
    (E.injective (funext fun j => ?_))
  rw [← hb, map_sum, map_zero, Pi.zero_apply, ← h (b j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, loopPairing_eq_degree (hq i), smul_eq_mul]

/-- **The boundary of a triply periodic domain bounds** a chain of the surface. -/
theorem exists_boundary_eq_of_hasPeriodicBoundary {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b c : Fin d → Circle → S} {z : S} (hT : IsPointedTriple a b c z)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∃ p : singularChain S 2, singularChainBoundary S 2 p =
      ∑ i, ja i • loopChain (circleMap (hT.2.1.1 i)) +
        (∑ i, jb i • loopChain (circleMap (hT.2.2.1.1 i)) +
          ∑ i, jc i • loopChain (circleMap (hT.2.2.2.1.1 i))) := by
  obtain ⟨p, hp⟩ := exists_boundary_eq_of_forall_degree hT.1 Finset.univ
    (Sum.elim ja (Sum.elim jb jc)) (Sum.elim (fun i => circleMap (hT.2.1.1 i))
      (Sum.elim (fun i => circleMap (hT.2.2.1.1 i)) fun i => circleMap (hT.2.2.2.1.1 i)))
    fun u => by
      have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
      simp only [circleSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul] at h
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
      exact h
  refine ⟨p, hp.trans ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

/-- **A circle that bounds a disc** is the boundary of a chain on the disc. -/
theorem exists_boundary_eq_loopChain_of_disc {X : Type} [TopologicalSpace X] {H : Set X}
    {F : Metric.closedBall (0 : ℂ) 1 → X} (hF : Continuous F) (hH : range F ⊆ H)
    {γ : C(Circle, X)} (h : ∀ (w : Metric.closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u →
      F w = γ u) :
    ∃ p ∈ singularChainsIn X H 2, singularChainBoundary X 2 p = loopChain γ := by
  let δ : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨q, hq⟩ := exists_representsLoop (δ 1) δ
  have hq1 : Additive.ofMul (Abelianization.of q) = 0 := by
    rw [Subsingleton.elim q 1]
    exact congrArg Additive.ofMul (map_one Abelianization.of)
  obtain ⟨p, hp⟩ := exists_boundary_eq_sum_loopChain {()} (fun _ => 1) (fun _ => δ) (fun _ => q)
    (fun _ _ => hq) (by rw [Finset.sum_singleton, one_smul, hq1])
  rw [Finset.sum_singleton, one_smul] at hp
  refine ⟨singularChainPush 2 ⟨F, hF⟩ p, singularChainPush_mem_singularChainsIn_of_forall 2 _
    (fun w => hH (mem_range_self w)) p, ?_⟩
  rw [singularChainBoundary_singularChainPush, hp]
  exact (lmapDomain_loopChain ⟨F, hF⟩ δ).trans
    (congrArg loopChain (ContinuousMap.ext fun u => h (δ u) u rfl))

/-- Circles that bound discs in a set: every combination of them is the boundary of a chain of the
set. -/
theorem exists_boundary_eq_sum_of_discs {X : Type} [TopologicalSpace X] {H : Set X} {d : ℕ}
    {γ : Fin d → C(Circle, X)} (h : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → X, Continuous F ∧
      range F ⊆ H ∧ ∀ (w : Metric.closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = γ i u)
    (j : Fin d → ℤ) :
    ∃ p ∈ singularChainsIn X H 2, singularChainBoundary X 2 p = ∑ i, j i • loopChain (γ i) := by
  choose F hF hH hγ using h
  choose p hp hpd using fun i => exists_boundary_eq_loopChain_of_disc (hF i) (hH i) (hγ i)
  refine ⟨∑ i, j i • p i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp i), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hpd]

end FloerTheory.CobordismDegree

end
