/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.FurtherTheory.RhoInvariant.Splice
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.SingularHomology.TorusTwoCyclic

/-!
# Cycles of a splice

A 3-cycle of a splice is, up to a boundary, the sum of chains in the two pieces.  Their boundaries
are opposite cycles of the common torus, which bound in the solid torus; so one chain of the solid
torus completes both summands to cycles of the two manifolds.

## Main results

* `FurtherTheory.RhoInvariant.IsSplice.exists_cycles`: the two cycles.
-/

open Set Metric Topology AlgebraicTopology FarTopology.Rho TopologicalFour.InfiniteRank

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- A cycle is, up to a boundary, the sum of chains in the two sets of a collapse. -/
theorem exists_boundary_eq_sub_pieces {X : Type} [TopologicalSpace X] {A B : Set X}
    (c : Collapse A B) {n : ℕ} {z : singularChain X n} (hz : singularChainBoundary X n z = 0) :
    ∃ zA ∈ singularChainsIn X A n, ∃ zB ∈ singularChainsIn X B n, ∃ w : singularChain X (n + 1),
      singularChainBoundary X (n + 1) w = z - zA - zB := by
  obtain ⟨e, -, a, ha, b, hb, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    (isOpen_interior (s := c.U)) (isOpen_interior (s := B)) (c := z)
    ((mem_singularChainsIn_iff z).2 fun σ _ t => c.cover.symm.subset (mem_univ _))
    (by rw [hz]; exact zero_mem _)
  let H : C(unitInterval × X, X) := c.H.comp ⟨fun p => (p.1, p.2), by fun_prop⟩
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H n z
  have h0 : homotopySlice H 0 = ContinuousMap.id X := ContinuousMap.ext c.zero
  rw [hr0 hz, h0, sub_zero] at hr
  refine ⟨singularChainPush n (homotopySlice H 1) a, ?_,
    singularChainPush n (homotopySlice H 1) b, ?_,
    singularChainPush (n + 1) (homotopySlice H 1) e - prismOperator H n z, ?_⟩
  · exact singularChainPush_mem_singularChainsIn n _ (fun x hx => c.mapsU x (interior_subset hx)) ha
  · exact singularChainPush_mem_singularChainsIn n _ (fun x hx => c.mapsB x (interior_subset hx)) hb
  · have h1 : singularChainBoundary X (n + 1) (singularChainPush (n + 1) (homotopySlice H 1) e) =
        singularChainPush n (homotopySlice H 1) (z - a - b) :=
      (singularChainBoundary_singularChainPush (n + 1) (homotopySlice H 1) e).trans (congrArg _ he)
    rw [map_sub, h1, hr, map_sub, map_sub,
      show singularChainPush n (ContinuousMap.id X) z = z from Finsupp.mapDomain_id]
    abel

/-- In a solid torus every cycle of degree two is a boundary. -/
theorem exists_boundary_eq_solidTorus {t : singularChain (Circle × closedBall (0 : ℂ) 1) 2}
    (ht : singularChainBoundary _ 2 t = 0) : ∃ s, singularChainBoundary _ 3 s = t := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (closedBall (0 : ℂ) 1)
  let h : ContinuousMap.HomotopyEquiv (Circle × closedBall (0 : ℂ) 1) Circle :=
    ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr e).trans
      (Homeomorph.prodPUnit Circle).toHomotopyEquiv
  have := SingularHomology.subsingleton_singularHomology_circle (n := 2) le_rfl
  exact exists_singularChainBoundary_eq_of_subsingleton (n := 1)
    (singularHomologyLinearEquivOfHomotopyEquiv
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 h).toEquiv.subsingleton t ht

/-- The closed solid torus. -/
def solid {M : Type} [TopologicalSpace M] (η : C(Circle × ℂ, M)) :
    C(Circle × closedBall (0 : ℂ) 1, M) := ⟨fun p => η (p.1, p.2), by fun_prop⟩

/-- The inclusion of the complement of the open solid torus. -/
def outsideIncl {M : Type} [TopologicalSpace M] (η : C(Circle × ℂ, M)) : C(Outside η, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The torus of the solid torus. -/
def solidRim : C(Circle × Circle, Circle × closedBall (0 : ℂ) 1) :=
  ⟨fun p => (p.1, ⟨p.2, mem_closedBall_zero_iff.2 p.2.norm_coe.le⟩), by fun_prop⟩

/-- The torus in the complement is that of the solid torus. -/
theorem push_rim {M : Type} [TopologicalSpace M] {η : C(Circle × ℂ, M)} (hη : IsOpenEmbedding η)
    {n : ℕ} (t : singularChain (Circle × Circle) n) :
    singularChainPush n (outsideIncl η) (singularChainPush n (rim hη) t) =
      singularChainPush n (solid η) (singularChainPush n solidRim t) := by
  rw [← singularChainPush_comp, ← singularChainPush_comp]
  rfl

/-- **A cycle of a splice** is, up to a boundary, the sum of chains in the two pieces which a
chain of the solid torus completes to cycles of the two spaces, with opposite signs. -/
theorem IsSplice.exists_cycles {M N L : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace L] [T2Space N] {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)}
    {f : C(Outside η, L)} {g : C(Outside ν, L)} (h : IsSplice η ν f g) {z : singularChain L 3}
    (hz : singularChainBoundary L 3 z = 0) :
    ∃ (a : singularChain (Outside η) 3) (b : singularChain (Outside ν) 3)
      (s : singularChain (Circle × closedBall (0 : ℂ) 1) 3) (w : singularChain L 4),
      singularChainBoundary L 4 w = z - singularChainPush 3 f a - singularChainPush 3 g b ∧
        singularChainBoundary M 3
          (singularChainPush 3 (outsideIncl η) a + singularChainPush 3 (solid η) s) = 0 ∧
        singularChainBoundary N 3
          (singularChainPush 3 (outsideIncl ν) b - singularChainPush 3 (solid ν) s) = 0 := by
  obtain ⟨c, -⟩ := h.exists_collapse
  obtain ⟨zA, hA, zB, hB, w, hw⟩ := exists_boundary_eq_sub_pieces c hz
  obtain ⟨a, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    h.isClosedEmbedding_left.isEmbedding hA
  obtain ⟨b, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    h.isClosedEmbedding_right.isEmbedding hB
  have hd := congrArg (singularChainBoundary L 3) hw
  rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, hz, zero_sub,
    singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush] at hd
  have hab : singularChainPush 2 f (singularChainBoundary _ 3 a) =
      -singularChainPush 2 g (singularChainBoundary _ 3 b) := by
    rw [eq_neg_iff_add_eq_zero, ← neg_eq_zero, neg_add']
    exact hd.symm
  obtain ⟨t, ht⟩ := exists_singularChainPush_eq_of_isEmbedding
    (f := f.comp (rim h.left)) (h.isClosedEmbedding_left.isEmbedding.comp (isEmbedding_rim h.left))
    (c := singularChainPush 2 f (singularChainBoundary _ 3 a))
    (singularChainsIn_mono h.inter_subset 2 (mem_singularChainsIn_inter
      (singularChainPush_mem_singularChainsIn_of_forall 2 f (fun x => mem_range_self x) _) (by
        rw [hab]
        exact neg_mem (singularChainPush_mem_singularChainsIn_of_forall 2 g
          (fun x => mem_range_self x) _))))
  have hta : singularChainPush 2 (rim h.left) t = singularChainBoundary _ 3 a :=
    singularChainPush_injective 2 h.isClosedEmbedding_left.injective (by
      rw [← ht, singularChainPush_comp])
  have htb : singularChainPush 2 (rim h.right) t = -singularChainBoundary _ 3 b :=
    singularChainPush_injective 2 h.isClosedEmbedding_right.injective (by
      rw [map_neg, ← hab, ← ht, h.comp_rim, singularChainPush_comp])
  have ht0 : singularChainBoundary _ 2 t = 0 := singularChainPush_injective 1
    (isEmbedding_rim h.left).injective (by
      rw [map_zero]
      have h1 := singularChainBoundary_singularChainPush 2 (rim h.left) t
      rw [hta, singularChainBoundary_singularChainBoundary] at h1
      exact h1.symm)
  obtain ⟨s, hs⟩ := exists_boundary_eq_solidTorus (t := singularChainPush 2 solidRim (-t)) (by
    rw [singularChainBoundary_singularChainPush, map_neg, ht0, neg_zero, map_zero])
  have hb' : singularChainBoundary _ 3 b = -singularChainPush 2 (rim h.right) t := by
    rw [htb, neg_neg]
  refine ⟨a, b, s, w, hw, ?_, ?_⟩
  · rw [map_add, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
      hs, ← hta, map_neg, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact push_rim h.left t
  · rw [map_sub, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
      hs, hb', map_neg, map_neg, map_neg, sub_neg_eq_add, neg_add_eq_zero]
    exact push_rim h.right t

end FurtherTheory.RhoInvariant

end
