/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellCycle
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.LowFilling
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.SimplexSphere
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.TietzeExtension

/-!
# Singular chains as images of compact manifolds

Up to a boundary, every singular chain of dimension two, three or four is the image of a compact
oriented manifold whose boundary is mapped by a cellular map. For one simplex the boundary is a
sphere, which bounds, and the map to the simplex extends.

## Main definitions and results

* `FurtherTheorems.StableTheory.CellFilling`: a compact manifold for a singular chain.
* `FurtherTheorems.StableTheory.nonempty_cellFilling`: every chain has one.
-/

open scoped Manifold ContDiff
open Set Function BordismB AlgebraicTopology

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The standard simplex is a retract of the space. -/
theorem exists_retraction_stdSimplex (n : ℕ) :
    ∃ r : C(Fin (n + 1) → ℝ, stdSimplex ℝ (Fin (n + 1))),
      ∀ t : stdSimplex ℝ (Fin (n + 1)), r t = t := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let T : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, max (x i) 0
  have hT : Continuous T :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).max continuous_const
  have hM : ∀ x, 0 < max (T x) 1 := fun x => lt_max_of_lt_right one_pos
  refine ⟨⟨fun x => ⟨fun i => (max (x i) 0 + max (1 - T x) 0 / (n + 1)) / max (T x) 1,
    fun i => ?_, ?_⟩, Continuous.subtype_mk (continuous_pi fun i => ?_) _⟩, fun t => ?_⟩
  · have := hM x
    positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, div_eq_one_iff_eq (hM x).ne']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    rw [mul_div_cancel₀ _ hn.ne']
    show T x + _ = _
    rcases le_total (T x) 1 with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]
      ring
    · rw [max_eq_right (by linarith), max_eq_left h, add_zero]
  · exact (((continuous_apply i).max continuous_const).add
      (((continuous_const.sub hT).max continuous_const).div_const _)).div
        (hT.max continuous_const) fun x => (hM x).ne'
  · have h1 : T t = 1 := by
      rw [← stdSimplex.sum_eq_one t]
      exact Finset.sum_congr rfl fun i _ => max_eq_left (t.2.1 i)
    ext i
    show (max (t i) 0 + max (1 - T t) 0 / (n + 1)) / max (T t) 1 = t i
    rw [h1, show max (t i) 0 = t i from max_eq_left (t.2.1 i)]
    simp

/-- Maps to a simplex extend. -/
theorem tietzeExtension_stdSimplex (n : ℕ) : TietzeExtension (stdSimplex ℝ (Fin (n + 1))) := by
  obtain ⟨r, hr⟩ := exists_retraction_stdSimplex n
  exact TietzeExtension.of_retract ⟨Subtype.val, continuous_subtype_val⟩ r (ContinuousMap.ext hr)

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- A compact oriented manifold with a map to `X`, cellular on the boundary, whose fundamental
chain is sent to a singular chain `c` up to a boundary. -/
structure CellFilling (c : singularChain X (m + 1)) where
  /-- The incoming end. -/
  source : ClosedOrientedManifold m
  /-- It has no points. -/
  isEmpty_source : IsEmpty source.carrier
  /-- The boundary. -/
  target : ClosedOrientedManifold m
  /-- The map of the boundary. -/
  map : C(target.carrier, X)
  /-- Its cells. -/
  cells : CellularMap target map
  /-- Their chain is the boundary of `c`. -/
  chain_cells : cells.chain = singularChainBoundary X (m + 1) c
  /-- A fundamental cycle of the boundary. -/
  cycle : singularChain target.carrier m
  /-- It is made of cells. -/
  isCellCycle_cycle : cells.IsCellCycle cycle
  /-- The compact manifold. -/
  bordism : BordismB source target
  /-- Its map. -/
  extension : C(bordism.carrier, X)
  /-- The map extends that of the boundary. -/
  extension_comp_outEnd : extension.comp bordism.outEnd = map
  /-- A fundamental cycle of the compact manifold. -/
  chain : singularChain bordism.carrier (m + 1)
  /-- It is one. -/
  isFundamentalCycle_chain : Manifold.IsFundamentalCycle bordism.orientation chain
  /-- Its boundary is that of the boundary. -/
  boundary_chain : singularChainBoundary bordism.carrier (m + 1) chain =
    singularChainPush m bordism.outEnd cycle
  /-- The difference of `c` and the image. -/
  difference : singularChain X (m + 2)
  /-- It is the boundary of this chain. -/
  boundary_difference : singularChainBoundary X (m + 2) difference =
    singularChainPush (m + 1) extension chain - c

namespace CellFilling

/-- The sum of two chains belongs to the disjoint union. -/
def add {c c' : singularChain X (m + 1)} (F : CellFilling c) (F' : CellFilling c') :
    CellFilling (c + c') where
  source := F.source.sum F'.source
  isEmpty_source :=
    have := F.isEmpty_source
    have := F'.isEmpty_source
    inferInstanceAs (IsEmpty (F.source.carrier ⊕ F'.source.carrier))
  target := F.target.sum F'.target
  map := sumMap F.map F'.map
  cells := F.cells.sum F'.cells
  chain_cells := by rw [CellularMap.chain_sum, F.chain_cells, F'.chain_cells, map_add]
  cycle := _
  isCellCycle_cycle := F.isCellCycle_cycle.sum F'.isCellCycle_cycle
  bordism := F.bordism.sum F'.bordism
  extension := ⟨Sum.elim F.extension F'.extension,
    F.extension.continuous.sumElim F'.extension.continuous⟩
  extension_comp_outEnd := ContinuousMap.ext <| by
    rintro (x | x)
    · exact DFunLike.congr_fun F.extension_comp_outEnd x
    · exact DFunLike.congr_fun F'.extension_comp_outEnd x
  chain := singularChainPush (m + 1) (⟨Sum.inl, continuous_inl⟩ :
      C(F.bordism.carrier, F.bordism.carrier ⊕ F'.bordism.carrier)) F.chain +
    singularChainPush (m + 1) (⟨Sum.inr, continuous_inr⟩ :
      C(F'.bordism.carrier, F.bordism.carrier ⊕ F'.bordism.carrier)) F'.chain
  isFundamentalCycle_chain := F.isFundamentalCycle_chain.sum F'.isFundamentalCycle_chain
  boundary_chain := by
    have h1 := singularChainBoundary_singularChainPush (m + 1) (⟨Sum.inl, continuous_inl⟩ :
      C(F.bordism.carrier, F.bordism.carrier ⊕ F'.bordism.carrier)) F.chain
    have h2 := singularChainBoundary_singularChainPush (m + 1) (⟨Sum.inr, continuous_inr⟩ :
      C(F'.bordism.carrier, F.bordism.carrier ⊕ F'.bordism.carrier)) F'.chain
    refine (map_add _ _ _).trans ((congrArg₂ _ h1 h2).trans ?_)
    refine Eq.trans ?_ (map_add _ _ _).symm
    rw [F.boundary_chain, F'.boundary_chain]
    refine congrArg₂ _ ((singularChainPush_comp m _ _ _).symm.trans ?_)
      ((singularChainPush_comp m _ _ _).symm.trans ?_)
    · exact singularChainPush_comp m (F.bordism.sum F'.bordism).outEnd
        (⟨Sum.inl, continuous_inl⟩ : C(F.target.carrier, (F.target.sum F'.target).carrier)) F.cycle
    · exact singularChainPush_comp m (F.bordism.sum F'.bordism).outEnd
        (⟨Sum.inr, continuous_inr⟩ : C(F'.target.carrier, (F.target.sum F'.target).carrier))
        F'.cycle
  difference := F.difference + F'.difference
  boundary_difference := by
    have h1 : ∀ (c : singularChain F.bordism.carrier (m + 1))
        (c' : singularChain F'.bordism.carrier (m + 1)),
        singularChainPush (m + 1) (⟨Sum.elim F.extension F'.extension,
          F.extension.continuous.sumElim F'.extension.continuous⟩ : C(_, X))
          (singularChainPush (m + 1) (⟨Sum.inl, continuous_inl⟩ :
            C(F.bordism.carrier, F.bordism.carrier ⊕ F'.bordism.carrier)) c +
          singularChainPush (m + 1) (⟨Sum.inr, continuous_inr⟩ :
            C(F'.bordism.carrier, F.bordism.carrier ⊕ F'.bordism.carrier)) c') =
        singularChainPush (m + 1) F.extension c + singularChainPush (m + 1) F'.extension c' :=
      fun c c' => by
        rw [map_add, ← singularChainPush_comp, ← singularChainPush_comp]
        rfl
    refine (map_add _ _ _).trans ((congrArg₂ _ F.boundary_difference
      F'.boundary_difference).trans ((sub_add_sub_comm _ _ _ _).trans
        (congrArg (· - (c + c')) (h1 F.chain F'.chain).symm)))

/-- The negative of a chain belongs to the opposite orientation. -/
def neg {c : singularChain X (m + 1)} (F : CellFilling c) : CellFilling (-c) where
  source := F.source.reverse
  isEmpty_source := F.isEmpty_source
  target := F.target.reverse
  map := F.map
  cells := F.cells.reverse
  chain_cells := by rw [CellularMap.chain_reverse, F.chain_cells, map_neg]
  cycle := -F.cycle
  isCellCycle_cycle := F.isCellCycle_cycle.reverse
  bordism := F.bordism.mate.reverse
  extension := F.extension
  extension_comp_outEnd := F.extension_comp_outEnd
  chain := -F.chain
  isFundamentalCycle_chain := Manifold.IsFundamentalCycle.neg F.isFundamentalCycle_chain
  boundary_chain := (map_neg (singularChainBoundary F.bordism.carrier (m + 1)) F.chain).trans
    ((congrArg Neg.neg F.boundary_chain).trans
      (map_neg (singularChainPush m F.bordism.outEnd) F.cycle).symm)
  difference := -F.difference
  boundary_difference := by
    have h1 : singularChainPush (m + 1) F.extension (-F.chain) =
      -singularChainPush (m + 1) F.extension F.chain := map_neg _ _
    rw [map_neg, F.boundary_difference, neg_sub]
    refine Eq.trans ?_ (congrArg (· - -c) h1.symm)
    show c - _ = -_ - -c
    abel

/-- The chain of one simplex belongs to a manifold with boundary the sphere. -/
theorem nonempty_single {n : ℕ} (hn : n + 1 ≤ 3) (u : C(stdSimplex ℝ (Fin (n + 1 + 1 + 1)), X)) :
    Nonempty (CellFilling (Finsupp.single (SingularSimplex.ofMap u) 1)) := by
  obtain ⟨W⟩ := nonempty_bordism_empty (Nat.le_add_left 1 n) hn
    (ClosedOrientedManifold.sphere (n + 1))
  have := tietzeExtension_stdSimplex (n + 1 + 1)
  obtain ⟨κ, hκ'⟩ := ContinuousMap.exists_extension (e := W.outEnd)
    W.isClosedEmbedding_outCollar_zero (sphereToSimplex (n + 1))
  have hκ : κ.comp W.outEnd = sphereToSimplex (n + 1) := hκ'
  let z : singularChain (ClosedOrientedManifold.sphere (n + 1)).carrier (n + 1) :=
    (Manifold.sphereTriangulationOrientation (n + 1)).singularChain
  have hz : (boundaryCells u).IsCellCycle z := CellularMap.isCellCycle_ofTriangulation
    (M := ClosedOrientedManifold.sphere (n + 1)) _ _ _ _
  obtain ⟨y, hy⟩ := (ClosedOrientedManifold.empty (n + 1)).exists_isFundamentalCycle
  obtain ⟨w, hw, hdw⟩ := W.exists_isFundamentalCycle_boundary_eq hy hz.1
  rw [show y = 0 from Finsupp.ext fun s => isEmptyElim (SingularSimplex.toMap s
    stdSimplex.barycenter), map_zero, sub_zero] at hdw
  -- in the simplex the image of the manifold and the simplex itself have the same boundary
  let Δ := stdSimplex ℝ (Fin (n + 1 + 1 + 1))
  let e : singularChain Δ (n + 1 + 1) :=
    Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id Δ)) 1
  have he : singularChainBoundary Δ (n + 1 + 1) e =
      singularChainPush (n + 1) (sphereToSimplex (n + 1)) z :=
    (chain_boundaryCells (ContinuousMap.id Δ)).symm.trans (CellularMap.chain_ofTriangulation
      (M := ClosedOrientedManifold.sphere (n + 1)) _ _ _ _)
  have hk : singularChainBoundary Δ (n + 1 + 1) (singularChainPush (n + 1 + 1) κ w - e) = 0 := by
    rw [map_sub, he, singularChainBoundary_singularChainPush]
    refine sub_eq_zero.2 ((congrArg (singularChainPush (n + 1) κ) hdw).trans ?_)
    rw [← singularChainPush_comp, hκ]
  have : ContractibleSpace Δ :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.barycenter).2⟩
  obtain ⟨v, hv⟩ := exists_boundary_eq_of_subsingleton_homology (n + 1)
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (n := n + 1 + 1) (Nat.succ_ne_zero _) Δ) hk
  exact ⟨{
    source := ClosedOrientedManifold.empty (n + 1)
    isEmpty_source := inferInstance
    target := ClosedOrientedManifold.sphere (n + 1)
    map := u.comp (sphereToSimplex (n + 1))
    cells := boundaryCells u
    chain_cells := chain_boundaryCells u
    cycle := z
    isCellCycle_cycle := hz
    bordism := W
    extension := u.comp κ
    extension_comp_outEnd := by rw [ContinuousMap.comp_assoc, hκ]
    chain := w
    isFundamentalCycle_chain := hw
    boundary_chain := hdw
    difference := singularChainPush (n + 1 + 2) u v
    boundary_difference := by
      refine (singularChainBoundary_singularChainPush (n + 1 + 2) u v).trans
        ((congrArg (singularChainPush (n + 1 + 1) u) hv).trans ?_)
      rw [map_sub, ← singularChainPush_comp, singularChainPush_single]
      rfl }⟩

end CellFilling

/-- **Every singular chain of dimension two, three or four has a filling.** -/
theorem nonempty_cellFilling [Nonempty X] {n : ℕ} (hn : n + 1 ≤ 3)
    (c : singularChain X (n + 1 + 1)) : Nonempty (CellFilling c) := by
  have h0 : Nonempty (CellFilling (0 : singularChain X (n + 1 + 1))) := by
    obtain ⟨F⟩ := CellFilling.nonempty_single hn
      (ContinuousMap.const _ (Classical.arbitrary X))
    have F' := F.add F.neg
    rw [add_neg_cancel] at F'
    exact ⟨F'⟩
  let S : AddSubgroup (singularChain X (n + 1 + 1)) :=
    { carrier := {c | Nonempty (CellFilling c)}
      add_mem' := fun ⟨F⟩ ⟨F'⟩ => ⟨F.add F'⟩
      zero_mem' := h0
      neg_mem' := fun ⟨F⟩ => ⟨F.neg⟩ }
  show c ∈ S
  induction c using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add c c' hc hc' => exact S.add_mem hc hc'
  | single σ a =>
    have h : Finsupp.single σ a = a • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact h ▸ S.zsmul_mem (SingularSimplex.ofMap_toMap σ ▸
      CellFilling.nonempty_single hn (SingularSimplex.toMap σ)) a

end FurtherTheorems.StableTheory
