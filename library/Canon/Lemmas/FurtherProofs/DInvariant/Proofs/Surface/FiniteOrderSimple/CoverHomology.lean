import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# A finite covering whose homology is not spanned by lifts of simple closed curves

Let `K` be a normal subgroup of finite index of the fundamental group of a surface and `θ` a
nontrivial homomorphism of `K` to a commutative group that kills every power in `K` of a simple
element. In the covering of `K` every closed curve over a simple closed curve `c` is carried to a
power of a simple element, so the linear form on the first homology given by `θ` is nonzero and
vanishes on all such curves, in particular on the lifts of `c`.
-/

noncomputable section

open Topology FundamentalGroup

namespace FurtherProofs.DInvariant.Surface.FiniteOrderSimple

/-- An element representing a closed curve `c ∘ δ` is the power, by the degree of `δ`, of an
element representing `c`. -/
theorem exists_eq_zpow_of_representsLoop_comp {X : Type*} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} (c : C(Circle, X)) (δ : C(Circle, Circle))
    (hg : RepresentsLoop g (c.comp δ)) :
    ∃ y : FundamentalGroup X x, RepresentsLoop y c ∧ g = y ^ Circle.degree δ := by
  obtain ⟨q, hq⟩ := hg
  set u := (Circle.fundamentalGroupEquiv (δ 1)).symm (Multiplicative.ofAdd 1) with hu
  have hrep : RepresentsLoop u (ContinuousMap.id Circle) := by
    rw [Circle.representsLoop_iff, hu, MulEquiv.apply_symm_apply, Circle.degree_id]
  have hδ : circleClass δ = u ^ Circle.degree δ := by
    refine (Circle.fundamentalGroupEquiv (δ 1)).injective ?_
    rw [Circle.fundamentalGroupEquiv_circleClass, map_zpow, hu, MulEquiv.apply_symm_apply,
      ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨(fundamentalGroupMulEquivOfPath q).symm (FundamentalGroup.map c (δ 1) u),
    (representsLoop_mulEquivOfPath_iff q).1 ?_, (fundamentalGroupMulEquivOfPath q).injective ?_⟩
  · rw [MulEquiv.apply_symm_apply]
    exact hrep.map c
  · refine Eq.trans (b := FundamentalGroup.map c (δ 1) (circleClass δ)) hq ?_
    rw [hδ, map_zpow, map_zpow, MulEquiv.apply_symm_apply]

/-- A closed curve that runs inside an embedded circle factors through it. -/
theorem exists_comp_eq_of_range_subset {X : Type*} [TopologicalSpace X] {c f : C(Circle, X)}
    (hc : IsEmbedding c) (hf : ∀ z, f z ∈ Set.range c) : ∃ δ : C(Circle, Circle), c.comp δ = f := by
  choose δ hδ using hf
  refine ⟨⟨δ, hc.continuous_iff.2 ?_⟩, ContinuousMap.ext hδ⟩
  rw [show (c : Circle → X) ∘ δ = f from funext hδ]
  exact f.continuous

end FurtherProofs.DInvariant.Surface.FiniteOrderSimple
