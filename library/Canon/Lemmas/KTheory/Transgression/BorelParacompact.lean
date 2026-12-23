/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.UniversalTorsor
import Canon.Lemmas.Topology.GSpace.CellComplexTOne
import Canon.Lemmas.Topology.SubordinateFamily
import Canon.FurtherNotions.BorelFrames

/-!
# The Borel construction of a compact space is paracompact

Let `E` be a free `G`-cell complex and `X` a compact Hausdorff space with an action of `G`.  Cell by
cell, each invariant open cover of `E × X` has an invariant subordinate family of functions.  So the
space `E ×_G X` is paracompact, and Hausdorff if `G` is compact.

## Main results

* `Supplements.exists_invariant_subordinate`: the invariant family of functions.
* `TopGSpace.IsFreeCellComplex.paracompactSpace_borelConstruction`: `E ×_G X` is paracompact.
* `TopGSpace.IsFreeCellComplex.t2Space_borelConstruction`: `E ×_G X` is Hausdorff.
-/

open CategoryTheory HomotopicalAlgebra Set TopCat TopGSpace Topology ZeroAtInfty

noncomputable section

namespace Supplements

attribute [local instance] pointAction continuousSMul_point

variable {G X I : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace I] [DiscreteTopology I] {E : TopGSpace G}

/-- The pairs of a point `e` of `E` and a family on `{e} × X` that is subordinate to the cover `U`
of `E × X`. -/
abbrev SubordinateFamily (U : I → Set (E.obj.V × X)) : Type :=
  {p : E.obj.V × C(X, C₀(I, ℝ)) // ∀ x, IsSubordinateAt U (p.1, x) (p.2 x)}

/-- The action of `G` on these pairs if the cover is invariant. -/
@[reducible]
def SubordinateFamily.mulAction {U : I → Set (E.obj.V × X)}
    (hU : ∀ i (g : G), ∀ p ∈ U i, g • p ∈ U i) : MulAction G (SubordinateFamily U) where
  smul g p := ⟨(g • p.1.1, p.1.2.comp ⟨fun x => g⁻¹ • x, continuous_const_smul _⟩), fun x =>
    ⟨(p.2 _).1, fun i => ⟨((p.2 _).2 i).1, fun h => by
      have h := hU i g _ (((p.2 _).2 i).2 h)
      rwa [Prod.smul_mk, ContinuousMap.coe_mk, smul_inv_smul] at h⟩⟩⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul G p.1.1) (ContinuousMap.ext fun x =>
    congrArg p.1.2 (by rw [ContinuousMap.coe_mk, inv_one, one_smul])))
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h p.1.1) (ContinuousMap.ext fun x =>
    congrArg p.1.2 (by simp only [ContinuousMap.coe_mk, mul_inv_rev, mul_smul])))

variable [IsTopologicalGroup G] [CompactSpace X] [T2Space X]

/-- A free `G`-cell complex `E` and a compact Hausdorff space `X` with an action: for each invariant
open cover of `E × X` there is an **invariant family of functions subordinate to it**. -/
theorem exists_invariant_subordinate (hE : IsFreeCellComplex G E) {U : I → Set (E.obj.V × X)}
    (hUo : ∀ i, IsOpen (U i)) (hc : ∀ p, ∃ i, p ∈ U i) (hU : ∀ i (g : G), ∀ p ∈ U i, g • p ∈ U i) :
    ∃ φ : C(E.obj.V × X, C₀(I, ℝ)), (∀ (g : G) p, φ (g • p) = φ p) ∧
      ∀ p, IsSubordinateAt U p (φ p) := by
  let _ := SubordinateFamily.mulAction hU
  let Z : TopGSpace G := gSpace G (SubordinateFamily U) (by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).eval
          ((continuous_fst.comp continuous_fst).inv.smul continuous_snd)))
  let p : Z ⟶ E := ObjectProperty.homMk
    ⟨TopCat.ofHom ⟨fun q : SubordinateFamily U => q.1.1, by fun_prop⟩, fun g => rfl⟩
  have : IsEmpty (empty G).obj.V := inferInstanceAs (IsEmpty PEmpty)
  have : HasLiftingProperty (emptyHom G E) p := hasLiftingProperty_of_transfiniteCompositions _
    ((exists_relativeCellComplex_iff _ _).1 hE) p fun n => hasLiftingProperty_cell p n
      fun (h : C(diskBoundary.{0} n, SubordinateFamily U)) k hk => by
        obtain ⟨l, hl⟩ := exists_extend_disk n
          (⟨fun a => (h a).1.2, by fun_prop⟩ : C(diskBoundary.{0} n, C(X, C₀(I, ℝ))))
        have : CompactSpace (disk.{0} n) := inferInstanceAs
          (CompactSpace (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
        have : T2Space (disk.{0} n) := inferInstanceAs
          (T2Space (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)))
        obtain ⟨f, hf, hf'⟩ := exists_isSubordinateAt (K := disk.{0} n × X)
          (V := fun i => (fun q => (k q.1, q.2)) ⁻¹' U i) (fun i => (hUo i).preimage (by fun_prop))
          (fun q => hc _) ⟨fun q => 1 - ‖(q.1.down : EuclideanSpace ℝ (Fin n))‖, by fun_prop⟩
          (fun q => sub_nonneg.2 (mem_closedBall_zero_iff.1 q.1.down.2)) l.uncurry fun q hq => by
            let a : diskBoundary.{0} n :=
              ⟨⟨q.1.down.1, mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 hq).symm⟩⟩
            have h1 := (h a).2 q.2
            rwa [show (h a).1.1 = k q.1 from hk a, ← show l q.1 = (h a).1.2 from hl a] at h1
        refine ⟨⟨fun b => ⟨(k b, f.curry b), fun x => hf' (b, x)⟩, by fun_prop⟩, fun a =>
          Subtype.ext (Prod.ext (hk a).symm (ContinuousMap.ext fun x => ?_)), fun b => rfl⟩
        exact (hf (diskBoundaryInclusion n a, x) (sub_eq_zero.2
          (norm_eq_of_mem_sphere a.down).symm)).trans
            (congrArg (fun φ : C(X, C₀(I, ℝ)) => φ x) (hl a))
  have sq : CommSq (Action.homOfIsEmpty (empty G) Z) (emptyHom G E) p (𝟙 E) :=
    ⟨Action.hom_ext_of_isEmpty _ _⟩
  have := HasLiftingProperty.sq_hasLift sq
  let s : C(E.obj.V, SubordinateFamily U) := sq.lift.hom.hom.hom
  have hs (e : E.obj.V) : (s e).1.1 = e :=
    congrArg (fun f : E ⟶ E => f.hom.hom e) sq.fac_right
  refine ⟨⟨fun p => (s p.1).1.2 p.2, (continuous_snd.comp (continuous_subtype_val.comp
    (s.continuous.comp continuous_fst))).eval continuous_snd⟩, fun g p => ?_, fun p => ?_⟩
  · have h : s (g • p.1) = g • s p.1 := Action.hom_apply_smul sq.lift g p.1
    change (s (g • p.1)).1.2 (g • p.2) = (s p.1).1.2 p.2
    rw [h]
    exact congrArg (s p.1).1.2 (inv_smul_smul g p.2)
  · have h := (s p.1).2 p.2
    rwa [hs] at h

variable {A : TopGSpace G} [CompactSpace A.obj.V] [T2Space A.obj.V]

/-- Each open cover of `E ×_G A` has a subordinate family of functions. -/
theorem exists_subordinate_borelConstruction (hE : IsFreeCellComplex G E)
    {U : I → Set ((borelConstruction E).obj A)} (hUo : ∀ i, IsOpen (U i))
    (hc : ∀ y, ∃ i, y ∈ U i) :
    ∃ φ : C((borelConstruction E).obj A, C₀(I, ℝ)), ∀ y, IsSubordinateAt U y (φ y) := by
  obtain ⟨φ, hφ, h⟩ := exists_invariant_subordinate (X := A.obj.V) hE
    (U := fun i => borelBase E A ⁻¹' U i) (fun i => (hUo i).preimage (borelBase E A).continuous)
    (fun p => hc _) fun i g p hp => by
      rwa [mem_preimage, ← (borelBase_eq_iff E A).2 ⟨g, rfl⟩]
  have hq : IsQuotientMap (borelBase E A) := (isOpenQuotientMap_diagonalOrbit E A).isQuotientMap
  have hφ : Function.FactorsThrough φ (borelBase E A) := fun p q hpq => by
    obtain ⟨g, rfl⟩ := (borelBase_eq_iff E A).1 hpq
    exact (hφ g p).symm
  refine ⟨hq.lift φ hφ, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := hq.surjective y
  rw [← ContinuousMap.comp_apply, hq.lift_comp]
  exact h p

end Supplements

namespace TopGSpace.IsFreeCellComplex

open Supplements

attribute [local instance] pointAction continuousSMul_point

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E A : TopGSpace G}
  [CompactSpace A.obj.V] [T2Space A.obj.V]

/-- **The Borel construction** `E ×_G A` of a compact Hausdorff space `A` **is paracompact**. -/
theorem paracompactSpace_borelConstruction (hE : IsFreeCellComplex G E) :
    ParacompactSpace ((borelConstruction E).obj A) := by
  refine ⟨fun α s hs hc => ?_⟩
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  obtain ⟨φ, hφ⟩ := exists_subordinate_borelConstruction hE hs fun y =>
    mem_iUnion.1 (hc.ge (mem_univ y))
  obtain ⟨W, hW, hWc, hWf, hWs⟩ := exists_locallyFinite_of_subordinate φ hφ
  exact ⟨α, W, hW, hWc, hWf, fun i => ⟨i, hWs i⟩⟩

variable [CompactSpace G] [T2Space G]

/-- **Free `G`-cell complexes are Hausdorff**, for a compact Hausdorff group. -/
theorem t2Space (hE : IsFreeCellComplex G E) : T2Space E.obj.V := by
  have := hE.t1Space
  refine t2Space_of_subordinate fun U hU hc => ?_
  obtain ⟨φ, -, h⟩ := exists_invariant_subordinate (X := G) hE
    (U := fun i => (fun p => p.2⁻¹ • p.1) ⁻¹' U i) (fun i => (hU i).preimage (by fun_prop))
    (fun p => hc _) fun i g p hp => by
      rwa [mem_preimage, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_inv_rev, mul_smul,
        inv_smul_smul]
  refine ⟨⟨fun e => φ (e, 1), by fun_prop⟩, fun e => ?_⟩
  have h1 : IsSubordinateAt U ((1 : G)⁻¹ • e) (φ (e, 1)) := h (e, 1)
  rwa [inv_one, one_smul] at h1

/-- **The Borel construction** `E ×_G A` of a compact Hausdorff space `A` **is Hausdorff**, for a
compact Hausdorff group. -/
theorem t2Space_borelConstruction (hE : IsFreeCellComplex G E) :
    T2Space ((borelConstruction E).obj A) := by
  have := hE.t2Space
  have hq : IsQuotientMap (borelBase E A) := (isOpenQuotientMap_diagonalOrbit E A).isQuotientMap
  have : T1Space ((borelConstruction E).obj A) := ⟨fun y => by
    obtain ⟨p, rfl⟩ := hq.surjective y
    have h : borelBase E A ⁻¹' {borelBase E A p} = range fun g : G => g • p :=
      Set.ext fun q => eq_comm.trans (borelBase_eq_iff E A)
    rw [← hq.isClosed_preimage, h]
    exact (isCompact_range (by fun_prop)).isClosed⟩
  exact t2Space_of_subordinate fun U hU hc => exists_subordinate_borelConstruction hE hU hc

end TopGSpace.IsFreeCellComplex
