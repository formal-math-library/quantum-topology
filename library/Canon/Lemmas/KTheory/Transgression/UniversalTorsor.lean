/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.EquivariantCohomology.Transgression
import Canon.Lemmas.KTheory.Transgression.Torsor
import Canon.Lemmas.MilnorJoin.HigherHomotopy

/-!
# Simplices lift to universal free spaces

A universal free space of a topological group has an equivariant map to Milnor's join, whose
projection is a principal bundle.  So simplices of its orbit space lift to it, and simplices of an
associated space `EG ×_G X` lift to the product `EG × X`.

## Main definitions

* `Supplements.pointAction`: the action on the points of an object of `TopGSpace G`.
* `Supplements.borelBase`: the projection of `EG × X` to `EG ×_G X`.

## Main results

* `Supplements.isSimplexTorsor_orbitProjection`: lifts to `EG`.
* `Supplements.isSimplexTorsor_borelBase`: lifts to `EG × X`.
-/

open CategoryTheory MonoidalCategory Topology TopGSpace

noncomputable section

namespace Supplements

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action of a group on the points of a space with an action. -/
@[reducible]
def pointAction (A : TopGSpace G) : MulAction G A.obj.V where
  smul g x := (A.obj.ρ g).hom x
  one_smul x := by
    change (A.obj.ρ 1).hom x = x
    simp
  mul_smul g h x := (smul_smul_apply A g h x).symm

attribute [local instance] pointAction

/-- The action is continuous. -/
theorem continuousSMul_point (A : TopGSpace G) : ContinuousSMul G A.obj.V :=
  ⟨A.property⟩

attribute [local instance] continuousSMul_point

/-- The projection of `E × X` to the orbits of the diagonal action. -/
def borelBase (E A : TopGSpace G) :
    C(E.obj.V × A.obj.V, (borelConstruction E).obj A) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- The projection to the space of orbits. -/
def orbitProj (E : TopGSpace G) : C(E.obj.V, Action.orbitSpace.obj E.obj) :=
  (Action.orbitProjection E.obj).hom

/-- Two points have one image in the space of orbits when they lie in one orbit. -/
theorem orbitProj_eq_iff (E : TopGSpace G) {x y : E.obj.V} :
    orbitProj E x = orbitProj E y ↔ ∃ g : G, g • x = y := by
  have hr : Equivalence fun x y : E.obj.V => ∃ g : G, (E.obj.ρ g).hom x = y :=
    ⟨fun x => ⟨1, one_smul G x⟩, fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [← hg]
        exact inv_smul_smul g x⟩,
      fun {x y z} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by
        rw [← hh, ← hg]
        exact mul_smul h g x⟩⟩
  exact (Quot.eq.trans hr.eqvGen_iff)

/-- The projection to the space of orbits is open. -/
theorem isOpenQuotientMap_orbitProj (E : TopGSpace G) : IsOpenQuotientMap (orbitProj E) := by
  refine ⟨Quot.exists_rep, (orbitProj E).continuous, fun U hU => ?_⟩
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  have e : orbitProj E ⁻¹' (orbitProj E '' U) = ⋃ g : G, (fun x : E.obj.V => g • x) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    exact ⟨fun ⟨y, hy, h⟩ => by
        obtain ⟨g, rfl⟩ := (orbitProj_eq_iff E).1 h.symm
        exact ⟨g, hy⟩,
      fun ⟨g, hg⟩ => ⟨_, hg, ((orbitProj_eq_iff E).2 ⟨g, rfl⟩).symm⟩⟩
  change IsOpen (orbitProj E ⁻¹' (orbitProj E '' U))
  rw [e]
  exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul g)

variable [IsTopologicalGroup G]

/-- The projection of Milnor's join has local sections. -/
theorem exists_localSection_milnorJoin (b : MilnorJoin.Base G) : ∃ U : Set (MilnorJoin.Base G),
    IsOpen U ∧ b ∈ U ∧ ∃ s : MilnorJoin.Base G → MilnorJoin.Point G, ContinuousOn s U ∧
      ∀ b' ∈ U, MilnorJoin.proj G (s b') = b' := by
  obtain ⟨e, he⟩ := MilnorJoin.exists_trivialization b
  exact ⟨e.baseSet, e.open_baseSet, he, fun b' => e.toOpenPartialHomeomorph.symm (b', 1),
    e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun b' hb' => e.mem_target.2 hb',
    fun b' hb' => e.proj_symm_apply' hb'⟩

/-- Simplices lift to Milnor's join. -/
theorem isSimplexTorsor_milnorJoin : IsSimplexTorsor G
    (⟨MilnorJoin.proj G, continuous_quotient_mk'⟩ : C(MilnorJoin.Point G, MilnorJoin.Base G)) := by
  refine isSimplexTorsor_of_localSections (fun g e => MilnorJoin.proj_eq_proj_iff.2 ⟨g, rfl⟩)
    (fun g e h => MilnorJoin.eq_one_of_smul_eq h) ?_ exists_localSection_milnorJoin
  obtain ⟨d, hd⟩ := MilnorJoin.exists_smul_eq (G := G)
    (Z := {q : MilnorJoin.Point G × MilnorJoin.Point G //
      MilnorJoin.proj G q.1 = MilnorJoin.proj G q.2}) ⟨fun q => q.1.2, by fun_prop⟩
    ⟨fun q => q.1.1, by fun_prop⟩ fun q => q.2.symm
  exact ⟨d, hd⟩

/-- A universal free space has an **equivariant map to Milnor's join**. -/
theorem exists_equivariantMap_milnorJoin {EG : TopGSpace G} (hEG : IsUniversalFree G EG) :
    ∃ f : C(EG.obj.V, MilnorJoin.Point G), ∀ (g : G) e, f (g • e) = g • f e := by
  let J : TopGSpace G :=
    ⟨{  V := TopCat.of (MilnorJoin.Point G)
        ρ :=
          { toFun g := TopCat.ofHom ⟨fun x => g • x, continuous_const_smul g⟩
            map_one' := TopCat.ext fun x : MilnorJoin.Point G => one_smul G x
            map_mul' g h := TopCat.ext fun x : MilnorJoin.Point G => mul_smul g h x } },
      show Continuous fun p : G × MilnorJoin.Point G => p.1 • p.2 from continuous_smul⟩
  have : ContractibleSpace J.obj.V := inferInstanceAs (ContractibleSpace (MilnorJoin.Point G))
  obtain ⟨f⟩ := hEG.1.nonempty_hom J
  exact ⟨f.hom.hom.hom, fun g e => ConcreteCategory.congr_hom (f.hom.comm g) e⟩

/-- **Simplices lift to a universal free space.** -/
theorem isSimplexTorsor_orbitProjection {EG : TopGSpace G} (hEG : IsUniversalFree G EG) :
    IsSimplexTorsor G (orbitProj EG) := by
  obtain ⟨f, hf⟩ := exists_equivariantMap_milnorJoin hEG
  exact IsSimplexTorsor.of_equivariantMap (isOpenQuotientMap_orbitProj EG)
    (fun e e' => orbitProj_eq_iff EG) isSimplexTorsor_milnorJoin f hf

omit [IsTopologicalGroup G] in
/-- Two points of `E × X` have one image in `E ×_G X` when they lie in one orbit. -/
theorem borelBase_eq_iff (E A : TopGSpace G) {p q : E.obj.V × A.obj.V} :
    borelBase E A p = borelBase E A q ↔ ∃ g : G, g • p = q := by
  have hr : Equivalence fun p q : E.obj.V × A.obj.V =>
      ∃ g : G, ((E.obj.ρ g).hom p.1, (A.obj.ρ g).hom p.2) = q :=
    ⟨fun p => ⟨1, one_smul G p⟩, fun {p q} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [← hg]
        exact inv_smul_smul g p⟩,
      fun {p q s} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by
        rw [← hh, ← hg]
        exact mul_smul h g p⟩⟩
  exact (Quot.eq.trans hr.eqvGen_iff)

/-- **Simplices of `EG ×_G X` lift** to the product. -/
theorem isSimplexTorsor_borelBase {EG : TopGSpace G} (hEG : IsUniversalFree G EG)
    (A : TopGSpace G) : IsSimplexTorsor G (borelBase EG A) :=
  IsSimplexTorsor.of_equivariantMap (isOpenQuotientMap_diagonalOrbit EG A)
    (fun _ _ => borelBase_eq_iff EG A) (isSimplexTorsor_orbitProjection hEG)
    ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl

end Supplements
