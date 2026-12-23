import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.InfinityCat.FunctorModule.FullSubmodule
import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Presentable
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.Submodule
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable

/-!
# Half-twisted crystals form a presentable module over complexes

Half-twisted crystals are closed under tensoring with pullbacks of complexes and under small
colimits, and they form a presentable infinity-category.  So, if all crystals on the gerbe of square
roots form a presentably symmetric monoidal infinity-category, the half-twisted module is a
presentable module over complexes.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `LanglandsStatement.halfTwistedModule.isPresentableCommutativeModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry FurtherNotions

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  [Quasicategory (DGAlgebra k)]
  (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
    (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})

include hC in
/-- Crystals on the gerbe form a presentable module over complexes. -/
theorem isPresentableCommutativeModule_sheafModule :
    IsPresentableCommutativeModule.{u} (Prestack.qcohProj (Prestack.point k))
      (functorModule.toBase (Prestack.qcohProj (squareRootGerbe L).deRham)
        (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham)))
      (functorModule.toAlgebra (Prestack.qcohProj (squareRootGerbe L).deRham)
        (Prestack.pullback (Prestack.toPoint (squareRootGerbe L).deRham))) :=
  functorModule.isPresentableCommutativeModule
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
    (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) _) hC
    (Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) _)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)

include hC in
/-- **The half-twisted module is a presentable module over complexes** when crystals on the gerbe
are presentably symmetric monoidal. -/
theorem halfTwistedModule.isPresentableCommutativeModule :
    IsPresentableCommutativeModule.{u} (Prestack.qcohProj (Prestack.point k))
      (halfTwistedModule.toBase L) (halfTwistedModule.toAlgebra L) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let Z := (squareRootGerbe L).deRham
  let f := Prestack.pullback (Prestack.toPoint Z)
  let M : SSet.{u + 1} := functorModule (Prestack.qcohProj Z) f
  let s : M ⟶ NMarked.{u + 1} Unit := functorModule.toBase (Prestack.qcohProj Z) f
  have hbase := isPresentableCommutativeModule_sheafModule hC
  let S := functorModuleFamily (Prestack.qcohProj Z) f 0
  have hS : IsEquivalence S := isEquivalence_functorModuleFamily_zero
    (Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k))
    (Prestack.isSymmetricMonoidal_qcohProj hq Z)
    (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint Z))
  refine hbase.fullSubmodule (Q := halfTwistedEntries L)
    mem_halfTwistedEntries_of_invertibleEdge (fun e e' => mem_halfTwistedEntries_act)
    (fun K hK c x hc hk => ?_) fun hq₂ => ?_
  · have := hS.1
    have := hS.2.1
    refine (mem_halfTwistedEntries_iff x).2 (mem_halfTwisted_of_isColimitCocone L
      ((hS.isColimitCocone_comp_iff hc.1).2 hc) fun j => ?_)
    rw [← Category.assoc, NatTrans.comp_app_apply]
    exact (mem_halfTwistedEntries_iff _).1 (hk j)
  · obtain ⟨S', -, hS'⟩ := hS.exists_restrict_preimage
      (Q := {G | ∀ e ∈ negLoops L, Prestack.IsNegatedBy Z G e}) fun g hg ha =>
        (vertex_mem_fullSubcomplex_iff _).1
          (mem_halfTwisted_of_invertibleEdge g hg ((vertex_mem_fullSubcomplex_iff _).2 ha))
    have hset : {x : (fibre s (NMarked.pt 0) : SSet.{u + 1}) _⦋0⦌ | x.1 ∈ halfTwistedEntries L} =
        {x | ∀ e ∈ negLoops L, Prestack.IsNegatedBy Z (S.app _ x) e} :=
      Set.ext fun x => (mem_halfTwistedEntries_iff x).trans (vertex_mem_fullSubcomplex_iff _)
    obtain ⟨U, hU⟩ : ∃ U : (InfinityCat.fullSubcomplex (fibre s (NMarked.pt 0) : SSet.{u + 1})
        {x | x.1 ∈ halfTwistedEntries L} : SSet.{u + 1}) ⟶ halfTwisted L, IsEquivalence U :=
      hset.symm ▸ ⟨S', hS'⟩
    obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L hC.1
    exact hU.isPresentable_iff.2 hp

end LanglandsStatement

end
