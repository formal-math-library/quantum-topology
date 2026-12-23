import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointUnionOpens
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.FurtherNotions.GluedExcision.DisjointCover
import Canon.Lemmas.FurtherNotions.GluedExcision.Preimage

/-!
# The preimages of disc-like subsets are symmetric monoidal

The preimage of a disjoint union is the disjoint union of the preimages, so the map that the
preimages of disc-like open subsets form preserves coCartesian edges.

## Main results

* `FurtherNotions.GluedExcision.isSymMonFunctor_preimageMap`
* `FurtherNotions.GluedExcision.isSymMonFunctor_preimageMap_comp`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat
open FactorizationHomology (IntervalOp)
open FurtherTheory.GluedHomology

namespace FurtherNotions.GluedExcision

open FactorizationHomology.IntervalOp (Disc IsDiscLike)

variable {n : ℕ} {P : ManifoldClass.{u} n} {M : Mfld P} {J : Set ℝ} (p : C(M, ℝ))
  (hp : ∀ U, IsDiscLike J U → P.Mem (p ⁻¹' U))

/-- The map of the preimages sends the edge of a morphism of families to that of their
preimages. -/
theorem preimageMap_app_mk₁ {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) :
    (preimageMap p hp).app (op ⦋1⦌) (ComposableArrows.mk₁ f :) =
      OperadicNerve.edge ((onFamilies (keepsDisjoint_preimages p hp)).map f) :=
  congrArg ((CoherentNerve.ofNerve _).app _)
    (CoherentNerve.mk₁_comp f (onFamilies (keepsDisjoint_preimages p hp)))

/-- **The map of the preimages is symmetric monoidal.** -/
theorem isSymMonFunctor_preimageMap :
    IsSymMonFunctor (IntervalOp.{u} J).2 (MfldOp.proj P) (preimageMap p hp) := by
  refine ⟨preimageMap_comp_proj p hp, fun (e : ComposableArrows (IntervalOp.Fam.{u} J) 1) he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge (MfldOp.proj P)) (preimageMap_app_mk₁ p hp f)).mpr ?_
  refine OperadicNerve.isCoCartesianEdge_edge_of_forall_isDisjointUnion _ fun j inc hinc => ?_
  have hinc' := fun i => (onComponent_eq_inr_iff (preimages p hp) f (inc i)).1 (hinc i)
  choose h hh using hinc'
  obtain rfl : inc = fun i => (preimages p hp).map (memberIncl f (h i)) := funext hh
  refine isDisjointUnion_of_cover _ (fun i i' hii' => ?_) (eq_univ_of_forall fun x => ?_)
  · exact (keepsDisjoint_preimages p hp).disjoint (memberIncl f (h i)) (memberIncl f (h i'))
      (f.down.2.1 i.1 i'.1 j (h i) (h i') fun e => hii' (Subtype.ext e))
  · have hx := IntervalOp.Fam.mem_subset_pushMem_of_isCoCartesianEdge f he j x.2
    simp only [IntervalOp.Fam.pushMem, mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact mem_iUnion.2 ⟨⟨i, (congrFun (index_onFamilies _ f) i).trans hi⟩, ⟨x.1, hxi⟩, rfl⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {F : MfldOp P ⟶ V}

/-- A symmetric monoidal functor on the manifolds of a class, evaluated on the preimages of
disc-like open subsets, is symmetric monoidal. -/
theorem isSymMonFunctor_preimageMap_comp (hF : IsSymMonFunctor (MfldOp.proj P) q F) :
    IsSymMonFunctor (IntervalOp.{u} J).2 q (preimageMap p hp ≫ F) :=
  have h := isSymMonFunctor_preimageMap p hp
  ⟨by rw [Category.assoc, hF.1, h.1], fun e he => hF.2 _ (h.2 e he)⟩

end FurtherNotions.GluedExcision
