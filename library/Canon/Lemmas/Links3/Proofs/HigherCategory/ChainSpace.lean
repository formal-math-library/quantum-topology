import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainSpace

/-!
# Spaces of chains through given objects

Let `X` be an (n+1)-uple simplicial space. The space of chains
`Canon.MultiSimplicialSpace.chainSpace x` through objects `x 0, …, x a` is isomorphic to the
official one, `Published3.SegalSpace.chainSpace X x`. Both are strict fibres of the level `a` over
the degenerate images of the objects; the two ways of splitting off the first index of `X` are
identified by `HigherCat.sliceIso`.

## Main results

* `Published3.Links.ChainSpace.chainSpaceIso`: the isomorphism.
* `Published3.Links.ChainSpace.chainSpaceIso_hom_ι`: it respects the inclusions.
* `Published3.Links.ChainSpace.chainRestrict_agreement`: it respects the restrictions.
* `Published3.Links.ChainSpace.chainArrow_agreement`: it respects the edges of chains.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (objectSimplex chainSubcomplex chainι chainRestrict chainArrow)

namespace Published3.Links.ChainSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- A simplex is a chain through the objects `x` exactly if its official counterpart is one. -/
theorem mem_chainSubcomplex_iff_mem_level {a : ℕ} (x : Fin (a + 1) → X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) {m : SimplexCategoryᵒᵖ}
    (s : (((Canon.MultiSimplicialSpace.slice X).obj (op ⦋a⦌)).obj k).obj m) :
    s ∈ (chainSubcomplex (a := ⦋a⦌) x k.unop).obj m ↔
      (((sliceIso X).hom.app (op ⦋a⦌)).app k).app m s ∈
        (SegalSpace.chainSpace.level X x k).obj m := by
  rw [SegalSpace.mem_level_iff]
  refine (Canon.MultiSimplicialSpace.mem_chainSubcomplex_iff (a := ⦋a⦌) x k.unop s).trans
    (forall_congr' fun i => ?_)
  have hinj : Function.Injective ((((sliceIso X).hom.app (op ⦋0⦌)).app k).app m) :=
    ((((sliceIso X).app (op ⦋0⦌)).app k).app m).toEquiv.injective
  have h1 : (((sliceIso X).hom.app (op ⦋0⦌)).app k).app m
      ((((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).app k).app m s) =
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).app k).app m
        ((((sliceIso X).hom.app (op ⦋a⦌)).app k).app m s) :=
    congrArg (fun t => (t.app k).app m s)
      ((sliceIso X).hom.naturality (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op)
  have h2 : (((sliceIso X).hom.app (op ⦋0⦌)).app k).app m
      ((((Canon.MultiSimplicialSpace.slice X).obj (op ⦋0⦌)).obj k).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op (objectSimplex (x i) k.unop)) =
      ((X.curry _⦋0⦌).obj k).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (SegalSpace.objectImage X (x i) k) :=
    (NatTrans.naturality_apply (((sliceIso X).hom.app (op ⦋0⦌)).app k) _ _).trans
      (congrArg _ (MappingSpace.sliceIso_objectSimplex (x i) k))
  rw [← h1, ← h2]
  exact hinj.eq_iff.symm

/-- **The spaces of chains through given objects are isomorphic.** -/
def chainSpaceIso {a : ℕ} (x : Fin (a + 1) → X.Obj) :
    Canon.MultiSimplicialSpace.chainSpace (a := ⦋a⦌) x ≅ SegalSpace.chainSpace X x :=
  NatIso.ofComponents (fun k =>
    { hom := SSet.Subcomplex.lift ((chainSubcomplex (a := ⦋a⦌) x k.unop).ι ≫
        ((sliceIso X).hom.app (op ⦋a⦌)).app k) (by
          rintro m _ ⟨s, rfl⟩
          exact (mem_chainSubcomplex_iff_mem_level x k s.1).1 s.2)
      inv := SSet.Subcomplex.lift ((SegalSpace.chainSpace.level X x k).ι ≫
        ((sliceIso X).inv.app (op ⦋a⦌)).app k) (by
          rintro m _ ⟨s, rfl⟩
          refine (mem_chainSubcomplex_iff_mem_level x k _).2 ?_
          exact (congrArg (fun t => (t.app k).app m s.1 ∈ _)
            ((sliceIso X).inv_hom_id_app (op ⦋a⦌))).mpr s.2)
      hom_inv_id := by
        ext m s
        exact Subtype.ext (congrArg (fun t => (t.app k).app m s.1)
          ((sliceIso X).hom_inv_id_app (op ⦋a⦌)))
      inv_hom_id := by
        ext m s
        exact Subtype.ext (congrArg (fun t => (t.app k).app m s.1)
          ((sliceIso X).inv_hom_id_app (op ⦋a⦌))) })
    fun f => by
      ext m s
      exact Subtype.ext (congrArg (fun t => t.app m s.1)
        (((sliceIso X).hom.app (op ⦋a⦌)).naturality f))

/-- The isomorphism respects the inclusions of the chains into all simplices of the first
direction. -/
theorem chainSpaceIso_hom_ι {a : ℕ} (x : Fin (a + 1) → X.Obj) :
    (chainSpaceIso x).hom ≫ SegalSpace.chainSpace.ι x =
      chainι (a := ⦋a⦌) x ≫ (sliceIso X).hom.app (op ⦋a⦌) :=
  rfl

/-- The isomorphism respects the restrictions of chains along a map of ordinals. -/
theorem chainRestrict_agreement {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌) (x : Fin (a + 1) → X.Obj) :
    chainRestrict θ x ≫ (chainSpaceIso (x ∘ θ.toOrderHom)).hom =
      (chainSpaceIso x).hom ≫ SegalSpace.chainSpace.restrict θ fun _ => rfl := by
  ext k m s
  exact Subtype.ext (congrArg (fun t => (t.app k).app m s.1) ((sliceIso X).hom.naturality θ.op))

/-- The edge of a chain along a map `e` from `⦋1⦌` is the restriction of the chain along `e`, as an
arrow between the two objects. -/
theorem chainArrow_agreement {a : ℕ} (e : ⦋1⦌ ⟶ ⦋a⦌) (x : Fin (a + 1) → X.Obj) :
    chainArrow e x ≫ (MappingSpace.homIso (x (e.toOrderHom 0)) (x (e.toOrderHom 1))).hom =
      (chainSpaceIso x).hom ≫ SegalSpace.chainSpace.restrict e
        (y := ![x (e.toOrderHom 0), x (e.toOrderHom 1)])
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) := by
  ext k m s
  exact Subtype.ext (congrArg (fun t => (t.app k).app m s.1) ((sliceIso X).hom.naturality e.op))

end Published3.Links.ChainSpace
