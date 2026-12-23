import Canon.DerivedGeometry.DModuleTuples

/-!
# Tuples of one complex under forgetting the action

Forgetting the action of a tuple of one complex of D-modules gives the tuple of its underlying
complex.  The two functors agree by definition, for any family of functors on K-flat complexes in
the place of forgetting the action; proving it for such a family keeps the check from unfolding the
underlying complexes.

## Main results

* `LanglandsSpectral.RankOne.single_comp_forget_tuple`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open AlgebraicGeometry.Scheme (KFlatTuple isKFlatQuasicoherent)

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (X : P.FullSubcategory)

section

variable (U : ∀ Z : Over (Spec (CommRingCat.of k)),
  (isKFlatDModuleComplex Z).FullSubcategory ⥤ (isKFlatQuasicoherent Z.left).FullSubcategory)

/-- The tuple of the values of `U` at a tuple of complexes of D-modules. -/
private abbrev valueTuple (A : DModuleTuple P) : KFlatTuple P :=
  ⟨A.base, A.arity, fun i => (U A.base.obj).obj (A.complex i)⟩

/-- At the tuple of one complex it is the tuple of its value. -/
private theorem valueTuple_single (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    valueTuple U ((DModuleTuple.single X).obj K) = ⟨X, 1, fun _ => (U X.obj).obj K⟩ :=
  rfl

/-- On the map of tuples of one complex, read between either tuples, it is that map. -/
private theorem valueTuple_single_map {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ L) :
    @HEq (valueTuple U ((DModuleTuple.single X).obj K) ⟶
        valueTuple U ((DModuleTuple.single X).obj L))
      (KFlatTuple.ofHoms (P := P) (X := (DModuleTuple.singleObj X K).base)
        (n := (DModuleTuple.singleObj X K).arity)
        (K := fun i => (U (DModuleTuple.singleObj X K).base.obj).obj
          ((DModuleTuple.singleObj X K).complex i))
        (L := fun i => (U (DModuleTuple.singleObj X L).base.obj).obj
          ((DModuleTuple.singleObj X L).complex i))
        fun _ => (U X.obj).map φ)
      ((KFlatTuple.single X).obj ((U X.obj).obj K) ⟶ (KFlatTuple.single X).obj ((U X.obj).obj L))
      (KFlatTuple.ofHoms (P := P) fun _ : Fin 1 => (U X.obj).map φ) :=
  HEq.rfl

end

/-- Forgetting the action of a tuple of one complex gives the tuple of its underlying complex. -/
theorem single_comp_forget_tuple :
    DModuleTuple.single X ⋙ DModuleTuple.forget =
      underlyingKFlat X.obj ⋙ KFlatTuple.single X :=
  CategoryTheory.Functor.hext (fun K => valueTuple_single X underlyingKFlat K)
    fun _ _ φ => valueTuple_single_map X underlyingKFlat φ

end LanglandsSpectral.RankOne

end
