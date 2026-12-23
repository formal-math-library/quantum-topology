import Canon.HandleCalculus.CompletedTensor

/-!
# Completed tensor product: the right unit on morphisms

In a symmetric monoidal structure by completed tensor products the right unitor turns `f ⊠ 1` into
`f`, so that `x ↦ x ⊠ 1` is fully faithful.
-/

namespace HandleCalculus.CompletedTensor

universe u

open CategoryTheory Bicategory

variable {k : Type u} [Field k]

/-- The functor of an equivalence in `2Vect_k` is faithful. -/
theorem faithful_linFunctor_hom {C D : TwoVect.{u, u, u + 1} k} (e : C ≌ D) :
    (linFunctor e.hom).Faithful := by
  let i : 𝟭 (Ob C) ≅ linFunctor e.hom ⋙ linFunctor e.inv :=
    NatIso.ofComponents (fun x => appIso e.unit x) fun f => e.unit.hom.hom.toNatTrans.naturality f
  have : (𝟭 (Ob C)).Faithful := inferInstance
  exact Functor.Faithful.of_comp_iso i.symm

/-- The unit category is a right unit on morphisms: `r` turns `f ⊠ 1` into `f`, so `x ↦ x ⊠ 1` is
fully faithful. -/
theorem CompletedSymMonBicat.bijective_pureHom_unit (V : CompletedSymMonBicat k)
    {C : TwoVect.{u, u, u + 1} k} (x x' : Ob C) :
    Function.Bijective fun f : x ⟶ x' => V.box.pureHom f (𝟙 V.unitObj) := by
  let F : Ob (V.monoidal.tensorObj C V.monoidal.tensorUnit.unit) ⥤ Ob C :=
    linFunctor (V.monoidal.tensorUnit.rApp C)
  have : F.Faithful :=
    faithful_linFunctor_hom (Equivalence.appEquivalence V.monoidal.tensorUnit.rightUnitor C)
  constructor
  · intro f g h
    have := congrArg (fun m => F.map m ≫ (V.rightPure x').hom) h
    simp only [F, V.rightPure_natural] at this
    exact (cancel_epi _).1 this
  · intro m
    refine ⟨(V.rightPure x).inv ≫ F.map m ≫ (V.rightPure x').hom,
      F.map_injective ((cancel_mono (V.rightPure x').hom).1 ?_)⟩
    exact (V.rightPure_natural _).trans (by simp)

end HandleCalculus.CompletedTensor
