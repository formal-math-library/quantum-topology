import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Two contractible points over every simplicial set

The simplicial set with two vertices and one simplex on every sequence of them gives a left
fibration with two sections over every base.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace FurtherTheory.PrestackYoneda

/-- The simplicial set with two vertices and one simplex on every sequence of them. -/
def twoContractible : SSet.{u + 1} where
  obj n := ULift.{u + 1} (Fin (n.unop.len + 1) → Bool)
  map f := ↾fun x => ⟨x.down ∘ f.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection from the two contractible points to the base is a left fibration. -/
theorem leftFibrations_twoContractible_snd (C : SSet.{u + 1}) :
    SSet.leftFibrations (snd twoContractible.{u} C) := by
  intro A B i hi
  have : Mono i := by
    obtain ⟨j, _⟩ := hi
    infer_instance
  have hinj : ∀ n, Function.Injective (i.app n) := fun n =>
    (mono_iff_injective _).1 inferInstance
  constructor
  intro a b sq
  classical
  let g : B _⦋0⦌ → Bool := fun v =>
    if h : ∃ w, i.app _ w = v then ((a ≫ fst _ _).app _ h.choose).down 0 else false
  let J : B ⟶ twoContractible.{u} :=
    { app := fun n => ↾fun x => ⟨fun j => g (B.map ((SimplexCategory.const ⦋0⦌ n.unop j).op) x)⟩
      naturality := fun n m f => by
        ext x
        refine ULift.ext _ _ (funext fun j => ?_)
        refine congrArg g ?_
        exact (Functor.map_comp_apply _ _ _ _).symm.trans rfl }
  refine ⟨⟨⟨lift J b, ?_, lift_snd _ _⟩⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    ext n x
    refine ULift.ext _ _ (funext fun j => ?_)
    change g _ = ((a ≫ fst _ _).app n x).down j
    have h : ∃ w, i.app _ w = B.map (SimplexCategory.const ⦋0⦌ n.unop j).op (i.app n x) :=
      ⟨A.map (SimplexCategory.const ⦋0⦌ n.unop j).op x, NatTrans.naturality_apply i _ x⟩
    refine (dif_pos h).trans ?_
    have hw := hinj _ (h.choose_spec.trans (NatTrans.naturality_apply i _ x).symm)
    refine (congrArg (fun w => ((a ≫ fst _ _).app _ w).down 0) hw).trans ?_
    exact congrArg (fun y : twoContractible.{u}.obj _ => ULift.down y 0) (NatTrans.naturality_apply (a ≫ fst _ _) _ x)
  · rw [Category.assoc, lift_snd]
    exact sq.w.symm

end FurtherTheory.PrestackYoneda
