import Canon.Export.Higher.RelativeNerve
import Canon.Lemmas.InfinityCat.GammaDiagonal

/-!
# The mapping simplex and the relative nerve

The covariant mapping simplex of a diagram has as simplices the chains with a simplex at their first
object.  Pushed forward along the chain such a simplex gives one of the relative nerve.  The map is
bijective over each object (Lurie, *Higher topos theory*, Remark 3.2.5.3).

## Main definitions

* `InfinityCat.firstVertexSimplex.toRelativeNerve`: the map.
-/

universe u

open CategoryTheory Simplicial Opposite
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace InfinityCat

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})

variable {F} in
/-- A simplex at the first object of a chain, pushed forward along the chain. -/
def FirstVertexCell.pushForward {n : SimplexCategory} (x : FirstVertexCell F (op n)) :
    RelativeNerveSimplex F n where
  chain := x.1
  family k θ := (F.map (x.1.map (homOfLE (Fin.zero_le _)))).app (op k)
    ((F.obj (x.1.obj 0)).map θ.op x.2)
  compat k l ψ θ := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) ψ.op _)
    refine Eq.trans ?_ (congrArg ((F.map _).app _)
      (ConcreteCategory.congr_hom ((F.obj (x.1.obj 0)).map_comp θ.op ψ.op) x.2))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) (op l)) _).symm.trans ?_
    refine congrArg (fun f => (F.map f).app (op l) ((F.obj (x.1.obj 0)).map (ψ ≫ θ).op x.2)) ?_
    exact (x.1.map_comp _ _).symm.trans (congrArg x.1.map (Subsingleton.elim _ _))

/-- The map from the mapping simplex to the relative nerve. -/
def firstVertexSimplex.toRelativeNerve : firstVertexSimplex F ⟶ relativeNerve F where
  app _ := ↾fun x => FirstVertexCell.pushForward x
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k => funext fun α => ?_)
      refine (push_map_push F _ _ (x.1.map (homOfLE (Fin.zero_le _)))
        ((x.1.map_comp _ _).symm.trans (congrArg x.1.map (Subsingleton.elim _ _))) α.op
          ((F.obj (x.1.obj 0)).map θ x.2)).trans ?_
      exact congrArg ((F.map _).app _)
        (ConcreteCategory.congr_hom ((F.obj (x.1.obj 0)).map_comp θ α.op) x.2).symm

/-- Over each object it is bijective. -/
theorem firstVertexSimplex.bijOn_toRelativeNerve (i : I) (n : SimplexCategoryᵒᵖ) :
    Set.BijOn ((toRelativeNerve F).app n)
      {x | (firstVertexSimplex.base F).app n x = (Functor.const _).obj i}
      {s | (relativeNerve.proj F).app n s = (Functor.const _).obj i} := by
  have hid {m : SimplexCategoryᵒᵖ} (x : (F.obj i).obj m) : (F.map (𝟙 i)).app m x = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id i) _) x
  refine ⟨fun _ h => h, ?_, ?_⟩
  · rintro ⟨_, σ⟩ (rfl : _ = (Functor.const _).obj i) ⟨_, τ⟩ (rfl : _ = (Functor.const _).obj i) h
    have h₁ := congrFun (congrFun (eq_of_heq (RelativeNerveSimplex.ext_iff.1 h).2) n.unop) (𝟙 _)
    have e (x : (F.obj i).obj n) : (F.map (𝟙 i)).app n ((F.obj i).map (𝟙 n) x) = x :=
      (hid _).trans ((F.obj i).map_id_apply _ _)
    exact congrArg (Sigma.mk _) ((e σ).symm.trans (h₁.trans (e τ)))
  · rintro ⟨_, g, hg⟩ (rfl : _ = (Functor.const _).obj i)
    refine ⟨⟨(Functor.const _).obj i, g n.unop (𝟙 _)⟩, rfl, ?_⟩
    refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
    refine (hid _).trans ((hg n.unop k θ (𝟙 _)).symm.trans ((hid _).trans ?_))
    exact eq_of_heq (congr_arg_heq (g k) (Category.comp_id θ))

end InfinityCat

end
