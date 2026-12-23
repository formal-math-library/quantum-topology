import Canon.Lemmas.InfinityCat.Limits.LimitInterchange
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Cocones of a category as cones of its opposite

A map on the nerve of `Jᵒᵖ` turns a cocone of `J` into a cone.  Its value on the cocone, read in the
opposite, is a colimit cocone exactly when this cone is a limit.

## Main results

* `InfinityCat.nerveHomotopy_comp_nerveReverse`: natural transformations read in the opposite.
* `InfinityCat.isColimitCocone_nerveCocone_iff_isFinalCone`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

section

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {F F' : J ⥤ D} (α : F ⟶ F')

private theorem transformationFunctor_op_obj (a : Fin 2) (j : J) :
    (transformationFunctor (NatTrans.op α)).obj (a.rev, op j) =
      op ((transformationFunctor α).obj (a, j)) := by
  fin_cases a <;> rfl

private theorem transformationFunctor_op_map {a b a' b' : Fin 2} {i j : J} (ha : a' = a.rev)
    (hb : b' = b.rev) (f : a ⟶ b) (f' : b' ⟶ a') (g : i ⟶ j) :
    HEq ((transformationFunctor (NatTrans.op α)).map ((f', g.op) : (b', op j) ⟶ (a', op i)))
      ((transformationFunctor α).map ((f, g) : (a, i) ⟶ (b, j))).op := by
  subst ha hb
  fin_cases a <;> fin_cases b
  · exact heq_of_eq ((Category.id_comp (F.map g).op).trans
      (congrArg Quiver.Hom.op (Category.id_comp (F.map g)).symm))
  · exact heq_of_eq (congrArg Quiver.Hom.op (α.naturality g))
  · exact absurd (leOfHom f) (by decide)
  · exact heq_of_eq ((Category.id_comp (F'.map g).op).trans
      (congrArg Quiver.Hom.op (Category.id_comp (F'.map g)).symm))

/-- **The map of a natural transformation, read in the opposite,** is that of the opposite natural
transformation. -/
theorem nerveHomotopy_comp_nerveReverse :
    nerveHomotopy α ≫ nerveReverse D = nerveReverse J ▷ Δ[1] ≫ opCylinder (nerve Jᵒᵖ) ≫
      opFunctor.map (nerveHomotopy (NatTrans.op α)) := by
  ext n ⟨σ, t⟩
  refine congrArg opObjEquiv.symm (Functor.hext (fun i => ?_) fun i j f => ?_)
  · exact (transformationFunctor_op_obj α _ _).symm
  · exact (transformationFunctor_op_map α rfl rfl _ _ _).symm

end

/-- The nerve is the opposite of the nerve of the opposite category. -/
instance isIso_nerveReverse (C : Type u) [Category.{v} C] : IsIso (nerveReverse C) := by
  have : IsIso (nerveMap (opOp C)) := ⟨nerveMap (unopUnop C), rfl, rfl⟩
  exact inferInstanceAs (IsIso (nerveMap (opOp C) ≫ (nerveOppositeIso Cᵒᵖ).hom))

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {G : I ⥤ J} {B : SSet.{u}}

/-- **A map turns a cocone into a limit cone** exactly when its value on the cocone, read in the
opposite, is a colimit cocone. -/
theorem isColimitCocone_nerveCocone_iff_isFinalCone [Quasicategory B] (c : Cocone G)
    (F : nerve Jᵒᵖ ⟶ B) :
    IsColimitCocone (nerveCocone c ≫ nerveReverse J ≫ opFunctor.map F)
      (opObjEquiv.symm (F.app _ (nerveEquiv.symm (op c.pt)))) ↔
    IsFinalCone (nerveHomotopy (NatTrans.op c.ι) ≫ F) (F.app _ (nerveEquiv.symm (op c.pt))) := by
  have h₀ : ι₀ ≫ nerveHomotopy (NatTrans.op c.ι) ≫ F =
      SSet.const (F.app _ (nerveEquiv.symm (op c.pt))) :=
    (ι₀_nerveHomotopy_assoc _ F).trans ((congrArg (· ≫ F)
      (nerveMap_const (J := Iᵒᵖ) (op c.pt))).trans (SSet.const_comp _ _))
  have h₁ : ι₁ ≫ opCylinder _ ≫ opFunctor.map (nerveHomotopy (NatTrans.op c.ι) ≫ F) =
      SSet.const (opObjEquiv.symm (F.app _ (nerveEquiv.symm (op c.pt)))) := by
    rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, h₀, opFunctor_map_const]
  rw [isFinalCone_iff_opCylinder h₀,
    ← isColimitCocone_whiskerRight_iff (asIso (nerveReverse I)) _ _ h₁]
  have e := congrArg (· ≫ opFunctor.map F) (nerveHomotopy_comp_nerveReverse c.ι)
  simp only [Category.assoc, ← Functor.map_comp] at e
  exact iff_of_eq (congrArg (IsColimitCocone · _) e)

end InfinityCat

end
