import Canon.Lemmas.InfinityTwo.Bifibrant

/-!
# Values at the simplices and at all simplicial sets

A contravariant functor `D` on simplicial sets has values at the simplices. When the value of `D` at
each simplicial set `K` consists of the maps from `K` to these values, restriction of maps is the
action of `D`.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.toShapeSpace`
* `AdditionalLemmas.InfinityTwo.isReedyFibrant_of_isIsofibration`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherFusion FoundationalLemmas.Joyal

namespace AdditionalLemmas.InfinityTwo

variable {D : SSet.{u}ᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}}

variable (D K) in
/-- The value at `K` of a functor on simplicial sets maps to the maps from `K` to its values at the
simplices. -/
def toShapeSpace : D.obj (op K) ⟶ shapeSpace K (stdSimplex.op ⋙ D) where
  app q := ↾fun s =>
    { app := fun _ => ↾fun x => (D.map (SSet.yonedaEquiv.symm x).op).app q s
      naturality := fun a b θ => by
        ext x
        have h : D.map (SSet.yonedaEquiv.symm (K.map θ x)).op =
            D.map (SSet.yonedaEquiv.symm x).op ≫ (stdSimplex.op ⋙ D).map θ :=
          (congrArg (fun g => D.map (Quiver.Hom.op g))
            (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm).trans (D.map_comp _ _)
        exact congrArg (fun g => g.app q s) h }
  naturality q r θ := ConcreteCategory.hom_ext _ _ fun s => shapeSpace.hom_ext fun a x =>
    NatTrans.naturality_apply (D.map (SSet.yonedaEquiv.symm x).op) θ s

/-- Restriction of the maps belongs to the action of the functor. -/
theorem toShapeSpace_res (g : K ⟶ L) :
    toShapeSpace D L ≫ shapeSpace.res g (stdSimplex.op ⋙ D) = D.map g.op ≫ toShapeSpace D K := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun s =>
    shapeSpace.hom_ext fun a x => ?_
  have h : D.map (SSet.yonedaEquiv.symm (g.app a x)).op =
      D.map g.op ≫ D.map (SSet.yonedaEquiv.symm x).op :=
    (congrArg (fun g => D.map (Quiver.Hom.op g)) (SSet.yonedaEquiv_symm_comp x g).symm).trans
      (D.map_comp _ _)
  exact congrArg (fun g => g.app q s) h

variable [∀ K, IsIso (toShapeSpace D K)]

variable (D) in
/-- Restriction of the maps is the action of the functor. -/
noncomputable def resValueIso (g : K ⟶ L) :
    Arrow.mk (D.map g.op) ≅ Arrow.mk (shapeSpace.res g (stdSimplex.op ⋙ D)) :=
  Arrow.isoMk (asIso (toShapeSpace D L)) (asIso (toShapeSpace D K)) (toShapeSpace_res g)

/-- The values at the simplices are Reedy fibrant when the functor sends monomorphisms to
isofibrations. -/
theorem isReedyFibrant_of_isIsofibration (h : ∀ {K L : SSet.{u}} (g : K ⟶ L) [Mono g],
    InfinityCat.IsIsofibration (D.map g.op)) : IsReedyFibrant (stdSimplex.op ⋙ D) where
  isIsofibration {K L} g _ := by
    have h := h g
    have := h.1
    have := h.2.1
    have e : shapeSpace.res g (stdSimplex.op ⋙ D) =
        inv (toShapeSpace D L) ≫ D.map g.op ≫ toShapeSpace D K := by
      rw [← toShapeSpace_res, IsIso.inv_hom_id_assoc]
    have hL : Quasicategory (shapeSpace L (stdSimplex.op ⋙ D)) :=
      InfinityCat.quasicategory_of_iso (asIso (toShapeSpace D L))
    exact e ▸ (InfinityCat.isIsofibration_isoMap _).trans
      (h.trans (InfinityCat.isIsofibration_isoMap _))

end AdditionalLemmas.InfinityTwo
