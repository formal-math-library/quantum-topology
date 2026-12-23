import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.InfinityCat.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularLevel

/-!
# Algebras over the cellular maps into a multi-simplex

The proofs describe an algebra over the cellular maps into a multi-simplex `I` as a section of a
diagram of quasicategories over these maps. Such a section is a map over the base from the nerve of
the official category of cellular objects over `I` to the relative nerve of the diagram, and it is
an algebra in the sense of the proofs exactly when this map is an official algebra.

## Main results

* `Published3.Links.CellularAlgebras.isDeltaAlg_iff_isCellularAlgebra`
* `Published3.Links.CellularAlgebras.exists_cellularAlg_eq`: every official algebra is of this form.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open HigherCat.Bridge (diagramBase overUp overDown)
open Canon (NerveSection MultiSimplex)

namespace Published3.Links.CellularAlgebras

variable {n : ℕ} (I : Fin n → SimplexCategory)

/-- The cellular maps into `I`, without the universe of the objects. -/
def down : DeltaN.CellOver.{u} I ⥤ MultiSimplex.CellularOver (I : MultiSimplex n) :=
  ObjectProperty.lift _ ((DeltaN.cellular.{u} I).ι ⋙ overDown I) fun X => X.property

/-- The cellular maps into `I`, with their objects lifted. -/
def up : MultiSimplex.CellularOver (I : MultiSimplex n) ⥤ DeltaN.CellOver.{u} I :=
  ObjectProperty.lift _ ((MultiSimplex.cellularOver (I : MultiSimplex n)).ι ⋙ overUp I)
    fun X => X.property

/-- The chains of cellular maps into `I` in the two universes. -/
def chainIso : NDelta.cellOver.{u} I ≅
    SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.CellularOver (I : MultiSimplex n))ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ (down I).op⟩
      invFun := fun y => y.down ⋙ (up I).op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The projection of the cellular maps into `I`. -/
abbrev chains : nerve (MultiSimplex.CellularOver (I : MultiSimplex n))ᵒᵖ ⟶
    nerve (MultiSimplex n)ᵒᵖ :=
  nerveMap ((MultiSimplex.cellularOver (I : MultiSimplex n)).ι ⋙ Over.forget _).op

variable {I} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- The map over the base given by a section over the cellular maps into `I`. -/
abbrev cellularAlg (s : NerveSection (chains I) F) :
    NDelta.cellOver.{u} I ⟶ Canon.relativeNerve F :=
  (chainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1

/-- The map of a section lies over the base. -/
theorem cellularAlg_diagramBase (s : NerveSection (chains I) F) :
    cellularAlg s ≫ diagramBase F = NDelta.cellOverProj.{u} I :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A map over the base comes from a section. -/
theorem exists_cellularAlg_eq (A : NDelta.cellOver.{u} I ⟶ Canon.relativeNerve F)
    (hA : A ≫ diagramBase F = NDelta.cellOverProj.{u} I) :
    ∃ s : NerveSection (chains I) F, cellularAlg s = A := by
  refine ⟨Canon.RelativeNerve.sectionEquiv.symm ⟨(chainIso I).inv ≫ A, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
      y ⋙ (HigherCat.Bridge.downFunctor n).op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA m) ((chainIso I).inv.app m x))
  · show (chainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv _).1 = A
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- Every edge of the cellular objects is coCartesian over the base. -/
theorem isCoCartesianEdge_cellOverProj {x y : (DeltaN.CellOver.{u} I)ᵒᵖ} (f : x ⟶ y) :
    IsCoCartesianEdge (NDelta.cellOverProj.{u} I) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff
    ((DeltaN.cellular.{u} I).ι ⋙ Over.forget _).op f).2 ?_
  intro z g w hw
  have hw' : w.unop ≫ f.unop.hom.left = g.unop.hom.left := congrArg Quiver.Hom.unop hw
  have hw'' : w.unop ≫ y.unop.obj.hom = z.unop.obj.hom :=
    (congrArg (w.unop ≫ ·) (Over.w f.unop.hom).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.unop.obj.hom) hw').trans (Over.w g.unop.hom)))
  refine ⟨(ObjectProperty.homMk (Over.homMk w.unop hw'') : z.unop ⟶ y.unop).op, ⟨rfl, ?_⟩, ?_⟩
  · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hw'))
  · rintro h' ⟨hh', -⟩
    exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (congrArg Quiver.Hom.unop hh')))

/-- **Algebras over cellular maps.** For a diagram of quasicategories, the map of a section over the
cellular maps into `I` is an official algebra exactly when the section is an algebra in the sense of
the proofs. -/
theorem isDeltaAlg_iff_isCellularAlgebra [∀ c, Quasicategory (F.obj c)]
    (s : NerveSection (chains I) F) :
    IsDeltaAlg (NDelta.cellOverProj.{u} I) (diagramBase F) (cellularAlg s) ↔
      NerveSection.IsCellularAlgebra (k := (I : MultiSimplex n)) s := by
  refine ⟨fun h e _ he => ?_, fun h => ⟨cellularAlg_diagramBase s, fun e _ he => ?_⟩⟩
  · have hc : IsCoCartesianEdge (NDelta.cellOverProj.{u} I) (e ⋙ (up.{u} I).op) := by
      obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (e ⋙ (up.{u} I).op :
        ComposableArrows (DeltaN.CellOver.{u} I)ᵒᵖ 1)
      rw [hf]
      exact isCoCartesianEdge_cellOverProj f
    refine (isCocartesianEdge_ofSectionApp_iff s e).1
      ((isCoCartesianEdge_diagramBase_iff _).1 (h.2 (e ⋙ (up.{u} I).op) hc ?_))
    exact (DeltaN.isInert_iff_multiSimplex _).2 he
  · refine (isCoCartesianEdge_diagramBase_iff _).2 ((isCocartesianEdge_ofSectionApp_iff s
      (e ⋙ (down I).op : ComposableArrows _ 1)).2 ?_)
    exact h _ (isStronglyCocartesian_ι_forget_op _ _ _) ((DeltaN.isInert_iff_multiSimplex _).1 he)

end Published3.Links.CellularAlgebras
