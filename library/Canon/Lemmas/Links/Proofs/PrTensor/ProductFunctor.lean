import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductFunctor

/-!
# Products of bimodule functors

`PrTensor.BimodCatB.IsProductFunctor` says that a bimodule functor is the Deligne–Kelly product of
two bimodule functors. `Canon.IsProductFunctor` says the same of functors of centered bimodule
categories, over a commutative ring; it asks nothing of the centered structures. Over a field it is
the first notion for the underlying bimodule functors. The two differ in the form of the data: one
functor of pairs or a functor of two variables, and lineators or their inverses.

## Main definitions

* `Published.Links.ProductFunctor.externalProduct`: the product of the underlying bimodule
  categories.

## Main results

* `Published.Links.ProductFunctor.isProductFunctor_iff`: the two notions agree for all functors of
  centered bimodule categories in the sense of `Canon.CenteredBimodule`.
* `Published.Links.ProductFunctor.isProductFunctor_centeredProduct_iff`: they agree for all functors
  of centered bimodule categories in the sense of `PrTensor.CenteredBimod`.
-/

universe u

namespace Published.Links.ProductFunctor

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor Canon.Bridge.PrTensorCells
open BraidedDualizability
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

attribute [local instance] bimoduleCategory

/-- A compatibility with lineators, read through their inverses. -/
theorem comparison_inv_iff {W W' : Type (u + 1)} [Category.{u} W] [Category.{u} W'] {H : W ⥤ W'}
    {s s' : W} {x : s ≅ s'} {t t' t₁ t₂ : W'} {y : t ≅ H.obj s'} {e : H.obj s ≅ t₁}
    {z : t ≅ t'} {l : t₂ ≅ t'} {f : t₂ ≅ t₁} :
    y.hom ≫ H.map x.inv ≫ e.hom = z.hom ≫ l.inv ≫ f.hom ↔
      H.map x.hom ≫ y.inv ≫ z.hom = e.hom ≫ f.inv ≫ l.hom := by
  refine ⟨comparison_inv, fun h => ?_⟩
  have := congrArg (fun q ↦ y.hom ≫ H.map x.inv ≫ q ≫ l.inv ≫ f.hom) h
  simpa using this.symm

/-- A functor of two variables on a pair of morphisms. -/
@[reassoc]
theorem curry_map_app_comp {P Q W : Type (u + 1)} [Category.{u} P] [Category.{u} Q]
    [Category.{u} W] (box : P × Q ⥤ W) {p p' : P} {q q' : Q} (f : p ⟶ p') (g : q ⟶ q') :
    ((Functor.curry.obj box).map f).app q ≫ ((Functor.curry.obj box).obj p').map g =
      box.map (f ×ₘ g) := by
  change box.map (f ×ₘ 𝟙 q) ≫ box.map (𝟙 p' ×ₘ g) = _
  rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]

variable {k : Type u} [Field k]

section Other

variable {A A' B B' PA PB : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {πA : Canon.BraidedTensorCatProduct A A' PA} {πB : Canon.BraidedTensorCatProduct B B' PB}
  {C C₁ : Canon.CentralAlgebra A B} {D D₁ : Canon.CentralAlgebra A' B'}
  {E E₁ : Canon.CentralAlgebra PA PB} {π : Canon.CentralAlgebraProduct πA πB C D E}
  {π₁ : Canon.CentralAlgebraProduct πA πB C₁ D₁ E₁}
  {M M' : Canon.CenteredBimodule C C₁} {N N' : Canon.CenteredBimodule D D₁}
  {Z Z' : Canon.CenteredBimodule E E₁}

/-- The underlying bimodule category of a centered bimodule category. -/
@[reducible]
def bimodule (M : Canon.CenteredBimodule C C₁) :
    BimodCatB (tensBack C.toTensorCat) (tensBack C₁.toTensorCat) :=
  bimodBack M.toTensorCatBimodule

/-- The underlying bimodule functor of a functor of centered bimodule categories. -/
noncomputable abbrev bimoduleHom (F : Canon.CenteredBimodule.Hom M M') : bimodule M ⟶ bimodule M' :=
  bimodHomBack (M := bimodule M) (N := bimodule M') F.functor F.preservesColimits

/-- The product of the tensor categories of two central algebras. -/
@[reducible]
def tensorProduct (π : Canon.CentralAlgebraProduct πA πB C D E) :
    TensCat.Product (tensBack C.toTensorCat) (tensBack D.toTensorCat) (tensBack E.toTensorCat) :=
  tensProductBack (C := tensBack C.toTensorCat) (D := tensBack D.toTensorCat)
    (E := tensBack E.toTensorCat) π.toTensorCatProduct

/-- A product of centered bimodule categories presents the underlying bimodule category as the
product of the underlying bimodule categories. -/
noncomputable def externalProduct (b : Canon.CenteredBimoduleProduct π π₁ M N Z) :
    BimodCatB.ExternalProduct (bimodule M) (bimodule N) (tensorProduct π) (tensorProduct π₁)
      (bimodule Z) :=
  externalProductOfComponentwise (M := bimodule M) (N := bimodule N) (P := bimodule Z)
    b.box (isDeligneKellyProduct_iff.2 b.isDeligneKellyProduct)
    { iso := b.leftIso
      naturality := b.leftIso_naturality
      assoc := b.leftIso_assoc
      unit := b.leftIso_unit }
    { iso := b.rightIso
      naturality := b.rightIso_naturality
      assoc := b.rightIso_assoc
      unit := b.rightIso_unit }
    b.leftIso_rightIso

/-- **The two notions of a product of functors agree.** Over a field, a functor `H` of centered
bimodule categories is a product of `F` and `G` in the sense of `Canon.IsProductFunctor` exactly
when its underlying bimodule functor is a product of those of `F` and `G` in the sense of
`PrTensor.BimodCatB.IsProductFunctor`. -/
theorem isProductFunctor_iff (b : Canon.CenteredBimoduleProduct π π₁ M N Z)
    (b' : Canon.CenteredBimoduleProduct π π₁ M' N' Z') (F : Canon.CenteredBimodule.Hom M M')
    (G : Canon.CenteredBimodule.Hom N N') (H : Canon.CenteredBimodule.Hom Z Z') :
    Canon.IsProductFunctor b b' F G H ↔
      BimodCatB.IsProductFunctor (externalProduct b) (externalProduct b') (bimoduleHom F)
        (bimoduleHom G) (bimoduleHom H) := by
  have left (e : BimodCatB.ProductComparison (externalProduct b) (externalProduct b')
      (bimoduleHom F) (bimoduleHom G) (bimoduleHom H)) (p : C.carrier × D.carrier) (m : M.carrier)
      (n : N.carrier) :=
    comparison_inv_iff (H := H.functor.toFunctor) (x := (b.leftIso p m n).symm)
      (y := Functor.LeftLinear.μₗIso H.functor.toFunctor _ _)
      (z := (MonoidalLeftAction.actionLeft Z'.carrier (π.box.obj p)).mapIso (e m n))
      (e := e _ _) (l := (b'.leftIso p _ _).symm)
      (f := b'.box.mapIso (Iso.prod (Functor.LeftLinear.μₗIso F.functor.toFunctor p.1 m)
        (Functor.LeftLinear.μₗIso G.functor.toFunctor p.2 n)))
  have right (e : BimodCatB.ProductComparison (externalProduct b) (externalProduct b')
      (bimoduleHom F) (bimoduleHom G) (bimoduleHom H)) (m : M.carrier)
      (n : N.carrier) (q : C₁.carrier × D₁.carrier) :=
    comparison_inv_iff (H := H.functor.toFunctor) (x := (b.rightIso m n q).symm)
      (y := Functor.RightLinear.μᵣIso H.functor.toFunctor _ _)
      (z := (MonoidalRightAction.actionRight Z'.carrier (π₁.box.obj q)).mapIso (e m n))
      (e := e _ _) (l := (b'.rightIso _ _ q).symm)
      (f := b'.box.mapIso (Iso.prod (Functor.RightLinear.μᵣIso F.functor.toFunctor m q.1)
        (Functor.RightLinear.μᵣIso G.functor.toFunctor n q.2)))
  constructor
  · rintro ⟨c⟩
    refine ⟨c.iso, fun f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
    · have h := c.naturality f g
      rw [← curry_map_app_comp, ← curry_map_app_comp] at h
      exact h
    · exact ((left c.iso (a₁, a₂) m n).1 (c.leftAction (a₁, a₂) m n)).trans
        (congrArg _ (curry_map_app_comp_assoc ..).symm)
    · exact ((right c.iso m n (b₁, b₂)).1 (c.rightAction m n (b₁, b₂))).trans
        (congrArg _ (curry_map_app_comp_assoc ..).symm)
  · rintro ⟨e, h₁, h₂, h₃⟩
    refine ⟨
      { iso := e
        naturality := fun {_ _} f {_ _} g => ?_
        leftAction := fun p m n => (left e p m n).2 ((h₂ p.1 p.2 m n).trans
          (congrArg _ (curry_map_app_comp_assoc ..)))
        rightAction := fun m n q => (right e m n q).2 ((h₃ m n q.1 q.2).trans
          (congrArg _ (curry_map_app_comp_assoc ..))) }⟩
    have h := h₁ f g
    rw [← curry_map_app_comp, ← curry_map_app_comp]
    exact h

end Other

section Centered

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal
  algLeftMonoidal algRightMonoidal

variable {X X' XX Y Y' YY : BrTensCat k} {C D : CentralAlg X Y}
  {C' D' : CentralAlg X' Y'} {CC DD : CentralAlg XX YY} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {PC : CentralAlg.Product C C' PX PY CC}
  {PD : CentralAlg.Product D D' PX PY DD} {M N : CenteredBimod C D} {M' N' : CenteredBimod C' D'}
  {Q R : CenteredBimod CC DD}

/-- For functors of centered bimodule categories in the sense of `PrTensor.CenteredBimod`, being a
product in the sense of `PrTensor.BimodCatB.IsProductFunctor` is the same as being one in the sense
of `Canon.IsProductFunctor`, after the translation of the products of centered bimodule
categories. -/
theorem isProductFunctor_centeredProduct_iff (E : CenteredBimod.Product M M' PC PD Q)
    (E' : CenteredBimod.Product N N' PC PD R) (F : M ⟶ N) (G : M' ⟶ N') (H : Q ⟶ R) :
    Canon.IsProductFunctor (centeredProduct E) (centeredProduct E') (centeredHom F)
        (centeredHom G) (centeredHom H) ↔
      BimodCatB.IsProductFunctor E.toExternalProduct E'.toExternalProduct F.toHom G.toHom
        H.toHom := by
  have left (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.toHom
      G.toHom H.toHom) (p : C.carrier × C'.carrier) (m : M.carrier) (n : M'.carrier) :=
    comparison_inv_iff (H := H.toHom.toBimoduleFunctor.toFunctor)
      (x := E.toExternalProduct.leftIso p.1 p.2 m n)
      (y := Functor.LeftLinear.μₗIso H.toHom.toBimoduleFunctor.toFunctor _ _)
      (z := (MonoidalLeftAction.actionLeft R.carrier _).mapIso (e m n))
      (e := e _ _) (l := E'.toExternalProduct.leftIso p.1 p.2 _ _)
      (f := (Functor.uncurry.obj E'.toExternalProduct.functor).mapIso
        (Iso.prod (Functor.LeftLinear.μₗIso F.toHom.toBimoduleFunctor.toFunctor p.1 m)
          (Functor.LeftLinear.μₗIso G.toHom.toBimoduleFunctor.toFunctor p.2 n)))
  have right (e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct F.toHom
      G.toHom H.toHom) (m : M.carrier) (n : M'.carrier) (q : D.carrier × D'.carrier) :=
    comparison_inv_iff (H := H.toHom.toBimoduleFunctor.toFunctor)
      (x := E.toExternalProduct.rightIso m n q.1 q.2)
      (y := Functor.RightLinear.μᵣIso H.toHom.toBimoduleFunctor.toFunctor _ _)
      (z := (MonoidalRightAction.actionRight R.carrier _).mapIso (e m n))
      (e := e _ _) (l := E'.toExternalProduct.rightIso _ _ q.1 q.2)
      (f := (Functor.uncurry.obj E'.toExternalProduct.functor).mapIso
        (Iso.prod (Functor.RightLinear.μᵣIso F.toHom.toBimoduleFunctor.toFunctor m q.1)
          (Functor.RightLinear.μᵣIso G.toHom.toBimoduleFunctor.toFunctor n q.2)))
  constructor
  · rintro ⟨c⟩
    exact ⟨c.iso, fun f g => c.naturality f g,
      fun a₁ a₂ m n => ((left c.iso (a₁, a₂) m n).1 (c.leftAction (a₁, a₂) m n)).trans
        (congrArg _ (Category.assoc _ _ _)),
      fun m n b₁ b₂ => ((right c.iso m n (b₁, b₂)).1 (c.rightAction m n (b₁, b₂))).trans
        (congrArg _ (Category.assoc _ _ _))⟩
  · rintro ⟨e, h₁, h₂, h₃⟩
    exact ⟨
      { iso := e
        naturality := fun {_ _} f {_ _} g => h₁ f g
        leftAction := fun p m n => (left e p m n).2 ((h₂ p.1 p.2 m n).trans
          (congrArg _ (Category.assoc _ _ _).symm))
        rightAction := fun m n q => (right e m n q).2 ((h₃ m n q.1 q.2).trans
          (congrArg _ (Category.assoc _ _ _).symm)) }⟩

end Centered

end Published.Links.ProductFunctor
