import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiskOpens
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Restrict
import Canon.Published2.OpenDisks
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The disk algebra of the representations of a group functor

A group functor `G` is a commutative algebra in the opposite of the category of group functors, in
which the product of groups is the tensor product.  So it is an algebra over the open disks in a
space.  The official functor of this algebra sends a disjoint union of disks to the power of `G`
with one factor for each disk.  The diagram of the proofs consists of the representations of these
powers, by the equivalences `Published2.Links.GroupFunctor.toRep`.  So does the pseudofunctor of the
proofs with the same values as presentable linear categories, when these are regarded as categories.

## Main definitions and results

* `Published2.Links.GroupFunctor.constAlgebra`: the group functor as an algebra over the disks.
* `Published2.Links.GroupFunctor.diskDiagram`: the representations of the values of its official
  functor on the disjoint unions of disks.
* `Published2.Links.GroupFunctor.toDiskDiagram`: the natural transformation from the diagram of the
  proofs.
* `Published2.Links.GroupFunctor.isEquivalence_toDiskDiagram_app`: it consists of equivalences.
* `Published2.Links.GroupFunctor.exists_strongTrans_diskDiagram`: the pseudofunctors agree.
-/

universe u

open CategoryTheory AlgebraicGeometry Bicategory Limits MonoidalCategory Opposite

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor FactorizationHomology.Bridge

variable {k : Type u} [CommRing k]

/-- Morphisms of representations on the same modules with the same linear map agree if the actions
do. -/
theorem heq_of_toLinearMap_eq {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V W : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {ρ ρ' : AffineGroupScheme.Representation G V}
    {σ σ' : AffineGroupScheme.Representation G W} (hρ : ρ = ρ') (hσ : σ = σ')
    {f : Rep.mk V ρ ⟶ Rep.mk W σ} {f' : Rep.mk V ρ' ⟶ Rep.mk W σ'}
    (h : Rep.Hom.toLinearMap f = Rep.Hom.toLinearMap f') : f ≍ f' := by
  subst hρ hσ
  exact heq_of_eq (GroupFunctor.Rep.hom_ext h)

/-- The equivalences `toRep` commute with restriction along a morphism of group functors. -/
theorem restrict_comp_toRep {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G) :
    Canon.AlgebraicRep.restrict α ⋙ toRep H = toRep G ⋙ Rep.restrict α :=
  have h (V : Canon.AlgebraicRep G) :
      ((toRep H).obj ((Canon.AlgebraicRep.restrict α).obj V)).ρ = α ≫ ((toRep G).obj V).ρ :=
    NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl))
  CategoryTheory.Functor.hext (fun V => congrArg (Rep.mk V.module) (h V)) fun V W _ =>
    heq_of_toLinearMap_eq (h V) (h W) rfl

/-- The representations of a group functor, as a contravariant functor of the group functor. -/
def repCat (k : Type u) [CommRing k] : (CommAlgCat.{u} k ⥤ GrpCat.{u})ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj G := .of (Rep G.unop)
  map α := (Rep.restrict α.unop).toCatHom

variable (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (n : ℕ) (M : Type u) [TopologicalSpace M]

/-- The product of groups as a tensor product is symmetric. -/
local instance : SymmetricCategory (CommAlgCat.{u} k ⥤ GrpCat.{u})ᵒᵖ where
  symmetry _ _ := Quiver.Hom.unop_inj (by simp)

/-- A power of a group functor with the factors of two index sets is a product. -/
def piSumIso (ι κ : Type u) :
    Canon.groupFunctorPi k G (ι ⊕ κ) ≅ Canon.groupFunctorPi k G ι ⊗ Canon.groupFunctorPi k G κ :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { Equiv.sumArrowEquivProdArrow ι κ (G.obj R) with map_mul' _ _ := rfl }) fun _ => rfl

/-- A power without factors is trivial. -/
def piEmptyIso : Canon.groupFunctorPi k G PEmpty ≅ 𝟙_ (CommAlgCat.{u} k ⥤ GrpCat.{u}) :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { Equiv.ofUnique (PEmpty → G.obj R) PUnit with map_mul' _ _ := rfl }) fun _ => rfl

/-- The group functor `G` as an algebra over the disks in `M`: a family of disks goes to the power
of `G` with one factor for each disk. -/
def constAlgebra : OpenDisks n M ⥤ (CommAlgCat.{u} k ⥤ GrpCat.{u})ᵒᵖ where
  obj X := op (Canon.groupFunctorPi k G X.index)
  map f := (Canon.groupFunctorPiMap G f.1).op

/-- The group functor as an algebra is a symmetric monoidal functor. -/
instance : (constAlgebra G n M).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := (piEmptyIso G).op
      μIso X Y := (piSumIso G X.index Y.index).op
      μIso_hom_natural_left _ _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ => rfl))
      μIso_hom_natural_right _ _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ => rfl))
      associativity _ _ _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ => rfl))
      left_unitality _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ => rfl))
      right_unitality _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ => rfl)) }
  braided _ _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ => rfl))

/-- The representations of the values of the official functor of the algebra `G`. -/
def diskDiagram : DiskOpens.diskUnions n M ⥤ Cat.{u, u + 1} :=
  OpenDisks.diagram (constAlgebra G n M) ⋙ repCat k

/-- The equivalences `toRep` as a natural transformation from the diagram `Canon.repDiscDiagram` of
the proofs to the representations of the values of the official functor. -/
def toDiskDiagram : Canon.repDiscDiagram G n M ⟶
    (DiskOpens.discOpensEquiv n M).monotone.functor ⋙ diskDiagram G n M where
  app U := (toRep (Canon.groupFunctorPi k G U.components)).toCatHom
  naturality _ _ _ := Cat.ext (restrict_comp_toRep _)

/-- **Disk algebras agree.**  For every group functor over a commutative ring and every space the
diagram `Canon.repDiscDiagram` consists of the representations of the values of the official functor
of the algebra `G`, naturally in the union of disks. -/
theorem isEquivalence_toDiskDiagram_app (U : Canon.DiscOpens n M) :
    ((toDiskDiagram G n M).app U).toFunctor.IsEquivalence :=
  isEquivalence_toRep _

/-- The forgetful pseudofunctor to categories preserves isomorphisms that come from equalities of
functors. -/
theorem underlyingCat_map₂_eqToIso {C D : Canon.PresentableLinearCategory.{u, u, u + 1} k}
    {F F' : C ⟶ D} (h : F.functor = F'.functor) :
    (underlyingCat k).map₂ (Canon.PresentableLinearCategory.isoMk (eqToIso h)).hom =
      eqToHom (congrArg Functor.toCatHom h) := by
  obtain ⟨F⟩ := F
  obtain ⟨F'⟩ := F'
  obtain rfl : F = F' := h
  rfl

attribute [local simp]
  Strict.leftUnitor_eqToIso Strict.rightUnitor_eqToIso Strict.associator_eqToIso in
/-- Morphisms that commute with two strict pseudofunctors from a locally discrete bicategory to a
strict one form a strong transformation. -/
def strongTransOfEq {I B : Type*} [Bicategory I] [IsLocallyDiscrete I] [Bicategory B] [Strict B]
    (P P' : StrictPseudofunctor I B) (app : ∀ a, P.obj a ⟶ P'.obj a)
    (happ : ∀ {a b} (f : a ⟶ b), P.map f ≫ app b = app a ≫ P'.map f) :
    Pseudofunctor.StrongTrans P.toPseudofunctor P'.toPseudofunctor where
  app := app
  naturality f := eqToIso (happ f)
  naturality_naturality {a b f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    simp
  naturality_id a := by simp [P.mapId_eq_eqToIso, P'.mapId_eq_eqToIso]
  naturality_comp f g := by simp [P.mapComp_eq_eqToIso, P'.mapComp_eq_eqToIso]

/-- **Pseudofunctors agree.**  Suppose that the categories of representations of the powers of the
group functor are locally presentable and that the restrictions preserve colimits, so that the
pseudofunctor `Canon.repDiscPseudofunctor` with values in presentable linear categories is defined.
Regarded as a pseudofunctor with values in categories it is equivalent to that of the
representations of the values of the official functor. -/
theorem exists_strongTrans_diskDiagram
    (hobj : ∀ U : Canon.DiscOpens n M,
      IsLocallyPresentable.{u} (Canon.AlgebraicRep (Canon.groupFunctorPi k G U.components)))
    (hmap : ∀ ⦃U V : Canon.DiscOpens n M⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{u, u} (Canon.discRestrict G n M h)) :
    ∃ σ : Pseudofunctor.StrongTrans
        ((Canon.repDiscPseudofunctor G n M hobj hmap).comp (underlyingCat k))
        ((DiskOpens.discOpensEquiv n M).monotone.functor ⋙ diskDiagram G n M).toPseudofunctor',
      ∀ U, (σ.app U).toFunctor.IsEquivalence :=
  let D := (DiskOpens.discOpensEquiv n M).monotone.functor ⋙ diskDiagram G n M
  ⟨strongTransOfEq
      { toPseudofunctor := (Canon.repDiscPseudofunctor G n M hobj hmap).comp (underlyingCat k)
        map_id U := (Canon.repDiscDiagram G n M).map_id U.as
        mapId_eq_eqToIso _ := Iso.ext ((Category.comp_id _).trans (underlyingCat_map₂_eqToIso _))
        map_comp f g := (Canon.repDiscDiagram G n M).map_comp f.as g.as
        mapComp_eq_eqToIso _ _ :=
          Iso.ext ((Category.comp_id _).trans (underlyingCat_map₂_eqToIso _)) }
      { toPseudofunctor := D.toPseudofunctor'
        map_id U := D.map_id U.as
        mapId_eq_eqToIso _ := rfl
        map_comp f g := D.map_comp f.as g.as
        mapComp_eq_eqToIso _ _ := rfl }
      (fun U => (toDiskDiagram G n M).app U.as) fun f => (toDiskDiagram G n M).naturality f.as,
    fun _ => isEquivalence_toRep _⟩

end Published2.Links.GroupFunctor
