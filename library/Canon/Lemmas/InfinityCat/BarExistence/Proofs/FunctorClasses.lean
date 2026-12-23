import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConePoint
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.CornersCategory
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.FunctorSpaces
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra

/-!
# Infinity-categories with classes of functors out of them

Infinity-categories `X`, each with a class of functors out of it, form a simplicial category, whose
morphisms are the functors that carry the classes to each other by composition.

## Main definitions

* `InfinityCat.BarExistence.ClassedCat`: infinity-categories with classes of functors.
* `InfinityCat.BarExistence.classCategory`: their simplicial category.

## Main results

* `InfinityCat.BarExistence.isWeakEquivalence_sPrecomp`: composition with a functor is a weak
  equivalence of mapping spaces if it is an equivalence between the classes.
-/

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.BarExistence

/-- An infinity-category with a class of functors out of it. -/
structure ClassedCat : Type (u + 1) where
  /-- The infinity-category. -/
  obj : CatObj.{u}
  /-- The class of functors. -/
  cls : ∀ E : SSet.{u}, (obj.carrier ⟶ E) → Prop

variable (Q : SSet.{u} → Prop)

/-- A functor carries, by composition, the functors in the class of its target with values in the
infinity-categories in `Q` to functors in the class of its source. -/
def CarriesClass {x y : ClassedCat.{u}} (F : x.obj ⟶ y.obj) : Prop :=
  ∀ (E : SSet.{u}) (G : y.obj.carrier ⟶ E), Q E → y.cls E G →
    x.cls E ((F : x.obj.carrier ⟶ y.obj.carrier) ≫ G)

/-- Infinity-categories with classes of functors, and the functors that carry these classes to each
other. -/
def classCategory : SimplicialSubcategory CatObj.{u} ClassedCat.{u} where
  obj := ClassedCat.obj
  hom x y := fullSubcomplex (sHom x.obj y.obj) {v | CarriesClass Q ((homEquiv' x.obj y.obj).symm v)}
  id_mem x v := by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, CategoryTheory.Functor.map_id, id_apply, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply]
    exact fun E G _ hG => (congrArg (x.cls E) (Category.id_comp G)).mpr hG
  comp_mem {x y z d a b} ha hb v := by
    change CarriesClass Q ((homEquiv' x.obj z.obj).symm _)
    rw [CoherentNerve.map_sHomComp]
    have h : CarriesClass Q (x := x) (y := z) ((homEquiv' x.obj y.obj).symm _ ≫
        (homEquiv' y.obj z.obj).symm _) := fun E G hE hG =>
      (congrArg (x.cls E) (Category.assoc _ _ _)).mpr (ha v E _ hE (hb v E G hE hG))
    rwa [← (homEquiv' x.obj z.obj).symm_apply_apply
      ((homEquiv' _ _).symm _ ≫ (homEquiv' _ _).symm _), CoherentNerve.homEquiv'_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

instance (x y : (classCategory Q).Obj) : KanComplex (sHom x y) := by
  have := CatObj.kanComplex_sHom ((classCategory Q).obj x) ((classCategory Q).obj y)
  exact kanComplex_fullSubcomplex _

/-- The functor of a vertex of a mapping space. -/
theorem homEquiv'_symm_catObj {X Y : CatObj.{u}} (v : (sHom X Y) _⦋0⦌) :
    (homEquiv' X Y).symm v = SSet.homOfVertex v.1 :=
  (homEquiv' X Y).symm_apply_eq.2 (Eq.trans (Subtype.ext
    (SSet.diagramVertex_homOfVertex_eq v.1).symm) ((SSet.unitHomEquiv
      (CatObj.mappingSpace X Y : SSet.{u})).apply_symm_apply _).symm)

/-- The functors between two infinity-categories that carry their classes to each other. -/
def carryingFunctors (x y : ClassedCat.{u}) : Set (((ihom x.obj.carrier).obj y.obj.carrier) _⦋0⦌) :=
  {v | CarriesClass Q (x := x) (y := y) (SSet.homOfVertex v)}

/-- The simplices of functors that carry the classes to each other. -/
theorem mem_hom_iff (x y : ClassedCat.{u}) {d : SimplexCategoryᵒᵖ} (s : (sHom x.obj y.obj).obj d) :
    s ∈ ((classCategory Q).hom x y).obj d ↔
      s.1 ∈ (fullSubcomplex _ (carryingFunctors Q x y)).obj d :=
  forall_congr' fun v => iff_of_eq (congrArg (CarriesClass Q (x := x) (y := y))
    (homEquiv'_symm_catObj ((sHom x.obj y.obj).map v.op s)))

/-- The mapping spaces as spaces of functors. -/
def spaceIso (x y : ClassedCat.{u}) : ((classCategory Q).hom x y : SSet.{u}) ≅
    (functorSpace (carryingFunctors Q x y) : SSet.{u}) where
  hom :=
    { app := fun _ => ↾fun s => ⟨s.1.1, s.1.2, (mem_hom_iff Q x y s.1).1 s.2⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun s => ⟨⟨s.1, s.2.1⟩, (mem_hom_iff Q x y ⟨s.1, s.2.1⟩).2 s.2.2⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Composition with a functor is a weak equivalence of mapping spaces if it is an equivalence
between the classes of functors. -/
theorem isWeakEquivalence_sPrecomp {x y z : (classCategory Q).Obj} (ξ : x ⟶ y)
    (h : IsEquivalenceBetween ((MonoidalClosed.pre (C := SSet.{u})
      (ξ.1 : ((classCategory Q).obj x).carrier ⟶ ((classCategory Q).obj y).carrier)).app
        ((classCategory Q).obj z).carrier) (carryingFunctors Q y z) (carryingFunctors Q x z)) :
    HigherCat.IsWeakEquivalence (CoherentNerve.sPrecomp ξ z) := by
  obtain ⟨R, hR, hRw⟩ := exists_functorSpace_isWeakEquivalence h
  let i := spaceIso Q y z
  let j := spaceIso Q x z
  have e : CoherentNerve.sPrecomp ξ z ≫ j.hom = i.hom ≫ R := by
    refine (cancel_mono (Subcomplex.ι _)).1 ?_
    refine Eq.trans ?_ (congrArg (i.hom ≫ ·) hR).symm
    ext d s
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (FoundationalLemmas.SigmaInfinity.sPrecomp_eq_pre _ _) d) s.1.1)
  have := i.isIso_hom
  have := j.isIso_inv
  rw [(Iso.eq_comp_inv j).2 e]
  exact ((HigherCat.isWeakEquivalence_of_isIso i.hom).comp hRw).comp
    (HigherCat.isWeakEquivalence_of_isIso j.inv)

end InfinityCat.BarExistence
