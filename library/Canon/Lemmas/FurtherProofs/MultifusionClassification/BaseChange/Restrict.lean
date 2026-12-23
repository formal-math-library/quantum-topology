/-
Linear Gray categories over a braided category, seen as ones over another by restriction.
-/
import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.HigherFusion.FusionTwo.Classification.Spec

/-!
# Restriction of central functors

A braided linear functor `t : E ⥤ E'` makes a linear Gray category over `E'` one over `E`, and
monoidal isomorphisms of such functors give isomorphisms of the restrictions.

## Main definitions

* `FurtherProofs.MultifusionClassification.restrictOver`: the restriction along `t`, a functor.
* `FurtherProofs.MultifusionClassification.restrictOverMap`: the isomorphism of two restrictions.
* `FurtherProofs.MultifusionClassification.restrictAlong`: the restrictions along the super fibre
  functors.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] {E' : Type u₂}
  [Category.{v₂} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E']

/-! ### The isomorphisms -/

/-- The isomorphisms of the restriction of a morphism. -/
def restrictIso (t : E ⥤ E') {X Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ Y) (i : ι) :
    (t ⋙ X.central.fn i) ⋙ Φ.functor.endMap i ≅ t ⋙ Y.central.fn i :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft t (Φ.compat.iso i)

theorem restrictIso_app (t : E ⥤ E') {X Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ Y) (i : ι) (e : E) :
    (restrictIso t Φ i).hom.app e = (Φ.compat.iso i).hom.app (t.obj e) :=
  Category.id_comp _

/-- The isomorphisms of a change of functors. -/
def changeIso {t t' : E ⥤ E'} (u : t ≅ t') (X : CentralCat.{w, u} k ι E') (i : ι) :
    (t ⋙ X.central.fn i) ⋙ LinearGrayCat.Functor.endMap (𝟙 X.toGrayCat) i ≅
      t' ⋙ X.central.fn i :=
  restrictIso t (𝟙 X) i ≪≫ Functor.isoWhiskerRight u (X.central.fn i)

theorem changeIso_app {t t' : E ⥤ E'} (u : t ≅ t') (X : CentralCat.{w, u} k ι E') (i : ι) (e : E) :
    (changeIso u X i).hom.app e = (X.central.fn i).map (u.hom.app e) :=
  (congrArg (· ≫ _) (restrictIso_app t (𝟙 X) i e)).trans (Category.id_comp _)

/-- The isomorphisms of a change of functors carry half-braidings to half-braidings. -/
theorem changeIso_halfBraiding {t t' : E ⥤ E'} (u : t ≅ t') (X : CentralCat.{w, u} k ι E') (e : E)
    {i j : ι} (x : X.toGrayCat.hom i j) :
    ((LinearGrayCat.Functor.fn (𝟙 X.toGrayCat) i j).map x x).map
          (X.central.halfBraiding (t.obj e) x).hom ≫
        eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actLeft_comp_fn (𝟙 X.toGrayCat) x) _) ≫
        (X.toGrayCat.actLeft x).map ((changeIso u X j).hom.app e) =
      eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn (𝟙 X.toGrayCat) x) _) ≫
        (X.toGrayCat.actRight x).map ((changeIso u X i).hom.app e) ≫
        (X.central.halfBraiding (t'.obj e) x).hom := by
  rw [changeIso_app, changeIso_app]
  exact ((congrArg ((X.central.halfBraiding (t.obj e) x).hom ≫ ·) (Category.id_comp _)).trans
    (X.central.natural_hom (u.hom.app e) x).symm).trans (Category.id_comp _).symm

section

variable [MonoidalCategory E] [BraidedCategory E]

theorem isMonoidal_restrictIso (t : E ⥤ E') [t.Braided] {X Y : CentralCat.{w, u} k ι E'}
    (Φ : X ⟶ Y) (i : ι) : NatTrans.IsMonoidal (restrictIso t Φ i).hom := by
  have := Φ.compat.isMonoidal i
  dsimp only [restrictIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

theorem isMonoidal_changeIso {t t' : E ⥤ E'} [t.Braided] [t'.Braided] (u : t ≅ t')
    [NatTrans.IsMonoidal u.hom] (X : CentralCat.{w, u} k ι E') (i : ι) :
    NatTrans.IsMonoidal (changeIso u X i).hom := by
  have := isMonoidal_restrictIso t (𝟙 X) i
  have h : NatTrans.IsMonoidal (Functor.whiskerRight u.hom (X.central.fn i)) := inferInstance
  exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ this h

end

/-! ### The restriction -/

section

variable [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] (t : E ⥤ E')
  [t.Braided] [t.Additive] [t.Linear k]

/-- A central functor after a braided linear functor. -/
def restrictCentral {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E') :
    D.CentralFunctor E where
  fn i := t ⋙ J.fn i
  linear i := by
    have := (J.linear i).1
    have := (J.linear i).2
    exact ⟨inferInstance, inferInstance⟩
  halfBraiding e _ _ x := J.halfBraiding (t.obj e) x
  natural e _ _ _ _ f := J.natural (t.obj e) f
  tensor e _ _ _ x y := J.tensor (t.obj e) x y
  natural_hom a _ _ x := J.natural_hom (t.map a) x
  monoidal e e' i j x := by
    have h := J.natural_hom (Functor.LaxMonoidal.μ t e e') x
    have h' := J.monoidal (t.obj e) (t.obj e') x
    simp only [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Category.assoc]
    erw [h, reassoc_of% h']
    rfl

/-- A linear Gray category over `E'` as one over `E`. -/
abbrev restricted (X : CentralCat.{w, u} k ι E') : CentralCat.{w, u} k ι E :=
  ⟨X.toGrayCat, restrictCentral t X.central⟩

/-- The restriction of a morphism. -/
def restrictHom {X Y : CentralCat.{w, u} k ι E'} (Φ : X ⟶ Y) : restricted t X ⟶ restricted t Y where
  functor := Φ.functor
  compat :=
    { iso := restrictIso t Φ
      isMonoidal := isMonoidal_restrictIso t Φ
      halfBraiding := fun e i j x => by
        rw [restrictIso_app, restrictIso_app]
        exact Φ.compat.halfBraiding (t.obj e) x }

/-- Linear Gray categories over `E'` as linear Gray categories over `E`. -/
def restrictOver : CentralCat.{w, u} k ι E' ⥤ CentralCat.{w, u} k ι E where
  obj := restricted t
  map Φ := restrictHom t Φ
  map_id X := CentralCat.Hom.ext' rfl fun i e => heq_of_eq (restrictIso_app t (𝟙 X) i e)
  map_comp {X Y Z} Φ Ψ := CentralCat.Hom.ext' rfl fun i e => heq_of_eq (by
    refine (restrictIso_app t (Φ ≫ Ψ) i e).trans ((CentralCat.comp_app Φ Ψ i (t.obj e)).trans ?_)
    refine Eq.trans ?_ (CentralCat.comp_app (restrictHom t Φ) (restrictHom t Ψ) i e).symm
    exact congrArg (eqToHom _ ≫ ·) (congrArg₂ (fun a b => (Ψ.functor.endMap i).map a ≫ b)
      (restrictIso_app t Φ i e).symm (restrictIso_app t Ψ i e).symm))

variable {t} {t' : E ⥤ E'} [t'.Braided] [t'.Additive] [t'.Linear k]

/-- A monoidal isomorphism of braided functors gives an isomorphism of the restrictions: the
identity functors with the isomorphism as compatibility. -/
def restrictOverMap (u : t ≅ t') [NatTrans.IsMonoidal u.hom] :
    (restrictOver t : CentralCat.{w, u} k ι E' ⥤ CentralCat.{w, u} k ι E) ⟶ restrictOver t' where
  app X :=
    { functor := 𝟙 X.toGrayCat
      compat :=
        { iso := changeIso u X
          isMonoidal := isMonoidal_changeIso u X
          halfBraiding := fun e {_ _} x => changeIso_halfBraiding u X e x } }
  naturality X Y Φ := CentralCat.Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm)
    fun i e => by
      refine heq_of_heq_of_eq ?_ rfl
      rw [CentralCat.comp_app, CentralCat.comp_app]
      refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)
      refine heq_of_eq ?_
      refine (congrArg₂ (· ≫ ·) (restrictIso_app t Φ i e) (changeIso_app u Y i e)).trans ?_
      refine ((Φ.compat.iso i).hom.naturality (u.hom.app e)).symm.trans ?_
      exact (congrArg₂ (fun a b => (Φ.functor.endMap i).map a ≫ b) (changeIso_app u X i e)
        (restrictIso_app t' Φ i e)).symm

end

/-! ### Restriction along the fibre functors -/

section

variable [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]

instance (t : SuperFiberFunctor k E) : t.functor.Additive := t.linear.1

instance (t : SuperFiberFunctor k E) : t.functor.Linear k := t.linear.2

instance {t t' : SuperFiberFunctor k E} (f : t ⟶ t') : NatTrans.IsMonoidal f.iso.hom :=
  f.isMonoidal

/-- The restriction of linear Gray categories over `sVect` along the super fibre functors. -/
def restrictAlong : SuperFiberFunctor k E ⥤
    CentralCat.{w, u} k ι (SuperVec k).1 ⥤ CentralCat.{w, u} k ι E where
  obj t := restrictOver t.functor
  map f := restrictOverMap f.iso
  map_id t := NatTrans.ext (funext fun X => CentralCat.Hom.ext' rfl fun i e =>
    heq_of_eq ((changeIso_app _ X i e).trans ((X.central.fn i).map_id _)))
  map_comp f g := NatTrans.ext (funext fun X =>
    CentralCat.Hom.ext' (Category.comp_id (𝟙 X.toGrayCat)).symm fun i e => by
      refine HEq.trans (heq_of_eq ?_) (heq_of_eq (CentralCat.comp_app
        ((restrictOverMap f.iso).app X) ((restrictOverMap g.iso).app X) i e).symm)
      refine (changeIso_app _ X i e).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (changeIso_app f.iso X i e)
        (changeIso_app g.iso X i e)).symm
      exact (X.central.fn i).map_comp _ _)

end

end FurtherProofs.MultifusionClassification
