import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.EquivariantReplacement
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cylinder

/-!
# Probing a space of equivariant maps

A presheaf `Φ` on the presheaves on the simplicial operators with simplices of `Bℤ/2`, which need
not be representable, has a best representable approximation: the superspace whose simplices are the
elements of `Φ` at the standard simplices. An element of `Φ` at a Kan complex `W` that gives a weak
equivalence from `W` to this superspace detects weak equivalences to spaces of equivariant maps
to `W`.

## Main definitions

* `cylinderMap`, `ofCylinder`: simplices of a space of equivariant maps as maps from cylinders.
* `pullElement Φ t`: equivariant maps pull back the element `t`.
* `probeMap Φ t`: the map from `W` to the approximation of `Φ`.

## Main results

* `isWeakEquivalence_of_pullElement`: maps to a space of equivariant maps are weak equivalences if
  they are so after pulling back an element.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Z W : Superspace.{u}}

/-- A simplex of the space of equivariant maps is a map from a cylinder. -/
def cylinderMap {n : SimplexCategoryᵒᵖ} (a : (equivariantHom BZTwo.X Z.X W.X).toSSet.obj n) :
    (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z)).obj n.unop ⟶
      (ActionSimplex.toPresheaf BZTwo.X).obj W where
  app m := ↾fun x => a.1.app (op m.unop.of) x.2.op x.1
  naturality m m' f := by
    ext x
    refine (a.2 _ _ _ _).trans (congrArg (smulApp _ W.X f.unop.1) ?_)
    exact congrArg (fun h => h x.1) (a.1.naturality f.unop.2.op x.2.op)

/-- Maps from cylinders to a presheaf are simplices of the space of equivariant maps. -/
def ofCylinder {P : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u} {n : SimplexCategoryᵒᵖ}
    (f : (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z)).obj n.unop ⟶ P) :
    (equivariantHom BZTwo.X Z.X ((ActionSimplex.toMod _).obj P).X).toSSet.obj n :=
  ⟨{ app := fun c b => ↾fun p => f.app (op ⟨c.unop⟩) (p, b.unop)
     naturality := fun {c d} φ b => by
      ext p
      refine Eq.trans ?_ (congrArg (fun h => h (p, b.unop))
        (f.naturality ((ActionSimplex.inclusion BZTwo.X).map φ.unop).op))
      exact congrArg (fun q => f.app (op ⟨d.unop⟩) (q, φ.unop ≫ b.unop))
        (oneApp_smulApp BZTwo.X Z.X (Z.X.map φ p)).symm },
    fun c b g p => by
      refine Eq.trans ?_ (congrArg (fun h => h (p, b.unop))
        (f.naturality (ActionSimplex.ofSimplex g).op))
      exact congrArg₂ (fun q b => f.app (op ⟨c.unop⟩) (smulApp BZTwo.X Z.X g q, b))
        (Z.X.map_id_apply c p).symm (Category.id_comp b.unop).symm⟩

variable (Φ : ((ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ Type u)

/-- An element of a presheaf on presheaves is probed by the simplices. -/
def probe {X : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u} (t : Φ.obj (op X)) :
    X ⟶ yoneda.op ⋙ Φ where
  app m := ↾fun x => Φ.map (yonedaEquiv.symm x).op t
  naturality m m' f := by
    ext x
    exact (congrArg (fun g => Φ.map (Quiver.Hom.op g) t)
      (yonedaEquiv_symm_naturality_left f.unop X x).symm).trans (Φ.map_comp_apply _ _ t)

theorem comp_probe {X Y : (ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (t : Φ.obj (op Y)) :
    f ≫ probe Φ t = probe Φ (Φ.map f.op t) := by
  ext m x
  exact (congrArg (fun g => Φ.map (Quiver.Hom.op g) t)
    (yonedaEquiv_symm_naturality_right _ f x).symm).trans (Φ.map_comp_apply _ _ t)

variable (Z) in
/-- Equivariant maps pull back elements of a presheaf on presheaves. -/
def pullElement (t : Φ.obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj W))) :
    (equivariantHom BZTwo.X Z.X W.X).toSSet ⟶
      (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z)).op ⋙ Φ where
  app n := ↾fun a => Φ.map (cylinderMap a).op t
  naturality m n f := by
    ext a
    exact Φ.map_comp_apply (cylinderMap a).op
      ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z)).map f.unop).op t

/-- Elements of a presheaf on presheaves are probed by the simplices of cylinders. -/
def probeCylinder (Z : Superspace.{u}) :
    (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z)).op ⋙ Φ ⟶
      (equivariantHom BZTwo.X Z.X ((ActionSimplex.toMod _).obj (yoneda.op ⋙ Φ)).X).toSSet where
  app n := ↾fun t => ofCylinder (probe Φ t)
  naturality m n f := by
    ext t
    exact congrArg ofCylinder (comp_probe Φ
      ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z)).map f.unop) t).symm

/-- The probing of the simplices of a superspace, as a map of superspaces. -/
noncomputable def probeMap (t : Φ.obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj W))) :
    W ⟶ (ActionSimplex.toMod _).obj (yoneda.op ⋙ Φ) :=
  (ActionSimplex.toPresheafToModIso _).inv.app W ≫ (ActionSimplex.toMod _).map (probe Φ t)

/-- Weak equivalences have the two-of-six property. -/
theorem isWeakEquivalence_of_comp_comp {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D}
    (hfg : IsWeakEquivalence (f ≫ g)) (hgh : IsWeakEquivalence (g ≫ h)) : IsWeakEquivalence f := by
  intro X _
  have e {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : HomotopyClass C X) :
      HomotopyClass.precomp (f ≫ g) X x =
        HomotopyClass.precomp f X (HomotopyClass.precomp g X x) := by
    induction x using Quot.ind with
    | _ x => exact congrArg HomotopyClass.mk (Category.assoc f g x)
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := (hgh X).surjective x
    obtain ⟨y, rfl⟩ := (hgh X).surjective y
    rw [e g h, e g h] at hxy ⊢
    rw [← e f g, ← e f g] at hxy
    exact congrArg _ ((hfg X).injective hxy)
  · obtain ⟨y, hy⟩ := (hfg X).surjective x
    exact ⟨_, (e f g y).symm.trans hy⟩

/-- A map to a space of equivariant maps to a Kan complex `W` is a weak equivalence if this can be
seen after pulling back an element of a presheaf whose probing of `W` is a weak equivalence. -/
theorem isWeakEquivalence_of_pullElement [SSet.KanComplex W.X]
    (hZ : CobordismLurie.IsLevelwiseFree BZTwo.{u}.X Z.X)
    (t : Φ.obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj W)))
    (ht : IsEquivariantWeakEquivalence (probeMap Φ t)) {A : SSet.{u}}
    (a : A ⟶ (equivariantHom BZTwo.X Z.X W.X).toSSet)
    (ha : IsWeakEquivalence (a ≫ pullElement Z Φ t)) : IsWeakEquivalence a := by
  obtain ⟨R, η, hR, hη⟩ := ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{u}.X
  let P := (ActionSimplex.toMod BZTwo.{u}.X).obj (yoneda.op ⋙ Φ)
  have := hR P
  refine isWeakEquivalence_of_comp_comp ha (h := probeCylinder Φ Z ≫
    CobordismLow.equivariantPostcomp Z.X (η.app P).hom) ?_
  have e : pullElement Z Φ t ≫ probeCylinder Φ Z ≫
      CobordismLow.equivariantPostcomp Z.X (η.app P).hom =
        CobordismLow.equivariantPostcomp Z.X (probeMap Φ t ≫ η.app P).hom := by
    ext n a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg ((η.app P).hom.app c) (congrArg (fun h => h.app (op ⟨c.unop⟩) (p, b.unop))
      (comp_probe Φ (cylinderMap a) t)).symm
  rw [e]
  exact CobordismLow.isWeakEquivalence_equivariantPostcomp hZ _
    (ht.comp (.of_anodyneExtensions (hη P)))

end FurtherProofs.MultifusionClassification
