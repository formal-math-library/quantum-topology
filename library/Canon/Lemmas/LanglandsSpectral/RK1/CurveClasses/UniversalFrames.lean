import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.FrameTorsor

/-!
# Frames on affine prestacks

A prestack of the points of a corepresented functor, as that of an affine scheme, has a universal
point.  A frame at the value of this point extends to natural frames at all values, uniquely, and
a map to a discrete prestack is given by its value at the universal point.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main definitions

* `LanglandsSpectral.FrameTorsor.schemePointsCorepresentable`: the points of a spectrum;
* `universalPoint`, `fromUniversal`, `extendFrame`.

## Main results

* `frameLift_congr`: lifts agree when they agree at the universal point;
* `toFunctor_eq_ofFunctorMap`: maps to discrete prestacks.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsSpectral.FrameTorsor

/-- The points of the spectrum of `R` are the maps out of `R`. -/
def schemePointsCorepresentable {k : CommRingCat.{u}} (R : CommAlgCat.{u} k) :
    ((Scheme.schemePoints k).obj ((algSpec k).obj (op R))).CorepresentableBy R where
  homEquiv := Quiver.Hom.opEquiv.trans (algSpec.fullyFaithful (R := k)).homEquiv
  homEquiv_comp g f := (algSpec k).map_comp g.op f.op

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k}
  (hF : F.CorepresentableBy R)

/-- The universal point. -/
abbrev universalPoint : (ofFunctor F).obj :=
  (F.elementsMk R (hF.homEquiv (𝟙 R)) : F.Elements)

/-- The map from the universal point to a point. -/
def fromUniversal (u : (ofFunctor F).obj) : universalPoint hF ⟶ u :=
  CategoryOfElements.homMk (F.elementsMk R (hF.homEquiv (𝟙 R))) u (hF.homEquiv.symm u.2)
    ((hF.homEquiv_eq _).symm.trans (hF.homEquiv.apply_symm_apply _))

include hF in
/-- Two maps out of the universal point agree. -/
theorem universalPoint_hom_ext {u : (ofFunctor F).obj} (m n : universalPoint hF ⟶ u) : m = n :=
  CategoryOfElements.ext _ _ _ (hF.homEquiv.injective
    ((hF.homEquiv_eq _).trans (m.2.trans (n.2.symm.trans (hF.homEquiv_eq _).symm))))

variable {X : ClassicalPrestack k}
  {G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory}
  (f : (ofFunctor F).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (φ₀ : Frame G X.toFinal (f.obj (universalPoint hF)))

/-- A frame at the universal value, moved to all values. -/
def extendFrame (u : (ofFunctor F).obj) : Frame G X.toFinal (f.obj u) :=
  (frames G X.toFinal).map (f.map (fromUniversal hF u)) φ₀

/-- The moved frames are natural. -/
theorem extendFrame_map {u v : (ofFunctor F).obj} (m : u ⟶ v) :
    (frames G X.toFinal).map (f.map m) (extendFrame hF f φ₀ u) = extendFrame hF f φ₀ v := by
  refine (Functor.map_comp_apply (frames G X.toFinal) _ _ φ₀).symm.trans ?_
  refine congrArg (fun g => (frames G X.toFinal).map g φ₀) ((f.map_comp _ _).symm.trans ?_)
  exact congrArg f.map (universalPoint_hom_ext hF _ _)

/-- The moved frame at the universal point is the frame. -/
theorem extendFrame_universalPoint : extendFrame hF f φ₀ (universalPoint hF) = φ₀ := by
  rw [extendFrame, universalPoint_hom_ext hF (fromUniversal hF _) (𝟙 _), f.map_id]
  exact ConcreteCategory.congr_hom ((frames G X.toFinal).map_id _) φ₀

include hF in
/-- **Lifts to the frames agree when they agree at the universal point.** -/
theorem frameLift_congr {f f' : (ofFunctor F).toBasedCategory ⥤ᵇ X.toBasedCategory} (h : f = f')
    {φ : ∀ u : (ofFunctor F).obj, Frame G X.toFinal (f.obj u)}
    (hφ : ∀ {u v : (ofFunctor F).obj} (m : u ⟶ v), (frames G X.toFinal).map (f.map m) (φ u) = φ v)
    {φ' : ∀ u : (ofFunctor F).obj, Frame G X.toFinal (f'.obj u)}
    (hφ' : ∀ {u v : (ofFunctor F).obj} (m : u ⟶ v),
      (frames G X.toFinal).map (f'.map m) (φ' u) = φ' v)
    (h₀ : HEq (φ (universalPoint hF)) (φ' (universalPoint hF))) :
    frameLift G f φ hφ = frameLift G f' φ' hφ' := by
  subst h
  obtain rfl : φ = φ' := funext fun u => (hφ (fromUniversal hF u)).symm.trans
    ((congrArg (fun t => (frames G X.toFinal).map (f.map (fromUniversal hF u)) t)
      (eq_of_heq h₀)).trans (hφ' (fromUniversal hF u)))
  rfl

include hF in
/-- **A map to a discrete prestack is that of the natural transformation with its universal
value.** -/
theorem toFunctor_eq_ofFunctorMap {A : CommAlgCat.{u} k ⥤ Type u}
    (Φ : (ofFunctor F).toBasedCategory ⥤ᵇ (ofFunctor A).toBasedCategory) (α : F ⟶ A)
    (h₀ : A.map (eqToHom (Φ.w_obj (universalPoint hF))) (Φ.obj (universalPoint hF)).2 =
      α.app R (hF.homEquiv (𝟙 R))) :
    Φ.toFunctor = (ofFunctorMap α).toFunctor := by
  have key : ∀ {a a' b b' : CommAlgCat.{u} k} (m : a' ⟶ b') (h₁ : a = a') (h₂ : b' = b)
      (h₃ : b = b'), (eqToHom h₁ ≫ m ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₁ ≫ m := by
    rintro a a' b b' m rfl rfl h₃
    simp
  have hobj : ∀ u : F.Elements, Φ.toFunctor.obj u = (ofFunctorMap α).toFunctor.obj u := fun u => by
    refine Functor.Elements.ext _ _ (Φ.w_obj u) ?_
    have hw : (Φ.map (fromUniversal hF u)).1 ≫ eqToHom (Φ.w_obj u) =
        eqToHom (Φ.w_obj (universalPoint hF)) ≫ (fromUniversal hF u).1 := by
      have := Functor.congr_hom Φ.w (fromUniversal hF u)
      exact (congrArg (· ≫ eqToHom (Φ.w_obj u)) this).trans (key _ _ _ _)
    refine (congrArg (A.map _) (Φ.map (fromUniversal hF u)).2.symm).trans ?_
    refine (Functor.map_comp_apply A _ _ _).symm.trans ?_
    refine (congrArg (fun g => A.map g _) hw).trans ((Functor.map_comp_apply A _ _ _).trans ?_)
    refine (congrArg (A.map (fromUniversal hF u).1) h₀).trans ?_
    exact (NatTrans.naturality_apply α (fromUniversal hF u).1 _).symm.trans
      (congrArg (α.app u.1) (fromUniversal hF u).2)
  refine CategoryTheory.Functor.ext hobj fun u v m => CategoryOfElements.ext _ _ _ ?_
  refine (Functor.congr_hom Φ.w m).trans ?_
  refine Eq.trans ?_ ((Functor.map_comp (CategoryOfElements.π A) _ _).trans
    (congrArg₂ (· ≫ ·) (eqToHom_map (CategoryOfElements.π A) (hobj u))
      ((Functor.map_comp (CategoryOfElements.π A) _ _).trans
        (congrArg (_ ≫ ·) (eqToHom_map (CategoryOfElements.π A) (hobj v).symm))))).symm
  rfl

end LanglandsSpectral.FrameTorsor

end
