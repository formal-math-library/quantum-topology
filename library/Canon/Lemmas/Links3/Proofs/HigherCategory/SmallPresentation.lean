import Canon.Lemmas.Links.Proofs.HigherCategory.LocalDiagram
import Canon.Lemmas.Links3.Proofs.InfinityCat.InjectiveFibration
import Canon.Published3.HigherCategory.SmallPresentation

/-!
# Presentations of presentable infinity-categories

The proofs present a presentable infinity-category by a small category and a family of maps of
diagrams of simplicial sets, the official presentations by a small category and a small class of
such maps.  Each presentation of the one kind gives one of the other kind with the same objects, and
the slices over a diagram have internal homs for the one kind exactly when they have them for the
other.

## Main results

* `Published3.Links.SmallPresentation.exists_toPresentation_eq`: all official presentations arise
  from those of the proofs.
* `Published3.Links.SmallPresentation.isObject_iff`: the objects agree.
* `Published3.Links.SmallPresentation.hasInternalHomsOver_iff`: so do the internal homs.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace Published3.Links.SmallPresentation

attribute [local instance] Over.cartesianMonoidalCategory

/-- The official presentation given by a presentation of the proofs: the same small category, and
the class of the maps of the family. -/
def toPresentation (Q : Canon.PresentableQuasicategory) : SmallPresentation.{0} where
  shape := Q.Index
  maps := MorphismProperty.ofHoms Q.gen
  isSmall := inferInstance

/-- Every official presentation comes from one of the proofs. -/
theorem exists_toPresentation_eq (P : SmallPresentation.{0}) : ∃ Q, toPresentation Q = P := by
  obtain ⟨J, S, hS⟩ := P
  obtain ⟨G, A, B, f, rfl⟩ := (MorphismProperty.isSmall_iff_eq_ofHoms.{0} S).1 hS
  exact ⟨⟨J, G, A, B, f⟩, rfl⟩

/-- The objects of a presentation of the proofs are the local diagrams, the objects of the official
presentation. -/
theorem isObject_iff (Q : Canon.PresentableQuasicategory) (X : Q.Index ⥤ SSet.{0}) :
    Q.IsObject X ↔ SimplicialPresheaf.IsLocal (toPresentation Q).maps X :=
  Published.Links.LocalDiagram.isObject_iff Q X

section MapsOver

variable {J : Type} [SmallCategory J] {c : J ⥤ SSet.{0}}

/-- The maps over `c` from the product of a diagram with a simplicial set. -/
def homEquiv (W Y : Over c) (K : SSet.{0}) : (cylinderOver W K ⟶ Y) ≃
    {φ : W.left ⋙ tensorRight K ⟶ Y.left // φ ≫ Y.hom = Canon.mapSpace.proj W.left K ≫ W.hom} where
  toFun h := ⟨⟨fun j => h.left.app j, fun _ _ a => h.left.naturality a⟩,
    NatTrans.ext (funext fun j => congr_app (Over.w h) j)⟩
  invFun φ := Over.homMk ⟨fun j => φ.1.app j, fun _ _ a => φ.1.naturality a⟩
    (NatTrans.ext (funext fun j => congr_app φ.2 j))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The simplicial sets of maps over `c` agree. -/
def mapsOverIso (W Y : Over c) : mapsOver W Y ≅ Canon.overMapSpace W.hom Y.hom :=
  NatIso.ofComponents (fun n => (homEquiv W Y (SSet.stdSimplex.obj n.unop)).toIso)
    fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <|
      NatTrans.ext (funext fun _ => congrArg (· ≫ _) (id_tensorHom _ _))

/-- Composition with a map over `c`, on the simplicial sets of maps over `c`. -/
def precomp {V V' : Over c} (f : V' ⟶ V) (Y : Over c) : mapsOver V Y ⟶ mapsOver V' Y where
  app n := ↾fun h => cylinderOver.map f (𝟙 _) ≫ h
  naturality m n a := ConcreteCategory.hom_ext _ _ fun h => by
    have e := (cylinderOver.map_map f (𝟙 _) (𝟙 V) (SSet.stdSimplex.map a.unop)).trans
      ((congrArg₂ (fun x y => cylinderOver.map x y) ((Category.comp_id f).trans
        (Category.id_comp f).symm) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (cylinderOver.map_map (𝟙 V') (SSet.stdSimplex.map a.unop) f (𝟙 _)).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) e).trans (Category.assoc _ _ _))

/-- Composition with an isomorphism over `c` and then with its inverse changes nothing. -/
theorem map_hom_map_inv {V V' Y : Over c} (i : V' ≅ V) {K : SSet.{0}} (h : cylinderOver V' K ⟶ Y) :
    cylinderOver.map i.hom (𝟙 K) ≫ cylinderOver.map i.inv (𝟙 K) ≫ h = h := by
  rw [← Category.assoc, cylinderOver.map_map, i.hom_inv_id, cylinderOver.map_id _ (by simp),
    Category.id_comp]

/-- Composition with an isomorphism over `c`, on the simplicial sets of maps over `c`. -/
def precompIso {V V' : Over c} (i : V' ≅ V) (Y : Over c) : mapsOver V Y ≅ mapsOver V' Y where
  hom := precomp i.hom Y
  inv := precomp i.inv Y
  hom_inv_id := by
    ext n h
    exact map_hom_map_inv i.symm h
  inv_hom_id := by
    ext n h
    exact map_hom_map_inv i h

/-- The exchange of the two factors of a product over `c`. -/
def swap (X W : Over c) : X ⊗ W ≅ W ⊗ X where
  hom := lift (snd X W) (fst X W)
  inv := lift (snd W X) (fst W X)

/-- The fibre product of `X` with a map over `c` from the product of `W` with a simplicial set to
`H`, for both notions. -/
theorem cylinderOver_lift_eq {H X W : Over c} {K : SSet.{0}} (h : cylinderOver W K ⟶ H) :
    cylinderOver.map (swap X W).hom (𝟙 K) ≫
        lift (cylinderOver.map (fst W X) (𝟙 K) ≫ h) (cylinderOver.proj _ _ ≫ snd W X) =
      (homEquiv (X ⊗ W) (X ⊗ H) K).symm ⟨Canon.pullbackFamily W.hom K (homEquiv W H K h).1
        (homEquiv W H K h).2, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom)
          (Canon.pullbackFamily_fst (p := X.hom) W.hom K _ (homEquiv W H K h).2)).trans
            (Category.assoc _ _ _))⟩ ≫ (swap X H).hom := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have e := Canon.pullbackFamily_snd (p := X.hom) W.hom K _ (homEquiv W H K h).2
    rw [Category.assoc, Category.assoc, lift_fst, ← Category.assoc, cylinderOver.map_map, swap,
      swap, lift_fst, lift_fst, Category.comp_id]
    exact Over.OverMorphism.ext (NatTrans.ext (funext fun j =>
      (congrArg (· ≫ h.left.app j) (tensorHom_id _ _)).trans (congr_app e j).symm))
  · have e := Canon.pullbackFamily_fst (p := X.hom) W.hom K _ (homEquiv W H K h).2
    rw [Category.assoc, Category.assoc, lift_snd, ← Category.assoc, cylinderOver.map_proj, swap,
      swap, lift_snd, Category.assoc, lift_snd]
    exact Over.OverMorphism.ext (NatTrans.ext (funext fun j => (congr_app e j).symm))

/-- **The comparison maps agree.**  An evaluation map `e` to `Y` from the product of `H` and `X`
over `c` compares maps to `H` and maps to `Y` in the same way for both notions. -/
theorem evaluationOver_comp {H X Y : Over c} (e : H ⊗ X ⟶ Y) (W : Over c)
    (hev : ((swap X H).hom ≫ e).left ≫ Y.hom = pullback.fst X.hom H.hom ≫ X.hom) :
    evaluationOver e W ≫ (precompIso (swap X W) Y).hom ≫ (mapsOverIso (X ⊗ W) Y).hom =
      (mapsOverIso W H).hom ≫
        Canon.internalHomComparison W.hom ((swap X H).hom ≫ e).left hev := by
  ext n h
  refine Subtype.ext ?_
  have := congrArg (fun f => ((homEquiv (X ⊗ W) Y _) (f ≫ e)).1) (cylinderOver_lift_eq (X := X) h)
  exact this

/-- The comparison maps of the two notions are weak equivalences at the same time. -/
theorem weakEquivalences_evaluationOver_iff {H X Y : Over c} (e : H ⊗ X ⟶ Y) (W : Over c)
    (hev : ((swap X H).hom ≫ e).left ≫ Y.hom = pullback.fst X.hom H.hom ≫ X.hom) :
    SSet.weakEquivalences (evaluationOver e W) ↔ Canon.IsWeakEquivalence
      (Canon.internalHomComparison W.hom ((swap X H).hom ≫ e).left hev) := by
  rw [← InjectiveFibration.isWeakEquivalence_iff, ← Canon.IsWeakEquivalence.comp_iff_left
    (.of_isIso ((precompIso (swap X W) Y).hom ≫ (mapsOverIso (X ⊗ W) Y).hom)),
    evaluationOver_comp e W hev,
    Canon.IsWeakEquivalence.comp_iff_right (.of_isIso (mapsOverIso W H).hom)]

end MapsOver

/-- **The slices with internal homs agree**: the slice over `c` has internal homs in the sense of
the proofs exactly when it has them in the official sense. -/
theorem hasInternalHomsOver_iff (Q : Canon.PresentableQuasicategory) (c : Q.Index ⥤ SSet.{0}) :
    Q.HasInternalHomsOver c ↔ (toPresentation Q).HasInternalHomsOver c := by
  constructor
  · intro h (X : Over (T := Q.Index ⥤ SSet.{0}) c) (Y : Over (T := Q.Index ⥤ SSet.{0}) c) hX hY
    obtain ⟨H, r, ev, hev, hH, hr, hW⟩ := h X.left Y.left X.hom Y.hom ((isObject_iff Q _).2 hX.1)
      ((isObject_iff Q _).2 hY.1) ((InjectiveFibration.isInjectiveFibration_iff _).2 hX.2)
      ((InjectiveFibration.isInjectiveFibration_iff _).2 hY.2)
    let f : X ⊗ Over.mk r ⟶ Y := Over.homMk ev hev
    let e : Over.mk r ⊗ X ⟶ Y := (swap X (Over.mk r)).inv ≫ f
    have he : ((swap X (Over.mk r)).hom ≫ e).left = ev :=
      congrArg CommaMorphism.left ((swap X (Over.mk r)).hom_inv_id_assoc f)
    refine ⟨Over.mk r, e, ⟨(isObject_iff Q _).1 hH,
      (InjectiveFibration.isInjectiveFibration_iff _).1 hr⟩, fun W hW' => ?_⟩
    refine (weakEquivalences_evaluationOver_iff e W ((congrArg (· ≫ Y.hom) he).trans hev)).2 ?_
    simp only [he]
    exact hW W.left W.hom ((isObject_iff Q _).2 hW')
  · intro h X Y p q hX hY hp hq
    obtain ⟨H, e, hH, hW⟩ := h (Over.mk p) (Over.mk q) ⟨(isObject_iff Q _).1 hX,
      (InjectiveFibration.isInjectiveFibration_iff _).1 hp⟩ ⟨(isObject_iff Q _).1 hY,
      (InjectiveFibration.isInjectiveFibration_iff _).1 hq⟩
    exact ⟨H.left, H.hom, ((swap (Over.mk p) H).hom ≫ e).left, Over.w _, (isObject_iff Q _).2 hH.1,
      (InjectiveFibration.isInjectiveFibration_iff _).2 hH.2, fun W t hW' =>
        (weakEquivalences_evaluationOver_iff e (Over.mk t) (Over.w _)).1
          (hW (Over.mk t) ((isObject_iff Q _).1 hW'))⟩

end Published3.Links.SmallPresentation
