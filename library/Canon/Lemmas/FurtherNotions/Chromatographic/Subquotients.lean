import Canon.Lemmas.FurtherNotions.Chromatographic.Sequence
import Canon.Lemmas.FurtherNotions.Chromatographic.Subcategory
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject

/-!
# The subquotients of a filtered object

A sequence in a triangulated category, indexed by the integers, is a filtered object. Its
subquotients are the cones of its maps, and they form a spectral object if they are functorial. In
the bounded below derived category of an abelian category with enough injectives every sequence has
such a spectral object.

## Main definitions and results

* `FurtherNotions.IsSubquotients F X`: the spectral object `X` consists of the subquotients of `F`.
* `FurtherNotions.exists_isSubquotients`: every sequence has a spectral object.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows CochainComplex.mappingCone

namespace FurtherNotions

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The spectral object `X` consists of the subquotients of the sequence `F`: the value of `X` at
`s ≤ t` is a cone of the map `F s ⟶ F t`, in a natural way, and the connecting maps of `X` come from
those of the cones. -/
def IsSubquotients (F : ℤ ⥤ C) (X : Triangulated.SpectralObject C ℤ) : Prop :=
  ∃ (p : (evaluation _ _).obj 1 ⋙ F ⟶ X.ω₁)
    (d : X.ω₁ ⟶ (evaluation _ _).obj 0 ⋙ F ⋙ shiftFunctor C (1 : ℤ)),
    (∀ {s t : ℤ} (h : s ⟶ t),
      Triangle.mk (F.map h) (p.app (mk₁ h)) (d.app (mk₁ h)) ∈ distTriang C) ∧
    ∀ {r s t : ℤ} (g : r ⟶ s) (h : s ⟶ t), X.δ g h = d.app (mk₁ h) ≫ (p.app (mk₁ g))⟦(1 : ℤ)⟧'

namespace IsSubquotients

variable {F : ℤ ⥤ C} {X : Triangulated.SpectralObject C ℤ} (hX : IsSubquotients F X)

include hX

/-- The sequence may be replaced by an isomorphic one. -/
theorem of_iso {F' : ℤ ⥤ C} (e : F ≅ F') : IsSubquotients F' X := by
  obtain ⟨p, d, hT, hδ⟩ := hX
  refine ⟨Functor.whiskerLeft _ e.inv ≫ p, d ≫ Functor.whiskerLeft _ (Functor.whiskerRight e.hom _),
    fun {s t} h ↦ ?_, fun {_ s _} g h ↦ ?_⟩
  · refine isomorphic_distinguished _ (hT h) _ (Triangle.isoMk _ _ (e.symm.app s) (e.symm.app t)
      (Iso.refl _) (e.inv.naturality h) (Category.comp_id _) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (d.app (mk₁ h) ≫ ·)
      (((e.app s).map_hom_inv_id (shiftFunctor C (1 : ℤ))))).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  · refine (hδ g h).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (d.app (mk₁ h) ≫ ·) (((Category.id_comp _).symm.trans (congrArg (· ≫ _)
      ((e.app s).map_hom_inv_id (shiftFunctor C (1 : ℤ))).symm)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_comp _ _).symm)))

/-- A triangulated functor respects subquotients. -/
theorem map {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated] : IsSubquotients (F ⋙ G) (X.mapTriangulatedFunctor G) := by
  obtain ⟨p, d, hT, hδ⟩ := hX
  refine ⟨Functor.whiskerRight p G, Functor.whiskerRight d G ≫
    Functor.whiskerLeft ((evaluation _ _).obj 0 ⋙ F) (G.commShiftIso (1 : ℤ)).hom,
    fun h ↦ G.map_distinguished _ (hT h), fun g h ↦ ?_⟩
  refine (congrArg (· ≫ _) ((congrArg G.map (hδ g h)).trans (G.map_comp _ _))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((G.commShiftIso (1 : ℤ)).hom.naturality (p.app (mk₁ g)))).trans (Category.assoc _ _ _).symm)

omit hX in
/-- If the terms of a sequence lie in a triangulated subcategory, then the subquotients do. -/
theorem lift {P : ObjectProperty C} [P.IsTriangulated] {F : ℤ ⥤ P.FullSubcategory}
    (hX : IsSubquotients (F ⋙ P.ι) X) (h : ∀ D, P (X.ω₁.obj D)) :
    IsSubquotients F (liftSpectralObject X P h) := by
  obtain ⟨p, d, hT, hδ⟩ := hX
  let p' : (evaluation _ _).obj 1 ⋙ F ⟶ P.lift X.ω₁ h :=
    (P.fullyFaithfulι.whiskeringRight _).preimage p
  let d' : P.lift X.ω₁ h ⟶ (evaluation _ _).obj 0 ⋙ F ⋙ shiftFunctor _ (1 : ℤ) :=
    (P.fullyFaithfulι.whiskeringRight _).preimage (d ≫
      Functor.whiskerLeft ((evaluation _ _).obj 0 ⋙ F) (P.ι.commShiftIso (1 : ℤ)).inv)
  refine ⟨p', d', fun h' ↦ ?_, fun g h' ↦ ?_⟩
  · refine isomorphic_distinguished _ (hT h') _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    refine (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm))
    exact (Category.assoc _ _ _).trans ((congrArg (d.app (mk₁ h') ≫ ·)
      ((P.ι.commShiftIso (1 : ℤ)).inv_hom_id_app _)).trans (Category.comp_id _))
  · apply P.ι.map_injective
    have h₁ : P.ι.map (d'.app (mk₁ h') ≫ (shiftFunctor _ (1 : ℤ)).map (p'.app (mk₁ g))) =
        (d.app (mk₁ h') ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app _) ≫
          P.ι.map ((shiftFunctor _ (1 : ℤ)).map (p'.app (mk₁ g))) := P.ι.map_comp _ _
    refine (congrArg (· ≫ _) (hδ g h')).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
      (h₁.trans (Category.assoc _ _ _)).symm))
    exact congrArg (_ ≫ ·) ((P.ι.commShiftIso (1 : ℤ)).inv.naturality (p'.app (mk₁ g)))

end IsSubquotients

section Complexes

variable {A : Type*} [Category* A] [Abelian A]

/-- The mapping cones are the subquotients of a sequence of complexes. -/
theorem isSubquotients_mappingCone (W : ℤ ⥤ CochainComplex A ℤ) :
    IsSubquotients (W ⋙ HomotopyCategory.quotient _ _)
      ((HomotopyCategory.spectralObjectMappingCone A).precomp W) := by
  let S := HomotopyCategory.spectralObjectMappingCone A
  let X := S.precomp W
  let m (D : ComposableArrows ℤ 1) : W.obj (D.obj 0) ⟶ W.obj (D.obj 1) := W.map (map' D 0 1)
  let T {D E : ComposableArrows ℤ 1} (f : D ⟶ E) :=
    (HomotopyCategory.quotient A (.up ℤ)).mapTriangle.map (triangleMap (m D) (m E)
      (W.map (f.app 0)) (W.map (f.app 1)) ((W.map_comp _ _).symm.trans
        ((congrArg W.map (naturality' f 0 1)).trans (W.map_comp _ _))))
  let p : (evaluation _ _).obj 1 ⋙ W ⋙ HomotopyCategory.quotient _ _ ⟶ X.ω₁ :=
    { app D := (HomotopyCategory.quotient _ _).map (inr (m D))
      naturality _ _ f := (T f).comm₂.symm }
  let d : X.ω₁ ⟶ (evaluation _ _).obj 0 ⋙ (W ⋙ HomotopyCategory.quotient _ _) ⋙
      shiftFunctor _ (1 : ℤ) :=
    { app D := (triangleh (m D)).mor₃
      naturality _ _ f := (T f).comm₃.symm }
  refine ⟨p, d, fun h ↦ HomotopyCategory.mappingCone_triangleh_distinguished (W.map h),
    fun g h ↦ ?_⟩
  let a : X.ω₁.obj (mk₁ h) ⟶ X.ω₁.obj (mk₁ h) :=
    S.ω₁.map (Y := mk₁ (W.map h)) (W.mapComposableArrowsObjMk₁Iso h).hom
  let b : (X.ω₁.obj (mk₁ g))⟦(1 : ℤ)⟧ ⟶ (X.ω₁.obj (mk₁ g))⟦(1 : ℤ)⟧ :=
    (S.ω₁.map (X := mk₁ (W.map g)) (W.mapComposableArrowsObjMk₁Iso g).inv)⟦(1 : ℤ)⟧'
  let δ : X.ω₁.obj (mk₁ h) ⟶ (X.ω₁.obj (mk₁ g))⟦(1 : ℤ)⟧ :=
    S.δ'.app ((W.mapComposableArrows 2).obj (mk₂ g h))
  have ha : a = 𝟙 _ := (congrArg (HomotopyCategory.quotient _ _).map (map_id (W.map h))).trans
    ((HomotopyCategory.quotient _ _).map_id _)
  have hb : b = 𝟙 _ := (congrArg (shiftFunctor _ (1 : ℤ)).map ((congrArg
    (HomotopyCategory.quotient _ _).map (map_id (W.map g))).trans
      ((HomotopyCategory.quotient _ _).map_id _))).trans ((shiftFunctor _ (1 : ℤ)).map_id _)
  have h₁ : δ = d.app (mk₁ h) ≫ (p.app (mk₁ g))⟦(1 : ℤ)⟧' :=
    (congrArg (· ≫ _) ((HomotopyCategory.quotient _ _).map_comp _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (((HomotopyCategory.quotient A (.up ℤ)).commShiftIso (1 : ℤ)).hom.naturality
          (inr (W.map g)))).trans (Category.assoc _ _ _).symm))
  change a ≫ δ ≫ b = _
  rw [ha, hb, h₁, Category.id_comp, Category.comp_id]

/-- **The spectral object of a filtered object.** Every sequence in the bounded below derived
category has a spectral object of subquotients. -/
theorem exists_isSubquotients [HasDerivedCategory A] [EnoughInjectives A]
    (F : ℤ ⥤ DerivedCategory.Plus A) : ∃ X, IsSubquotients F X := by
  obtain ⟨W, ⟨e⟩⟩ := exists_complexes_iso F
  have hX := ((isSubquotients_mappingCone W).map DerivedCategory.Qh).of_iso e
  refine ⟨_, IsSubquotients.lift hX fun D ↦ ?_⟩
  obtain ⟨s, t, h, rfl⟩ := mk₁_surjective D
  obtain ⟨p, d, hT, -⟩ := hX
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ (hT h) (F.obj s).property (F.obj t).property

end Complexes

end FurtherNotions
