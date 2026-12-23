import Canon.LanglandsStatement.Hecke.BaseChange

/-!
# Laws of the base change of the twisted Hecke correspondence

Base change of the gerbes of roots along maps `t : T' ⟶ T` respects identities and composition, and
the squares of the projections to `T'` and `T` are cartesian: a point over `T'` is a point over `T`
together with a point of `T'` over its projection, and a morphism likewise.

## Main results

* `DerivedGeometry.ClassicalPrestack.prod_hom_ext`
* `LanglandsStatement.rootGerbeBaseChange_id`, `LanglandsStatement.rootGerbeBaseChange_comp`
* `LanglandsStatement.bijective_rootGerbeBaseChange_obj`
* `LanglandsStatement.bijective_rootGerbeBaseChange_map`
* `LanglandsStatement.heckeGerbeBaseChange_id`, `LanglandsStatement.heckeGerbeBaseChange_comp`
* `LanglandsStatement.bijective_heckeGerbeBaseChange_obj`
* `LanglandsStatement.bijective_heckeGerbeBaseChange_map`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProductSnd)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W X Y : ClassicalPrestack k}

/-- Points of a product are pairs of points over one algebra. -/
theorem prod_obj_ext {P Q : (X.prod Y).obj}
    (h₁ : (fiberProductFst X.toFinal Y.toFinal).obj P =
      (fiberProductFst X.toFinal Y.toFinal).obj Q)
    (h₂ : (fiberProductSnd X.toFinal Y.toFinal).obj P =
      (fiberProductSnd X.toFinal Y.toFinal).obj Q) : P = Q := by
  obtain ⟨a, b, i, hi⟩ := P
  obtain ⟨a', b', i', hi'⟩ := Q
  obtain rfl : a = a' := h₁
  obtain rfl : b = b' := h₂
  obtain rfl : i = i' := Iso.ext
    ((IsHomLift.fac' (base k).p (𝟙 (X.p.obj a)) i.hom).trans
      (IsHomLift.fac' (base k).p (𝟙 (X.p.obj a)) i'.hom).symm)
  rfl

/-- Two morphisms over one map of algebras form a morphism of a product. -/
theorem prod_hom_w {P Q : (X.prod Y).obj} (a : P.fst ⟶ Q.fst) (b : P.snd ⟶ Q.snd)
    (hb : Y.p.IsHomLift (X.p.map a) b) :
    X.toFinal.map a ≫ Q.iso.hom = P.iso.hom ≫ Y.toFinal.map b := by
  have h {R S R' S' : CommAlgCat.{u} k} {f : R ⟶ S} {φ : R' ⟶ S'} {i : R ⟶ R'} {j : S ⟶ S'}
      (hR : R' = R) (hS : S' = S) (hi : i = eqToHom rfl ≫ 𝟙 R ≫ eqToHom hR.symm)
      (hj : j = eqToHom rfl ≫ 𝟙 S ≫ eqToHom hS.symm)
      (hφ : φ = eqToHom hR ≫ f ≫ eqToHom hS.symm) : f ≫ j = i ≫ φ := by
    subst hR hS hi hj hφ
    simp
  have := P.isHomLift
  have := Q.isHomLift
  exact h P.base_eq Q.base_eq (IsHomLift.fac' (base k).p (𝟙 (X.p.obj P.fst)) P.iso.hom)
    (IsHomLift.fac' (base k).p (𝟙 (X.p.obj Q.fst)) Q.iso.hom) (IsHomLift.fac' Y.p (X.p.map a) b)

/-- Maps to a product are pairs of maps. -/
theorem prod_hom_ext {A B : W.toBasedCategory ⥤ᵇ (X.prod Y).toBasedCategory}
    (h₁ : A.comp (fiberProductFst X.toFinal Y.toFinal) =
      B.comp (fiberProductFst X.toFinal Y.toFinal))
    (h₂ : A.comp (fiberProductSnd X.toFinal Y.toFinal) =
      B.comp (fiberProductSnd X.toFinal Y.toFinal)) : A = B := by
  have h₁' := congrArg BasedFunctor.toFunctor h₁
  have h₂' := congrArg BasedFunctor.toFunctor h₂
  have h : A.toFunctor = B.toFunctor := by
    refine CategoryTheory.Functor.ext (fun w => prod_obj_ext (Functor.congr_obj h₁' w)
      (Functor.congr_obj h₂' w)) fun w w' f => FiberProductPoint.Hom.ext ?_ ?_
    · refine (Functor.congr_hom h₁' f).trans (Eq.symm ?_)
      change (fiberProductFst X.toFinal Y.toFinal).toFunctor.map (eqToHom _ ≫ _ ≫ eqToHom _) = _
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl
    · refine (Functor.congr_hom h₂' f).trans (Eq.symm ?_)
      change (fiberProductSnd X.toFinal Y.toFinal).toFunctor.map (eqToHom _ ≫ _ ≫ eqToHom _) = _
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rfl
  obtain ⟨A, hA⟩ := A
  obtain rfl : A = B.toFunctor := h
  rfl

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

section Root

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} (M : StackLine W)
  {T T' T'' : ClassicalPrestack k} (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
  (t' : T''.toBasedCategory ⥤ᵇ T'.toBasedCategory)

/-- Base change along the identity is the identity. -/
theorem rootGerbeBaseChange_id :
    rootGerbeBaseChange M (BasedFunctor.id T.toBasedCategory) = BasedFunctor.id _ :=
  ClassicalPrestack.prod_hom_ext rfl rfl

/-- Base change along a composite is the composite. -/
theorem rootGerbeBaseChange_comp :
    rootGerbeBaseChange M (t'.comp t) =
      (rootGerbeBaseChange M t').comp (rootGerbeBaseChange M t) :=
  rfl

/-- A root with a point of `T'` is a root with a point of `T` and a point of `T'` above it. -/
theorem bijective_rootGerbeBaseChange_obj :
    Function.Bijective fun P : ((squareRootGerbe M).prod T').obj =>
      (⟨((rootGerbeBaseChange M t).obj P, (fiberProductSnd _ _).obj P), rfl⟩ :
        {p : ((squareRootGerbe M).prod T).obj × T'.obj //
          (fiberProductSnd _ _).obj p.1 = t.obj p.2}) := by
  refine ⟨fun P Q h => ClassicalPrestack.prod_obj_ext ?_ ?_, ?_⟩
  · exact congrArg (fun p => (ClassicalPrestack.fiberProductFst _ _).obj p.1.1) h
  · exact congrArg (fun p => p.1.2) h
  · rintro ⟨⟨Q, b⟩, h⟩
    have e : T'.p.obj b = (squareRootGerbe M).p.obj Q.fst :=
      (t.w_obj b).symm.trans ((congrArg T.p.obj h).symm.trans Q.base_eq)
    refine ⟨⟨Q.fst, b, eqToIso e.symm, ?_⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    · exact IsHomLift.of_fac' (𝟭 _) _ _ rfl e
        (by exact ((Category.id_comp _).trans (Category.id_comp _)).symm)
    · exact ClassicalPrestack.prod_obj_ext rfl h.symm

/-- Morphisms of such pairs are pairs of morphisms. -/
theorem bijective_rootGerbeBaseChange_map (P Q : ((squareRootGerbe M).prod T').obj) :
    Function.Bijective fun m : P ⟶ Q =>
      (⟨((rootGerbeBaseChange M t).map m, (fiberProductSnd _ _).map m), rfl⟩ :
        {p : ((rootGerbeBaseChange M t).obj P ⟶ (rootGerbeBaseChange M t).obj Q) ×
            ((fiberProductSnd _ _).obj P ⟶ (fiberProductSnd _ _).obj Q) //
          (fiberProductSnd _ _).map p.1 = t.map p.2}) := by
  refine ⟨fun m m' h => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    exact ClassicalPrestack.FiberProductPoint.Hom.ext
      (congrArg (ClassicalPrestack.fiberProductFst _ _).map h₁ :) h₂
  · rintro ⟨⟨m, b⟩, h⟩
    have hm := ClassicalPrestack.FiberProductPoint.isHomLift_snd m
    rw [show m.snd = t.map b from h] at hm
    have hb := (t.isHomLift_iff ((squareRootGerbe M).p.map m.fst) b).1 hm
    exact ⟨⟨m.fst, b, ClassicalPrestack.prod_hom_w (P := P) (Q := Q) m.fst b hb⟩,
      Subtype.ext (Prod.ext (ClassicalPrestack.FiberProductPoint.Hom.ext rfl h.symm) rfl)⟩

end Root

section Hecke

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T T' T'' : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) (t' : T''.toBasedCategory ⥤ᵇ T'.toBasedCategory)

/-- Base change along the identity is the identity. -/
theorem heckeGerbeBaseChange_id :
    heckeGerbeBaseChange L ρ r g (BasedFunctor.id T.toBasedCategory) = BasedFunctor.id _ :=
  rfl

/-- Base change along a composite is the composite. -/
theorem heckeGerbeBaseChange_comp :
    heckeGerbeBaseChange L ρ r g (t'.comp t) =
      (heckeGerbeBaseChange L ρ r (t.comp g) t').comp (heckeGerbeBaseChange L ρ r g t) :=
  rfl

/-- A pair of roots over `T'` is one over `T` with a point of `T'` above that of `T`. -/
theorem bijective_heckeGerbeBaseChange_obj :
    Function.Bijective fun P : (heckeGerbe L ρ r (t.comp g)).obj =>
      (⟨((heckeGerbeBaseChange L ρ r g t).obj P, (fiberProductSnd _ _).obj P), rfl⟩ :
        {p : (heckeGerbe L ρ r g).obj × T'.obj //
          (fiberProductSnd _ _).obj p.1 = t.obj p.2}) := by
  constructor
  · rintro ⟨a, b, i, hi⟩ ⟨a', b', i', hi'⟩ h
    obtain rfl : b = b' := congrArg (fun p => p.1.2) h
    obtain ⟨rfl, h'⟩ := ClassicalPrestack.FiberProductPoint.mk.inj (congrArg (fun p => p.1.1) h)
    obtain rfl := eq_of_heq h'.2
    rfl
  · rintro ⟨⟨⟨a, c, i, hi⟩, b⟩, h⟩
    obtain rfl : c = t.obj b := h
    exact ⟨⟨a, b, i, hi⟩, rfl⟩

/-- Morphisms of pairs of roots over `T'` are those over `T` with a morphism of `T'` above that of
`T`. -/
theorem bijective_heckeGerbeBaseChange_map (P Q : (heckeGerbe L ρ r (t.comp g)).obj) :
    Function.Bijective fun m : P ⟶ Q =>
      (⟨((heckeGerbeBaseChange L ρ r g t).map m, (fiberProductSnd _ _).map m), rfl⟩ :
        {p : ((heckeGerbeBaseChange L ρ r g t).obj P ⟶ (heckeGerbeBaseChange L ρ r g t).obj Q) ×
            ((fiberProductSnd _ _).obj P ⟶ (fiberProductSnd _ _).obj Q) //
          (fiberProductSnd _ _).map p.1 = t.map p.2}) := by
  constructor
  · intro m m' h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    exact ClassicalPrestack.FiberProductPoint.Hom.ext
      (congrArg (ClassicalPrestack.fiberProductFst _ _).map h₁ :) h₂
  · rintro ⟨⟨⟨a, c, w⟩, b⟩, h⟩
    obtain rfl : c = t.map b := h
    exact ⟨⟨a, b, w⟩, rfl⟩

end Hecke

end LanglandsStatement

end
