/-
Central extensions of the oriented bordism category.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Lemmas.Links2.Proofs.Category.BraidedLift
import Canon.Other.Proofs.TQFT.CentralExtension
import Canon.Published2.Bordism.CentralExtension

/-!
# Central extensions of the bordism category

The central extensions of the oriented bordism category in the proofs and officially are the same,
along the equivalence `Published2.Links.Bordism.toOfficial` of the two bordism categories.  The
official notion asks that the endomorphisms of the unit object that give the action of the group lie
over the identity.  This holds in every central extension of the proofs, since the empty manifold is
the only closed manifold with an inverse.

## Main definitions

* `Published2.Links.Bordism.centralExtensionEquiv`: the bijection between the two notions.

## Main results

* `Published2.Links.Bordism.forget_centralExtensionEquiv`: the forgetful functors agree.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon (Bord)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ}

/-- Two bordisms without points are equivalent. -/
theorem equiv_of_isEmpty {M N : BordismB.ClosedOrientedManifold m} [IsEmpty M.carrier]
    [IsEmpty N.carrier] (W W' : BordismB M N) [IsEmpty W.carrier] [IsEmpty W'.carrier] :
    W.Equiv W' :=
  ⟨{ toFun := isEmptyElim
     invFun := isEmptyElim
     left_inv := isEmptyElim
     right_inv := isEmptyElim
     contMDiff_toFun := isEmptyElim
     contMDiff_invFun := isEmptyElim }, isEmptyElim, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩

/-- The empty manifold is the only closed manifold with an inverse under disjoint union. -/
theorem eq_id_of_comp_eq_id {M : BordismB.ClosedOrientedManifold m} [IsEmpty M.carrier]
    {f g : BordismB.Hom M M} (h : f.comp g = BordismB.Hom.id M) : f = BordismB.Hom.id M := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, hg⟩ := BordismB.Hom.isComp_comp f g
  rw [h] at hX
  obtain ⟨ψ, -⟩ := BordismB.Hom.mk_eq_mk_iff.1 hX
  have h0 : IsEmpty (BordismB.cylinder M).carrier :=
    ⟨fun x => isEmptyElim (x : unitInterval × M.carrier).2⟩
  have h1 : IsEmpty W.carrier := ⟨fun w => h0.false (ψ (j w))⟩
  exact BordismB.Hom.mk_eq_mk (equiv_of_isEmpty _ _)

/-- An invertible endomorphism of the unit of the bordism category is the identity. -/
theorem eq_id_of_isIso (f : 𝟙_ (BordismB.ClosedOrientedManifold m) ⟶ 𝟙_ _) [IsIso f] : f = 𝟙 _ :=
  haveI : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold m)).carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier)
  eq_id_of_comp_eq_id (IsIso.hom_inv_id f)

variable {C : Type*} [Category C] {A : Type*} [AddCommGroup A]

/-- The manifolds of a functor to the official bordism category are those of the bordism category of
the proofs. -/
def pullIso (F : C ⥤ BordismB.ClosedOrientedManifold m) (X : C) :
    (toOfficial m).obj ⟨(F.obj X).toOther⟩ ≅ F.obj X :=
  Iso.refl (F.obj X)

/-- A functor to the official bordism category as a functor to that of the proofs. -/
def pull (F : C ⥤ BordismB.ClosedOrientedManifold m) : C ⥤ Bord m where
  obj X := ⟨(F.obj X).toOther⟩
  map f := (toOfficial m).preimage ((pullIso F _).hom ≫ F.map f ≫ (pullIso F _).inv)
  map_id X := (toOfficial m).map_injective (by simp)
  map_comp f g := (toOfficial m).map_injective (by simp)

/-- The image of a morphism in the official category is the given one. -/
theorem map_pull_map (F : C ⥤ BordismB.ClosedOrientedManifold m) {X Y : C} (f : X ⟶ Y) :
    (toOfficial m).map ((pull F).map f) = (pullIso F X).hom ≫ F.map f ≫ (pullIso F Y).inv :=
  (toOfficial m).map_preimage _

/-- Two morphisms have the same image in the category of the proofs if and only if they have the
same image in the official category. -/
theorem pull_map_eq_iff (F : C ⥤ BordismB.ClosedOrientedManifold m) {X Y : C} {f g : X ⟶ Y} :
    (pull F).map f = (pull F).map g ↔ F.map f = F.map g := by
  rw [← (toOfficial m).map_injective.eq_iff, map_pull_map, map_pull_map]
  exact (cancel_epi (pullIso F X).hom).trans (cancel_mono (pullIso F Y).inv)

/-- A functor to the official category is recovered from that to the category of the proofs. -/
theorem pull_comp_toOfficial (F : C ⥤ BordismB.ClosedOrientedManifold m) :
    pull F ⋙ toOfficial m = F :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <| (map_pull_map F f).trans <|
    (Category.id_comp _).trans (Category.comp_id _)

/-- A functor to the category of the proofs is recovered from that to the official category. -/
theorem pull_toOfficial (F : C ⥤ Bord m) : pull (F ⋙ toOfficial m) = F :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <| (toOfficial m).map_injective <|
    (map_pull_map (F ⋙ toOfficial m) f).trans <| (Category.id_comp _).trans (Category.comp_id _)

variable [MonoidalCategory C] [BraidedCategory C]

instance braided_pull (F : C ⥤ BordismB.ClosedOrientedManifold m) [F.Braided] :
    (pull F).Braided :=
  BraidedLift.braided (toOfficial m) F (pull F) (pullIso F) (map_pull_map F)

/-- The braided structure of a functor to the official category is kept. -/
theorem pull_comp_toOfficial_braided (F : C ⥤ BordismB.ClosedOrientedManifold m) [hF : F.Braided] :
    (inferInstance : (pull F ⋙ toOfficial m).Braided) ≍ hF := by
  refine BraidedLift.braided_heq (pull_comp_toOfficial F) (heq_of_eq ?_)
    fun X Y => heq_of_eq ?_
  · refine (congrArg (ε (toOfficial m) ≫ ·)
      (BraidedLift.map_unitIso (toOfficial m) F (pull F) (pullIso F))).trans ?_
    refine (Functor.Monoidal.ε_η_assoc (toOfficial m) _).trans ?_
    exact Category.comp_id _
  · refine (congrArg (μ (toOfficial m) _ _ ≫ ·)
      (BraidedLift.map_tensorIso (toOfficial m) F (pull F) (pullIso F) X Y)).trans ?_
    refine (Functor.Monoidal.μ_δ_assoc (toOfficial m) _ _ _).trans ?_
    refine (congrArg (· ≫ μ F X Y ≫ 𝟙 (F.obj (X ⊗ Y))) (id_tensorHom_id _ _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- The braided structure of a functor to the category of the proofs is kept. -/
theorem pull_toOfficial_braided (F : C ⥤ Bord m) [hF : F.Braided] :
    (inferInstance : (pull (F ⋙ toOfficial m)).Braided) ≍ hF := by
  refine BraidedLift.braided_heq (pull_toOfficial F) (heq_of_eq ?_) fun X Y => heq_of_eq ?_
  · refine (toOfficial m).map_injective ((BraidedLift.map_unitIso (toOfficial m)
      (F ⋙ toOfficial m) (pull (F ⋙ toOfficial m)) (pullIso (F ⋙ toOfficial m))).trans ?_)
    refine (congrArg (η (toOfficial m) ≫ ·) (Category.comp_id _)).trans ?_
    exact Functor.Monoidal.η_ε_assoc (toOfficial m) _
  · refine (toOfficial m).map_injective ((BraidedLift.map_tensorIso (toOfficial m)
      (F ⋙ toOfficial m) (pull (F ⋙ toOfficial m)) (pullIso (F ⋙ toOfficial m)) X Y).trans ?_)
    refine (congrArg (δ (toOfficial m) (F.obj X) (F.obj Y) ≫ · ≫
      μ (F ⋙ toOfficial m) X Y ≫ 𝟙 _) (id_tensorHom_id _ _)).trans ?_
    refine (congrArg (δ (toOfficial m) (F.obj X) (F.obj Y) ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
    exact Functor.Monoidal.δ_μ_assoc (toOfficial m) _ _ _

omit [BraidedCategory C] in
/-- A group that acts on the unit object acts over the identity of the empty manifold. -/
theorem map_scalar_eq_id (F : C ⥤ BordismB.ClosedOrientedManifold m) [F.Monoidal]
    (w : Multiplicative A →* End (𝟙_ C)) (a : Multiplicative A) :
    F.map (w a) = 𝟙 (F.obj (𝟙_ C)) := by
  have : IsIso (w a) := (isUnit_iff_isIso _).1 ((Group.isUnit a).map w)
  have h := eq_id_of_isIso (ε F ≫ F.map (w a) ≫ η F)
  rw [← cancel_epi (ε F), ← cancel_mono (η F), Category.assoc, h, Category.comp_id,
    Functor.Monoidal.ε_η]

/-- The official central extension of a central extension of the proofs. -/
def officialExtension (E : Bord.CentralExtension A m) :
    Published2.Bordism.CentralExtension m A where
  Obj := E.Obj
  forget := E.forget ⋙ toOfficial m
  scalar := E.weight
  surjective_obj := bijective_toOfficial_obj.2.comp E.forget_obj_surjective
  surjective_map X Y := ((toOfficial m).map_surjective).comp E.forget_map_surjective
  map_scalar a := map_scalar_eq_id (E.forget ⋙ toOfficial m) E.weight (.ofAdd a)
  existsUnique_scalar {X Y} f g h := by
    obtain ⟨a, ha, hu⟩ := E.existsUnique_weight f g ((toOfficial m).map_injective h)
    exact ⟨a, by simp [← ha], fun b hb => hu b (by simp [hb])⟩

attribute [local instance] Published2.Bordism.CentralExtension.category
  Published2.Bordism.CentralExtension.monoidalCategory
  Published2.Bordism.CentralExtension.symmetricCategory
  Published2.Bordism.CentralExtension.braided

/-- The central extension of the proofs of an official central extension. -/
def extensionOfOfficial (E : Published2.Bordism.CentralExtension m A) :
    Bord.CentralExtension A m where
  Obj := E.Obj
  forget := pull E.forget
  weight := E.scalar
  forget_obj_surjective X := by
    obtain ⟨Y, hY⟩ := E.surjective_obj ((toOfficial m).obj X)
    exact ⟨Y, bijective_toOfficial_obj.1 hY⟩
  forget_map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := E.surjective_map X Y ((toOfficial m).map f)
    exact ⟨g, (toOfficial m).map_injective <| (map_pull_map E.forget g).trans <|
      ((Category.id_comp _).trans (Category.comp_id _)).trans hg⟩
  existsUnique_weight {X Y} f g h := by
    obtain ⟨a, ha, hu⟩ := E.existsUnique_scalar f g ((pull_map_eq_iff E.forget).1 h)
    exact ⟨a, by simp [ha], fun b hb => hu b (by simp [← hb])⟩

/-- Two central extensions of the proofs are equal if only their forgetful functors may differ, and
these are equal as braided functors. -/
theorem mk_eq_mk {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    {F F' : C ⥤ Bord m} (h : F = F') {B : F.Braided} {B' : F'.Braided} (hB : B ≍ B')
    {w : Multiplicative A →* End (𝟙_ C)} {h₁ h₂ h₃ h₁' h₂' h₃'} :
    Bord.CentralExtension.mk C F w h₁ h₂ h₃ = Bord.CentralExtension.mk C F' w h₁' h₂' h₃' := by
  subst h
  subst hB
  rfl

/-- Two official central extensions are equal if only their forgetful functors may differ, and these
are equal as braided functors. -/
theorem official_mk_eq_mk {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    {F F' : C ⥤ BordismB.ClosedOrientedManifold m} (h : F = F') {B : F.Braided} {B' : F'.Braided}
    (hB : B ≍ B') {w : Multiplicative A →* End (𝟙_ C)} {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'} :
    Published2.Bordism.CentralExtension.mk C F w h₁ h₂ h₃ h₄ =
      Published2.Bordism.CentralExtension.mk C F' w h₁' h₂' h₃' h₄' := by
  subst h
  subst hB
  rfl

/-- **Central extensions of the bordism category** in the proofs are the official ones: the
category, its tensor product and the action of the group are the same, and the forgetful functors
agree along the equivalence of the two bordism categories. -/
def centralExtensionEquiv :
    Bord.CentralExtension A m ≃ Published2.Bordism.CentralExtension m A where
  toFun := officialExtension
  invFun := extensionOfOfficial
  left_inv E := mk_eq_mk (pull_toOfficial E.forget) (pull_toOfficial_braided E.forget)
  right_inv E :=
    official_mk_eq_mk (pull_comp_toOfficial E.forget) (pull_comp_toOfficial_braided E.forget)

/-- The official forgetful functor is that of the proofs, followed by the equivalence of the bordism
categories. -/
theorem forget_centralExtensionEquiv (E : Bord.CentralExtension A m) :
    (centralExtensionEquiv E).forget = E.forget ⋙ toOfficial m :=
  rfl

end Published2.Links.Bordism
