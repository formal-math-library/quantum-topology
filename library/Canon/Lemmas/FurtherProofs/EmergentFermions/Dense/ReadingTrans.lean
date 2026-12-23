/-
Transformations from objects with readings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingLift

/-!
# Transformations into objects with readings

Let `J : B ⥤ᵖ M` be a pseudofunctor, `K` a pseudofunctor on its values and `L` a pseudofunctor from
`B` to the objects with readings. A transformation from `J` to the objects that are read turns into
one from `K` to their images.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectFunctor.along`: the composite of `J` and `K`.
* `FurtherProofs.EmergentFermions.Reading.exists_trans`: the transformation of images.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]

namespace Reading

variable {ι : Type u₃} {R : ι → M} {K : ObjectFunctor R D} {P Q S : Reading K}

/-- The images of a square. -/
def imageSquare {i j : ι} {x : R i ⟶ R j} {f : P ⟶ Q} {p : R i ⟶ P.obj} {q : R j ⟶ Q.obj}
    (n : x ≫ q ≅ p ≫ Hom.map f) :
    (K.map i j).obj x ≫ (Q.point j).obj q ≅ (P.point i).obj p ≫ Hom.image f :=
  Q.act x q ≪≫ (Q.point i).mapIso n ≪≫ (Hom.square f p).symm

theorem square_inv_comm {f g : P ⟶ Q} (s : f ⟶ g) {i : ι} (p : R i ⟶ P.obj) :
    (Hom.square f p).inv ≫ (P.point i).obj p ◁ Cell.image s =
      (Q.point i).map (p ◁ Cell.map s) ≫ (Hom.square g p).inv := by
  rw [Iso.inv_comp_eq, ← Cell.comm_assoc, Iso.hom_inv_id, Category.comp_id]

theorem imageSquare_naturality {i j : ι} {x y : R i ⟶ R j} {f g : P ⟶ Q} {p : R i ⟶ P.obj}
    {q : R j ⟶ Q.obj} {n : x ≫ q ≅ p ≫ Hom.map f} {m : y ≫ q ≅ p ≫ Hom.map g} {η : x ⟶ y}
    {s : f ⟶ g} (h : η ▷ q ≫ m.hom = n.hom ≫ p ◁ Cell.map s) :
    (K.map i j).map η ▷ (Q.point j).obj q ≫ (imageSquare m).hom =
      (imageSquare n).hom ≫ (P.point i).obj p ◁ Cell.image s := by
  simp only [imageSquare, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    square_inv_comm]
  rw [Q.act_naturality_left_assoc, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

theorem imageSquare_id {i : ι} {x : R i ⟶ R i} {f : P ⟶ P} {p : R i ⟶ P.obj}
    {n : x ≫ p ≅ p ≫ Hom.map f} {η : x ⟶ 𝟙 (R i)} {s : f ⟶ 𝟙 P}
    (h : n.hom ≫ p ◁ Cell.map s = η ▷ p ≫ (λ_ _).hom ≫ (ρ_ _).inv) :
    (imageSquare n).hom ≫ (P.point i).obj p ◁ Cell.image s =
      ((K.map i i).map η ≫ (K.mapId i).hom) ▷ (P.point i).obj p ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have hid : (Hom.square (𝟙 P) p).inv = (P.point i).map (ρ_ p).hom ≫ (ρ_ _).inv := rfl
  simp only [imageSquare, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    square_inv_comm]
  rw [← Functor.map_comp_assoc, h, hid, ← Functor.map_comp_assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Functor.map_comp, Category.assoc,
    ← P.act_naturality_left_assoc, reassoc_of% (act_id P p), comp_whiskerRight_assoc]

theorem imageSquare_comp {i j l : ι} {x : R i ⟶ R j} {y : R j ⟶ R l} {z : R i ⟶ R l} {f : P ⟶ Q}
    {g : Q ⟶ S} {t : P ⟶ S} {p : R i ⟶ P.obj} {q : R j ⟶ Q.obj} {r : R l ⟶ S.obj}
    {n : x ≫ q ≅ p ≫ Hom.map f} {m : y ≫ r ≅ q ≫ Hom.map g} {o : z ≫ r ≅ p ≫ Hom.map t}
    {η : z ⟶ x ≫ y} {s : t ⟶ f ≫ g} (h : o.hom ≫ p ◁ Cell.map s = η ▷ r ≫ (α_ _ _ _).hom ≫
      x ◁ m.hom ≫ (α_ _ _ _).inv ≫ n.hom ▷ Hom.map g ≫ (α_ _ _ _).hom) :
    (imageSquare o).hom ≫ (P.point i).obj p ◁ Cell.image s =
      ((K.map i l).map η ≫ (K.mapComp x y).hom) ▷ (S.point l).obj r ≫ (α_ _ _ _).hom ≫
        (K.map i j).obj x ◁ (imageSquare m).hom ≫ (α_ _ _ _).inv ≫
          (imageSquare n).hom ▷ Hom.image g ≫ (α_ _ _ _).hom := by
  have hsq : (Hom.square (f ≫ g) p).inv =
    (((S.point i).map (α_ p (Hom.map f) (Hom.map g)).inv ≫ (Hom.square g (p ≫ Hom.map f)).inv) ≫
      (Hom.square f p).inv ▷ Hom.image g) ≫ (α_ _ _ _).hom := rfl
  have h₁ : (K.map i j).obj x ◁ (Hom.square g q).inv ≫ (α_ _ _ _).inv ≫
      (Q.act x q).hom ▷ Hom.image g =
    (S.act x (q ≫ Hom.map g)).hom ≫ (S.point i).map (α_ _ _ _).inv ≫
      (Hom.square g (x ≫ q)).inv := by
    rw [← cancel_epi ((K.map i j).obj x ◁ (Hom.square g q).hom), whiskerLeft_hom_inv_assoc,
      reassoc_of% (Hom.square_act g x q), ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  have h₂ : (Hom.square g (x ≫ q)).inv ≫ (Q.point i).map n.hom ▷ Hom.image g =
      (S.point i).map (n.hom ▷ Hom.map g) ≫ (Hom.square g (p ≫ Hom.map f)).inv := by
    rw [Iso.inv_comp_eq, ← Hom.square_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [imageSquare, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    square_inv_comm, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [← Functor.map_comp_assoc, h, hsq, reassoc_of% h₁, reassoc_of% h₂,
    S.act_naturality_right_assoc, S.act_assoc_assoc, S.act_naturality_left_assoc]
  simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]

end Reading

variable {B : Type u₃} [Bicategory.{w₃, v₃} B]

/-- A pseudofunctor on the values of `J`, after `J`. -/
@[simps, reducible]
def ObjectFunctor.along {J : B ⥤ᵖ M} (K : ObjectFunctor J.obj D) : B ⥤ᵖ D where
  obj := K.obj
  map {b c} f := (K.map b c).obj (J.map f)
  map₂ {b c _ _} η := (K.map b c).map (J.map₂ η)
  mapId b := (K.map b b).mapIso (J.mapId b) ≪≫ K.mapId b
  mapComp {a b c} f g := (K.map a c).mapIso (J.mapComp f g) ≪≫ K.mapComp (J.map f) (J.map g)
  map₂_whisker_left f g h η := by
    simp only [J.map₂_whisker_left, Functor.map_comp, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    rw [← K.mapComp_naturality_right_assoc, Iso.hom_inv_id_assoc]
  map₂_whisker_right η h := by
    simp only [J.map₂_whisker_right, Functor.map_comp, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    rw [← K.mapComp_naturality_left_assoc, Iso.hom_inv_id_assoc]
  map₂_associator f g h := by
    simp only [J.map₂_associator, Functor.map_comp, Iso.trans_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc, comp_whiskerRight,
      Bicategory.whiskerLeft_comp]
    rw [← K.mapComp_naturality_left_assoc, ← K.mapComp_assoc_assoc, whiskerLeft_hom_inv_assoc,
      ← K.mapComp_naturality_right_assoc, Iso.hom_inv_id_assoc]
  map₂_left_unitor f := by
    simp only [J.map₂_left_unitor, Functor.map_comp, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, comp_whiskerRight]
    rw [← K.mapComp_naturality_left_assoc, K.mapComp_id_left]
  map₂_right_unitor f := by
    simp only [J.map₂_right_unitor, Functor.map_comp, Iso.trans_hom,
      Functor.mapIso_hom, Category.assoc, Bicategory.whiskerLeft_comp]
    rw [← K.mapComp_naturality_right_assoc, K.mapComp_id_right]

namespace Reading

variable {J : B ⥤ᵖ M} {K : ObjectFunctor J.obj D} {L : B ⥤ᵖ Reading K}

/-- A transformation to the objects that are read gives one to their images. -/
theorem exists_trans (ε : J ⟶ L.comp (source K)) :
    ∃ τ : K.along ⟶ L.comp (target K), ∀ b, τ.app b = ((L.obj b).point b).obj (ε.app b) := by
  let e (b : B) : J.obj b ⟶ (L.obj b).obj := ε.app b
  let n {b c : B} (f : b ⟶ c) : J.map f ≫ e c ≅ e b ≫ Hom.map (L.map f) := ε.naturality f
  refine ⟨{ app := fun b => ((L.obj b).point b).obj (e b)
            naturality := fun {b c} f => imageSquare (n f)
            naturality_naturality := fun η => imageSquare_naturality (ε.naturality_naturality η)
            naturality_id := fun b => ?_
            naturality_comp := fun {a b c} f g => ?_ }, fun b => rfl⟩
  · exact imageSquare_id (s := (L.mapId b).hom ≫ 𝟙 _) (ε.naturality_id b)
  · exact imageSquare_comp (s := (L.mapComp f g).hom ≫ 𝟙 _) (ε.naturality_comp f g)

end Reading

end FurtherProofs.EmergentFermions

end
