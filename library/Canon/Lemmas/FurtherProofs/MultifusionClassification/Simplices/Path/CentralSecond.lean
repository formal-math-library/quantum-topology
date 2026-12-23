/-
The second projection of the squares of a central functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Central

/-!
# The second projection of central squares

The comparisons and half-braidings of the squares of a central functor agree on the squares with
those of the endomorphisms of the last object.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {i j l m : ι} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] (J : D.CentralFunctor E)

namespace PathObj.Hom

/-- For endomorphisms of a unit, the square is trivial. -/
theorem matches_unit_iff {f g : Hom (unit D p i) (unit D p i)} {η : f.fst ⟶ g.fst}
    {θ : f.snd ⟶ g.snd} : Matches f g η θ ↔
      tensorRight D (p i) (cell η) * cell g.iso.hom =
        cell f.iso.hom * tensorLeft D (p i) (cell θ) := by
  have h := (D.unit_tensor (p i)).trans (D.tensor_unit (p i)).symm
  exact matches_iff.trans (Eq.congr (congrArg (· * _) (right_eqToHom_cell h _))
    (congrArg (_ * ·) (left_eqToHom_cell h _)))

/-- The values of a morphism agree on the squares. -/
theorem matches_central {e e' : E} (a : e ⟶ e') : Matches (central p i J e) (central p i J e')
    ((J.fn i).map a) ((J.fn t).map a) :=
  matches_unit_iff.2 (by
    rw [central_iso, central_iso]
    exact (centralCore J).half_hom a (p i))

/-- The comparisons of composites with tensor products agree on the squares. -/
theorem matches_centralMul (e e' : E) : Matches ((central p i J e).comp (central p i J e'))
    (central p i J (tensorObj e e')) (mulIso J i e e').hom (mulIso J t e e').hom :=
  matches_unit_iff.2 (by
    have h := exchange (J.halfBraiding e (p i)).hom (J.halfBraiding e' (p i)).hom
    rw [central_iso, cell_iso_comp, central_iso, central_iso]
    refine ((centralCore J).half_mul e e' (p i)).trans (congrArg (· * _) ?_)
    refine h.symm.trans ?_
    exact congrArg₂ (· * ·) (DFunLike.congr_fun (left_castEnd _ _) _)
      (DFunLike.congr_fun (right_castEnd _ _) _))

/-- Renaming a square does not change the isomorphism of an endomorphism. -/
theorem cell_iso_castEnd {x y : (pathGray D p).hom i j} (h : x = y) (z : x ⟶ x) :
    cell (Hom.iso ((LinearTwoCat.castEnd h).obj z)).hom = cell (Hom.iso z).hom := by
  subst h; rfl

variable (D p i) in
/-- Both ways around the square of a unit are the point. -/
theorem unit_ends : D.tensor (unit D p i).fst (p i) = D.tensor (p i) (unit D p i).snd :=
  (D.unit_tensor (p i)).trans (D.tensor_unit (p i)).symm

/-- The isomorphism of a value tensored with a square on its right. -/
theorem cell_iso_central_right (e : E) (x : PathObj D p i j) :
    cell (Hom.right (central p i J e) x).iso.hom = cross D ((J.fn i).obj e) x.arrow *
      Cells.left x.arrow (tensorRight D x.snd (cell (J.halfBraiding e (p i)).hom)) := by
  refine (cell_iso_right _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (congrArg (fun f => Cells.right f (cross D ((J.fn i).obj e) x.arrow))
      (obj_eqToHom (D.right x.snd) (unit_ends D p i))).trans
        (right_eqToHom_of_eq (D.tensor_assoc _ _ _).symm
          (congrArg (D.tensor · x.snd) (unit_ends D p i)) _)
  · rw [central_iso]
    exact DFunLike.congr_fun (left_unit_left _ _) _

/-- The isomorphism of a value tensored with a square on its left. -/
theorem cell_iso_left_central (e : E) (x : PathObj D p i j) :
    cell (Hom.left x (central p j J e)).iso.hom =
      Cells.right x.arrow (tensorLeft D x.fst (cell (J.halfBraiding e (p j)).hom)) *
        crossInv D x.arrow ((J.fn t).obj e) := by
  refine (cell_iso_left _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · rw [central_iso]
    exact DFunLike.congr_fun (right_unit_right _ _) _
  · exact (congrArg (fun f => Cells.left f (crossInv D x.arrow ((J.fn t).obj e)))
      (obj_eqToHom (D.left x.fst) (unit_ends D p j))).trans
        (left_eqToHom_of_eq (D.tensor_assoc _ _ _).symm
          (congrArg (D.tensor x.fst) (unit_ends D p j)) _)

/-- The half-braidings of the two sides of a square agree on it. -/
theorem matches_half (e : E) (x : (pathGray D p).hom i j)
    {θ : Hom.snd (((pathGray D p).actRight x).obj (centralEnd p i J e)) ⟶
      Hom.snd (((pathGray D p).actLeft x).obj (centralEnd p j J e))}
    (hθ : cell θ = cell (J.halfBraiding e (PathObj.snd x)).hom) :
    Matches _ _ (centralHalf p J e x).hom θ := by
  have h := (centralCore J).half_natural e (arrow x)
  have h₁ := (centralCore J).half_tensor e (PathObj.fst x) (p j)
  have h₂ := (centralCore J).half_tensor e (p i) (PathObj.snd x)
  rw [h₁, h₂, map_mul, map_mul] at h
  refine matches_iff.2 ?_
  refine (congrArg₂ (· * ·) (congrArg (fun c => Cells.right (arrow x) (tensorRight D (p j) c))
    (centralHalf_fst J e x)) ((cell_iso_castEnd _ _).trans (cell_iso_left_central J e x))).trans
      (Eq.trans ?_ (congrArg₂ (· * ·) ((cell_iso_castEnd _ _).trans
        (cell_iso_central_right J e x)) (congrArg (fun c => Cells.left (arrow x)
          (tensorLeft D (p i) c)) hθ)).symm)
  exact (mul_assoc _ _ _).symm.trans (h.trans (mul_assoc _ _ _).symm)

/-- Whiskering by an endomorphism isomorphic to an identity is injective. -/
theorem eq_of_whiskerRight_eq {B : Type*} [Bicategory B] {a b : B} {f f' : a ⟶ b} {g : b ⟶ b}
    (e : 𝟙 b ≅ g) {η θ : f ⟶ f'} (h : η ▷ g = θ ▷ g) : η = θ := by
  rw [← whiskerRight_iff, ← cancel_mono (f' ◁ e.hom), ← whisker_exchange, ← whisker_exchange, h]

section Second

variable (hp : ∀ i (x y : D.hom t t), ((D.left (l := t) (p i)).map x y).IsEquivalence)

/-- The second projection preserves the comparison of units. -/
theorem second_unit (i : ι) : mapFun ((pathGraySnd hp).fn i i) (cell ((pathCore p J).unit i).hom) =
    cell (unitIso J t).hom := by
  have h := congrArg (mapFun ((pathGraySnd hp).fn i i)) ((pathCore p J).unit_left i (tensorUnit E))
  rw [map_mul, map_mul, mapFun_right, map_one] at h
  let s : 𝟙 (D.unit t) ⟶ (J.fn t).obj (tensorUnit E) := second hp ((pathCore p J).unit i).hom
  have h₁ : Cells.right ((J.fn t).obj (tensorUnit E)) (cell s) *
      cell (mulIso J t (tensorUnit E) (tensorUnit E)).hom *
        cell ((J.fn t).map (MonoidalCategoryStruct.leftUnitor (tensorUnit E)).hom) = 1 := by
    rw [← second_eq hp (matches_centralMul J (tensorUnit E) (tensorUnit E)),
      ← second_eq hp (matches_central J (MonoidalCategoryStruct.leftUnitor (tensorUnit E)).hom)]
    exact h
  let l := mulIso J t (tensorUnit E) (tensorUnit E) ≪≫
    (J.fn t).mapIso (MonoidalCategoryStruct.leftUnitor (tensorUnit E))
  have h₂ : s ▷ (J.fn t).obj (tensorUnit E) ≫ l.hom =
      (unitIso J t).hom ▷ (J.fn t).obj (tensorUnit E) ≫ l.hom := by
    refine cell_injective ?_
    have h₂ := h₁.trans ((centralCore J).unit_left t (tensorUnit E)).symm
    rw [mul_assoc, mul_assoc] at h₂
    rw [cell_comp, cell_comp, ← right_cell, ← right_cell, Iso.trans_hom, cell_comp]
    exact h₂
  exact congrArg cell (eq_of_whiskerRight_eq (unitIso J t) ((cancel_mono l.hom).1 h₂))

/-- The second projection preserves half-braidings. -/
theorem second_half (e : E) (x : (pathGray D p).hom i j) :
    mapFun ((pathGraySnd hp).fn i j) (cell (centralHalf p J e x).hom) =
      cell (J.halfBraiding e (PathObj.snd x)).hom := by
  have h : Hom.snd (((pathGray D p).actRight x).obj (centralEnd p i J e)) =
      (D.actRight (PathObj.snd x)).obj ((J.fn t).obj e) :=
    CategoryTheory.Functor.congr_obj ((pathGraySnd hp).actRight_comp_fn x) (centralEnd p i J e)
  have h' : Hom.snd (((pathGray D p).actLeft x).obj (centralEnd p j J e)) =
      (D.actLeft (PathObj.snd x)).obj ((J.fn t).obj e) :=
    CategoryTheory.Functor.congr_obj ((pathGraySnd hp).actLeft_comp_fn x) (centralEnd p j J e)
  have hθ := cell_eqToIso_trans h (J.halfBraiding e (PathObj.snd x)) h'.symm
  exact (congrArg cell (second_eq hp (matches_half J e x hθ))).trans hθ

end Second

end PathObj.Hom

end FurtherProofs.MultifusionClassification
