/-
The projections of the linear Gray category of squares are natural.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Map
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Second

/-!
# The squares between points as a functor

## Main definitions

* `pathGrayFst`: the strict functor that forgets squares.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open GrayCategories (functor_ext cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {p' : ∀ i, D'.hom i t} {p'' : ∀ i, D''.hom i t} {i j l m : ι}

/-- The strict functor that forgets squares. -/
def pathGrayFst : pathGray D p ⟶ D where
  obj _ _ := PathObj.fst
  fn _ _ := fstFun
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

/-- The value of a square under an identity. -/
theorem PathObj.map_id (x : PathObj D p i j) : PathObj.map (𝟙 D) (fun _ => rfl) x = x :=
  ext_word rfl rfl (word_map _ _ _)

/-- The strict functor of squares of an identity. -/
theorem pathGrayMap_id : pathGrayMap (𝟙 D) (fun i => (rfl : p i = p i)) = 𝟙 (pathGray D p) := by
  have h {i j} {x y : PathObj D p i j} (f : Hom x y) : Hom.map (𝟙 D) (fun _ => rfl) f ≍ f :=
    Hom.heq (map_id x) (map_id y) HEq.rfl HEq.rfl ((Hom.cell_iso_map _ _ _).trans rfl)
  exact functor_ext fun {i j x y f g} α => cell_eq_iff.2 ⟨map_id x, map_id y, h f, h g,
    cell_ext (map_id x) (map_id y) (h f) (h g) rfl⟩

section Comp

variable (Φ : D ⟶ D') (Ψ : D' ⟶ D'') (h : ∀ i, Φ.obj i t (p i) = p' i)
  (h' : ∀ i, Ψ.obj i t (p' i) = p'' i) (h'' : ∀ i, (Φ ≫ Ψ).obj i t (p i) = p'' i)

/-- The value of a square under a composite. -/
theorem PathObj.map_comp (x : PathObj D p i j) :
    PathObj.map (Φ ≫ Ψ) h'' x = PathObj.map Ψ h' (PathObj.map Φ h x) :=
  ext_word rfl rfl (by
    rw [word_map, word_map]
    simp only [PathObj.map, LinearTwoFun.map_comp, obj_eqToHom, UniversalMonoid.word_comp,
      UniversalMonoid.word_eqToHom, one_mul, mul_one]
    rfl)

/-- The strict functor of squares of a composite. -/
theorem pathGrayMap_comp : pathGrayMap (Φ ≫ Ψ) h'' = pathGrayMap Φ h ≫ pathGrayMap Ψ h' := by
  have e {i j} {x y : PathObj D p i j} (f : Hom x y) :
      Hom.map (Φ ≫ Ψ) h'' f ≍ Hom.map Ψ h' (Hom.map Φ h f) :=
    Hom.heq (map_comp Φ Ψ h h' h'' x) (map_comp Φ Ψ h h' h'' y) HEq.rfl HEq.rfl (by
      rw [Hom.cell_iso_map, Hom.cell_iso_map, Hom.cell_iso_map]
      rfl)
  exact functor_ext fun {i j x y f g} α => cell_eq_iff.2 ⟨map_comp Φ Ψ h h' h'' x,
    map_comp Φ Ψ h h' h'' y, e f, e g, cell_ext (map_comp Φ Ψ h h' h'' x)
      (map_comp Φ Ψ h h' h'' y) (e f) (e g) rfl⟩

end Comp

/-- Strict functors preserve pairs of 2-morphisms that agree on a square. -/
theorem PathObj.Hom.Matches.map (Φ : D ⟶ D') (h : ∀ i, Φ.obj i t (p i) = p' i)
    {x y : PathObj D p i j} {f g : Hom x y} {η : f.fst ⟶ g.fst} {θ : f.snd ⟶ g.snd}
    (h₁ : Matches f g η θ) : Matches (Hom.map Φ h f) (Hom.map Φ h g)
      (((Φ.fn i j).map _ _).map η) (((Φ.fn t t).map _ _).map θ) := by
  have h₂ := congrArg (Cells.mapFun (Φ.fn i t)) (matches_iff.1 h₁)
  rw [map_mul, map_mul, mapFun_cell _ η, mapFun_right, mapFun_cell _ θ, mapFun_left,
    ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, mapFun_tensorRight,
    mapFun_tensorLeft, h, h] at h₂
  refine matches_iff.2 ?_
  rw [cell_iso_map, cell_iso_map]
  refine Eq.trans (congrArg (· * _) (DFunLike.congr_fun ?_ _)) (h₂.trans
    (congrArg (_ * ·) (DFunLike.congr_fun ?_ _)))
  · exact (right_eqToHom_comp _ _).trans (right_comp_eqToHom _ _)
  · exact ((left_eqToHom_comp _ _).trans (left_comp_eqToHom _ _)).symm

/-- The second projection is natural. -/
theorem pathGrayMap_snd (Φ : D ⟶ D') (h : ∀ i, Φ.obj i t (p i) = p' i)
    (hp : ∀ i (x y : D.hom t t), ((D.left (l := t) (p i)).map x y).IsEquivalence)
    (hp' : ∀ i (x y : D'.hom t t), ((D'.left (l := t) (p' i)).map x y).IsEquivalence) :
    pathGrayMap Φ h ≫ pathGraySnd hp' =
      pathGraySnd hp ≫ (LinearGrayCat.reindexFunctor fun _ => t).map Φ :=
  functor_ext fun α => congrArg GrayCategories.cell
    (Hom.second_eq hp' ((Hom.matches_second hp α).map Φ h))

end FurtherProofs.MultifusionClassification
