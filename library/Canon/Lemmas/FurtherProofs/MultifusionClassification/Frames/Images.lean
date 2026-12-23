/-
1-morphisms of a linear Gray category and transformations with the same values at frames.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ColumnNaturality

/-!
# 1-morphisms with the same values at frames

The objects of a linear Gray category `W` have frames over one of them, and a strict functor sends
these to some algebroids.  A 1-morphism of `W` and a transformation of free left modules over the
algebroids with the same values at the frames are called images of each other.  Identities,
composites and products with objects of images are images.

## Main results

* `IsImage.isColumn_of_eq`, `IsImage.cell_nat_of_isColumn`: all values of an image.
* `isImage_id`, `IsImage.comp`: identities and composites.
* `IsImage.under`, `IsImage.after`: products with objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid
open Cells (left right tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

/-- Objects with a common name send a frame to a multiple of a frame. -/
theorem IsNamed.exists_eq_one (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {x : W.hom i j}
    {U : (moduleFamily hA).Fun i j} (h : IsNamed θ y hA x U) (l : G j) :
    ∃ (g : G i) (r : W.hom o o), W.tensor x (y j l).obj = W.tensor (y i g).obj r ∧
      U.obj (l, D.unit 0) = (g, θ.obj 0 0 r) := by
  obtain ⟨g, r, h₁, h₂⟩ := h.exists_eq hy l (W.unit o)
  refine ⟨g, r, (congrArg (W.tensor x) (W.tensor_unit _)).symm.trans h₁, Eq.trans ?_ h₂⟩
  exact congrArg (fun s => U.obj (l, s)) (θ.obj_unit 0).symm

variable {x x' x'' : W.hom i j} {U V V' : (moduleFamily hA).Fun i j}

/-- The naturality at all columns, with given ends. -/
theorem IsImage.cell_nat_of_isColumn (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) {f : x ⟶ x'}
    {T : ActedFamily.Trans U V} (h : IsImage θ y f T) {X X' : (moduleFamily hA).hom j} {l l' : G j}
    {r r' : W.hom o o} (hX : X = (l, θ.obj 0 0 r)) (hX' : X' = (l', θ.obj 0 0 r'))
    {q : Quiver.Total (W.hom j o)} (hq : q.left = W.tensor (y j l).obj r)
    (hq' : q.right = W.tensor (y j l').obj r') {p : X ⟶ X'} (hp : IsColumn θ y q p) (g : G i) :
    Cells.cell (ModuleHom.component (T.nat p).hom g) =
      mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual (Cells.cross W f q.hom)) := by
  obtain ⟨a, b, q⟩ := q
  cases hq
  cases hq'
  exact h.cell_nat_column hy hx hx' hX hX' hp g

/-- The image of an identity. -/
theorem isImage_id (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (hx : IsNamed θ y hA x U) :
    IsImage θ y (𝟙 x) (ActedFamily.Trans.id U) where
  isColumn l := by
    obtain ⟨g, r, h₁, h₂⟩ := hx.exists_eq_one hy l
    have h := isColumn_id (hy i) g r
    rw [← h₁] at h
    change IsColumn θ y (rightArr W _ (idArr x)) _
    rw [rightArr_id]
    exact h.congr h₂.symm h₂.symm (by rw [← h₂]; rfl)
  cell_nat l m g := by
    rw [Cells.cross_id_left, map_one]
    exact (congrArg (mapFun (valueFun (hA i) g)) (ActedFamily.Trans.cell_id_nat (U := U)
      (evaluation (hA j) (l, D.unit 0) m))).trans ((map_one _).trans (map_one _).symm)

/-- The image of a composite. -/
theorem IsImage.comp (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {f : x ⟶ x'} {f' : x' ⟶ x''}
    {T : ActedFamily.Trans U V} {T' : ActedFamily.Trans V V'} (h : IsImage θ y f T)
    (h' : IsImage θ y f' T') : IsImage θ y (f ≫ f') (T.comp T') where
  isColumn l := by
    have h₁ := (h.isColumn l).comp (hy i) (h'.isColumn l)
    rwa [← (W.right (y j l).obj).map_comp] at h₁
  cell_nat l m g := by
    rw [Cells.cross_comp_left, map_mul]
    refine (congrArg (mapFun (valueFun (hA i) g)) (T.cell_compNat T'
      (evaluation (hA j) (l, D.unit 0) m))).trans ((map_mul _ _ _).trans (Eq.trans ?_
        (map_mul _ _ _).symm))
    refine congrArg₂ (· * ·) ((Cells.mapFun_left (valueFun (hA i) g) _ _).trans
      ((congrArg (left _) (h'.cell_nat l m g)).trans ?_))
      ((Cells.mapFun_right (valueFun (hA i) g) _ _).trans
        ((congrArg (right _) (h.cell_nat l m g)).trans ?_))
    · rw [Cells.cross, Cells.mapFun_left]
      refine Eq.trans (DFunLike.congr_fun (ModuleHom.left_of_arr ?_) _)
        (Cells.mapFun_left (θ.fn 0 0) _ _).symm
      refine ((h.isColumn_of_eq (congrArg (Prod.mk m)
        (value_one_of_frames hy l m))).arr_app g).trans ?_
      rw [← (y j m).tensor_ev_left]
      rfl
    · rw [Cells.cross, Cells.mapFun_right]
      refine Eq.trans (DFunLike.congr_fun (ModuleHom.right_of_arr ?_) _)
        (Cells.mapFun_right (θ.fn 0 0) _ _).symm
      exact ((h'.isColumn l).arr_app g).trans (congrArg (fun a => mapArr (θ.fn 0 0)
        (leftArr W (y i g).dual (rightArr W a (arr f'))))
          ((y j m).tensor_ev_right (y j l).obj).symm)

/-- The image of the product with an object on the left. -/
theorem IsImage.under (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {l : ι} {x : W.hom i j}
    {U : (moduleFamily hA).Fun i j} (hx : IsNamed θ y hA x U) {x' x'' : W.hom j l}
    {V V' : (moduleFamily hA).Fun j l} {f : x' ⟶ x''} {T : ActedFamily.Trans V V'}
    (h : IsImage θ y f T) :
    IsImage θ y (((W.left x).map x' x'').obj f) (ActedFamily.Trans.under U T) where
  isColumn m := by
    have h₁ := (h.isColumn m).map hy hx
    rwa [leftArr_rightArr] at h₁
  cell_nat m m' g := by
    refine (congrArg (mapFun (valueFun (hA i) g)) (ActedFamily.Trans.cell_underNat U T
      (evaluation (hA l) (m, D.unit 0) m'))).trans ?_
    rw [← Cells.tensorLeft_cross]
    exact hx.cell_map hy (h.cell_nat m m') g

/-- The image of the product with an object on the right. -/
theorem IsImage.after (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {l : ι} {x : W.hom j l}
    {U : (moduleFamily hA).Fun j l} (hx : IsNamed θ y hA x U) {x' x'' : W.hom i j}
    {V V' : (moduleFamily hA).Fun i j} (hx' : IsNamed θ y hA x' V) (hx'' : IsNamed θ y hA x'' V')
    {f : x' ⟶ x''} {T : ActedFamily.Trans V V'} (h : IsImage θ y f T) :
    IsImage θ y (((W.right x).map x' x'').obj f) (ActedFamily.Trans.after T U) where
  isColumn m := by
    obtain ⟨g, r, h₁, h₂⟩ := hx.exists_eq_one hy m
    have h₃ := h.isColumn_of_eq h₂
    rwa [← h₁, ← rightArr_rightArr] at h₃
  cell_nat m m' g := by
    obtain ⟨g₁, r₁, h₁, h₁'⟩ := hx.exists_eq hy m' (W.tensor (y l m').dual (y l m).obj)
    obtain ⟨g₂, r₂, h₂, h₂'⟩ := hx.exists_eq_one hy m
    rw [Cells.cross_middle]
    exact h.cell_nat_of_isColumn hy hx' hx''
      ((congrArg (fun s => U.obj (m', s)) (value_one_of_frames hy m m')).trans h₁') h₂'
      ((congrArg (W.tensor x) ((y l m').tensor_ev_left _)).trans h₁)
      ((congrArg (W.tensor x) ((y l m').tensor_ev_right _)).trans h₂)
      ((isColumn_evaluation hy m m').map hy hx) g

end FurtherProofs.MultifusionClassification
