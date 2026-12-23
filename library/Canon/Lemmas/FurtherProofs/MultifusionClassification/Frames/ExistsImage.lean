/-
Images of 1-morphisms between objects with frames.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ColumnHoms
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ColumnNaturality
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleKernels

/-!
# Images of 1-morphisms

Every 1-morphism between objects of a linear Gray category with frames has the same values at the
frames as a transformation of free left modules: the values at the frames are natural for the
evaluations, so they extend.

## Main results

* `exists_isImage`: every 1-morphism between objects with a name has an image.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid ModuleHom
open Cells (left right tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

/-- The interchange with an interchange. -/
theorem cross_interchange {l m : ι} {x x' : W.hom i j} (f : x ⟶ x') {a a' : W.hom j l} (p : a ⟶ a')
    {b b' : W.hom l m} (q : b ⟶ b') :
    right (((W.left x').map _ _).obj (((W.left a').map b b').obj q))
          (Cells.cross W f (((W.right b).map a a').obj p)) *
        left (((W.left x).map _ _).obj (((W.right b).map a a').obj p))
          (Cells.cross W f (((W.left a').map b b').obj q)) *
        right (((W.right (W.tensor a' b')).map x x').obj f) (tensorLeft W x (Cells.cross W p q)) =
      left (((W.right (W.tensor a b)).map x x').obj f) (tensorLeft W x' (Cells.cross W p q)) *
        right (((W.left x').map _ _).obj (((W.right b').map a a').obj p))
          (Cells.cross W f (((W.left a).map b b').obj q)) *
        left (((W.left x).map _ _).obj (((W.left a).map b b').obj q))
          (Cells.cross W f (((W.right b').map a a').obj p)) := by
  have e := Cells.cross_natural_right W f (W.interchange p q).hom
  rw [Cells.cross_comp_right, Cells.cross_comp_right] at e
  exact e.symm.trans (mul_assoc _ _ _).symm

/-- Columns do not depend on the names of the ends of the homomorphism. -/
theorem IsColumn.of_arr {q : Quiver.Total (W.hom i o)} {X Y X' Y' : (moduleFamily hA).hom i}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} (h : IsColumn θ y q p) (e : arr p = arr p') :
    IsColumn θ y q p' := by
  cases e
  exact h

variable {x x' : W.hom i j} {U V : (moduleFamily hA).Fun i j}

/-- Strict 2-functors with a name are words. -/
theorem IsNamed.isWord (hx : IsNamed θ y hA x U) : IsWord hA U := by
  cases hx with
  | one => exact .one i
  | word g r h => exact .word g _ h

/-- Every 1-morphism between objects with a name has a column at each frame. -/
theorem IsNamed.exists_isColumn (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) (f : x ⟶ x') (l : G j) :
    ∃ p : U.obj (l, D.unit 0) ⟶ V.obj (l, D.unit 0),
      IsColumn θ y (rightArr W (y j l).obj (arr f)) p := by
  obtain ⟨g, r, h₁, h₂⟩ := hx.exists_eq hy l (W.unit o)
  obtain ⟨g', r', h₁', h₂'⟩ := hx'.exists_eq hy l (W.unit o)
  have e : ((l, θ.obj 0 0 (W.unit o)) : (moduleFamily hA).hom j) = (l, D.unit 0) :=
    congrArg (Prod.mk l) (θ.obj_unit 0)
  obtain ⟨p, hp⟩ := FurtherProofs.MultifusionClassification.exists_isColumn (hy i) h₁ h₁'
    (((W.right (W.tensor (y j l).obj (W.unit o))).map x x').obj f)
  refine ⟨castArr (B := modules (hA i)) p (h₂.symm.trans (congrArg U.obj e))
    (h₂'.symm.trans (congrArg V.obj e)), ?_⟩
  have h := hp.of_arr (hA := hA) (arr_castArr (B := modules (hA i)) p
    (h₂.symm.trans (congrArg U.obj e)) (h₂'.symm.trans (congrArg V.obj e))).symm
  exact Eq.mp (congrArg (fun s => IsColumn θ y (rightArr W s (arr f)) _) (W.tensor_unit _)) h

/-- Columns of isomorphic 1-morphisms between multiples of frames are isomorphic. -/
theorem IsColumn.exists_iso_of_eq (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) {g h : G i}
    {r s : W.hom o o} {X Y : (moduleFamily hA).hom i} (hX : X = (g, θ.obj 0 0 r))
    (hY : Y = (h, θ.obj 0 0 s)) {a b : W.hom i o} (ha : a = W.tensor (y i g).obj r)
    (hb : b = W.tensor (y i h).obj s) {q q' : a ⟶ b} {p p' : X ⟶ Y} (hp : IsColumn θ y (arr q) p)
    (hp' : IsColumn θ y (arr q') p') (η : q ≅ q') : ∃ κ : p ≅ p', ∀ l : G i,
      Cells.cell (component κ.hom l) =
        mapFun (θ.fn 0 0) (tensorLeft W (y i l).dual (Cells.cell η.hom)) := by
  subst hX hY
  exact hp.exists_iso (hy i) ha hb hp' η

variable {f : x ⟶ x'} {b : ∀ l : G j, U.obj (l, D.unit 0) ⟶ V.obj (l, D.unit 0)}
  (hb : ∀ l, IsColumn θ y (rightArr W (y j l).obj (arr f)) (b l))

include hb

/-- The products of columns with objects on the right. -/
theorem isColumn_multiple (m : G j) (r : W.hom o o) :
    IsColumn θ y (rightArr W (W.tensor (y j m).obj r) (arr f)) (multiple b (m, θ.obj 0 0 r)) := by
  rw [← rightArr_rightArr]
  exact ((hb m).act r).of_arr (hA := hA) (arr_multiple b (m, θ.obj 0 0 r)).symm

/-- Columns are natural for the evaluations. -/
theorem exists_evaluation_iso (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) (l m : G j) :
    ∃ ρ : multiple b (m, (A j).value (l, D.unit 0) m) ≫
        V.arrow (evaluation (hA j) (l, D.unit 0) m) ≅
      U.arrow (evaluation (hA j) (l, D.unit 0) m) ≫ b l, ∀ g : G i,
        Cells.cell (component ρ.hom g) = mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual
          (Cells.cross W f (rightArr W (y j l).obj (y j m).ev).hom)) := by
  have ev := isColumn_evaluation (hA := hA) hy l m
  have h₁ : IsColumn θ y (rightArr W (W.tensor (y j m).ev.left (y j l).obj) (arr f))
      (multiple b (m, (A j).value (l, D.unit 0) m)) := by
    rw [value_one_of_frames hy, Frame.tensor_ev_left]
    exact isColumn_multiple hb m _
  have h₂ : IsColumn θ y (rightArr W (W.tensor (y j m).ev.right (y j l).obj) (arr f)) (b l) := by
    rw [Frame.tensor_ev_right]
    exact hb l
  obtain ⟨g, r, e₁, e₂⟩ := hx.exists_eq hy m (W.tensor (y j m).dual (y j l).obj)
  obtain ⟨g', r', e₁', e₂'⟩ := hx'.exists_eq hy l (W.unit o)
  exact IsColumn.exists_iso_of_eq hy
    ((congrArg (fun s => U.obj (m, s)) (value_one_of_frames hy l m)).trans e₂)
    ((congrArg (fun s => V.obj (l, s)) (θ.obj_unit 0).symm).trans e₂')
    ((congrArg (W.tensor x) ((y j m).tensor_ev_left _)).trans e₁)
    ((congrArg (W.tensor x') (((y j m).tensor_ev_right _).trans (W.tensor_unit _).symm)).trans e₁')
    (IsColumn.comp (hy i) h₁ (ev.map hy hx')) (IsColumn.comp (hy i) (ev.map hy hx) h₂)
    (W.interchange f (rightArr W (y j l).obj (y j m).ev).hom)

variable {ρ : ∀ l m : G j, multiple b (m, (A j).value (l, D.unit 0) m) ≫
      V.arrow (evaluation (hA j) (l, D.unit 0) m) ≅
    U.arrow (evaluation (hA j) (l, D.unit 0) m) ≫ b l}

/-- The naturalities of columns for the evaluations are compatible. -/
theorem isAssociative_column (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V)
    (hρ : ∀ l m g, Cells.cell (component (ρ l m).hom g) = mapFun (frameFun θ (y i) g)
      (Cells.cross W f (rightArr W (y j l).obj (y j m).ev).hom)) : IsAssociative b ρ := by
  intro l m n g
  have e := congrArg (mapFun (frameFun θ (y i) g))
    (cross_interchange f (y j n).ev.hom (rightArr W (y j l).obj (y j m).ev).hom)
  simp only [map_mul] at e
  have ev := isColumn_evaluation (hA := hA) hy l m
  have hT : W.tensor (y j m).ev.right (y j l).obj = (y j l).obj := (y j m).tensor_ev_right _
  have hΦ (q : Quiver.Total (W.hom j o)) : mapFun (θ.fn 0 0) (tensorLeft W (y i g).dual
      (Cells.cross W f q.hom)) = mapFun (frameFun θ (y i) g) (Cells.cross W f q.hom) := rfl
  have h₂ : IsColumn θ y (rightArr W (W.tensor (y j m).ev.left (y j l).obj) (y j n).ev)
      (evaluation (hA j) (m, (A j).value (l, D.unit 0) m) n) := by
    rw [value_one_of_frames hy, Frame.tensor_ev_left]
    exact isColumn_evaluation_tensor hy m n _
  have h₄ : IsColumn θ y (rightArr W (W.tensor (y j n).ev.left
      (W.tensor (y j m).ev.left (y j l).obj)) (arr f))
        (multiple b (n, (A j).value (m, (A j).value (l, D.unit 0) m) n)) := by
    rw [value_one_of_frames hy, value_frames (hy j), Frame.tensor_ev_left, Frame.tensor_ev_left]
    exact isColumn_multiple hb n _
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (right_eq_mapFun _ ?_ ?_) (left_eq_mapFun _ ?_ ?_))
    (right_eq_mapFun _ ?_ ?_)).trans (e.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (left_eq_mapFun _ ?_ ?_) (right_eq_mapFun _ ?_ ?_)) (left_eq_mapFun _ ?_ ?_)).symm)
  · exact ((ev.map hy hx').arr_app g).trans (congrArg (fun q => mapArr (frameFun θ (y i) g)
      (leftArr W x' q)) ((y j n).leftArr_ev_right _).symm)
  · refine (congrArg₂ (fun s z => tensorRight D s z) (value_one_of_frames hy l m)
      ((hρ m n g).trans (hΦ _).symm)).trans ((Cells.mapFun_tensorRight θ (i := 0) (j := 0)
        (l := 0) _ _).symm.trans ((congrArg (mapFun (θ.fn 0 0)) ?_).trans
          (hΦ (rightArr W (W.tensor (y j m).ev.left (y j l).obj) (y j n).ev))))
    refine (Cells.tensorLeft_tensorRight W _ _ _).symm.trans (congrArg (tensorLeft W _) ?_)
    have h : rightArr W (W.tensor (y j m).dual (y j l).obj) (rightArr W (y j m).obj (y j n).ev) =
        rightArr W (W.tensor (y j m).ev.left (y j l).obj) (y j n).ev :=
      (rightArr_rightArr W _ _ _).trans
        (congrArg (rightArr W · (y j n).ev) ((y j m).tensor_ev_left _).symm)
    exact (Cells.tensorRight_cross W _ f _).trans (congrArg
      (fun q : Quiver.Total (W.hom j o) => Cells.cross W f q.hom) h)
  · exact (h₂.map hy hx).arr_app g
  · exact (hρ l m g).trans (congrArg (fun q : Quiver.Total (W.hom j o) =>
      mapFun (frameFun θ (y i) g) (Cells.cross W f q.hom)) ((y j n).leftArr_ev_right _).symm)
  · exact ((hb l).arr_app g).trans (congrArg (fun s => mapArr (frameFun θ (y i) g)
      (rightArr W s (arr f))) (((y j n).tensor_ev_right _).trans hT).symm)
  · exact hx.cell_map hy (κ := (evalSwap (hA j) (evaluation (hA j) (l, D.unit 0) m) n).hom)
      (fun m' => ev.cell_nat m' n) g
  · exact h₄.arr_app g
  · exact hx'.cell_map hy (κ := (evalSwap (hA j) (evaluation (hA j) (l, D.unit 0) m) n).hom)
      (fun m' => ev.cell_nat m' n) g
  · exact (((isColumn_evaluation (hA := hA) hy l n).map hy hx').arr_app g).trans (congrArg
      (fun s => mapArr (frameFun θ (y i) g) (leftArr W x' (rightArr W s (y j n).ev))) hT.symm)
  · refine (cross_of_arr_left ((hb n).arr_app g) _).trans ((cross_of_arr _ (ev.arr_app n)).trans
      ((Cells.mapFun_cross θ (i := 0) (j := 0) (l := 0) _ _).symm.trans
        ((congrArg (mapFun (θ.fn 0 0)) ?_).trans
          (hΦ (leftArr W (y j n).ev.left (rightArr W (y j l).obj (y j m).ev))))))
    refine (Cells.tensorLeft_cross W _ _ _).symm.trans (congrArg (tensorLeft W _) ?_)
    exact (Cells.cross_middle W _ f _).trans (congrArg
      (fun q : Quiver.Total (W.hom j o) => Cells.cross W f q.hom)
        ((y j n).leftArr_ev_left (rightArr W (y j l).obj (y j m).ev)).symm)
  · refine (((isColumn_freeHom_of_arr (hy j) n (ev.arr_app n)).map hy hx).arr_app g).trans ?_
    exact congrArg (fun q => mapArr (frameFun θ (y i) g) (leftArr W x q))
      ((y j n).leftArr_ev_left _).symm
  · exact (hρ l n g).trans (congrArg (fun s => mapFun (frameFun θ (y i) g)
      (Cells.cross W f (rightArr W s (y j n).ev).hom)) hT.symm)

omit hb in
/-- **Every 1-morphism has an image.** -/
theorem exists_isImage (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hx : IsNamed θ y hA x U) (hx' : IsNamed θ y hA x' V) (f : x ⟶ x') :
    ∃ T : ActedFamily.Trans U V, IsImage θ y f T := by
  choose b hb using hx.exists_isColumn hy hx' f
  choose ρ hρ using exists_evaluation_iso hb hy hx hx'
  obtain ⟨T, hT, hT'⟩ := exists_trans hx.isWord hx'.isWord (isAssociative_column hb hy hx hx' hρ)
  refine ⟨T, fun l => ?_, fun l m g => ?_⟩
  · rw [hT]
    exact hb l
  · exact (congrArg (mapFun (valueFun (hA i) g)) (hT' l m)).trans (hρ l m g)

end FurtherProofs.MultifusionClassification
