/-
Columns of 1-morphisms between multiples of frames.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FrameWords
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Names

/-!
# Columns of 1-morphisms between multiples of frames

Every 1-morphism between multiples of frames gives a homomorphism of free left modules over the
algebroid of the frames, with the products with the duals of the frames as values.

## Main definitions

* `columnHom hB q`: the homomorphism of the 1-morphism `q`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid ModuleHom
open Cells (left right tensorLeft tensorRight mapFun)

section

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  {a b c : B} {a' b' : C} {x : Cells C}

/-- Whiskering with the image of a 1-morphism on the left. -/
theorem left_eq_mapFun {f : a ⟶ b} {g g' : b ⟶ c} {η : g ⟶ g'} {f' : a' ⟶ b'}
    (h : arr f' = mapArr Φ (arr f)) (hx : x = mapFun Φ (Cells.cell η)) :
    left f' x = mapFun Φ (left f (Cells.cell η)) := by
  rw [left_of_arr h, hx, mapFun_left_of_eq Φ rfl]

/-- Whiskering with the image of a 1-morphism on the right. -/
theorem right_eq_mapFun {f : b ⟶ c} {g g' : a ⟶ b} {η : g ⟶ g'} {f' : a' ⟶ b'}
    (h : arr f' = mapArr Φ (arr f)) (hx : x = mapFun Φ (Cells.cell η)) :
    right f' x = mapFun Φ (right f (Cells.cell η)) := by
  rw [right_of_arr h, hx, mapFun_right_of_eq Φ rfl]

end

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o i : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D}

section

variable {G : Type u} {y : G → Frame W i o} {B : Algebroid D G} (hB : B = (ofFrames W o y).map θ)

include hB

variable {l l' : G} {r r' : W.hom o o} (q : W.tensor (y l).obj r ⟶ W.tensor (y l').obj r')

/-- The values of the homomorphism of a 1-morphism. -/
def columnApp (g : G) : B.value (l, θ.obj 0 0 r) g ⟶ B.value (l', θ.obj 0 0 r') g :=
  castArr (((frameFun θ y g).map _ _).obj q) (value_frames hB l r g).symm
    (value_frames hB l' r' g).symm

/-- The values of the homomorphism of a 1-morphism, with their ends. -/
theorem arr_columnApp (g : G) :
    arr (columnApp hB q g) = mapArr (frameFun θ y g) (arr q) := arr_castArr _ _ _

/-- The commutation of the homomorphism of a 1-morphism with the actions. -/
def columnNat (g h : G) : B.action (l, θ.obj 0 0 r) g h ≫ columnApp hB q g ≅
    ((D.left (B.obj g h)).map _ _).obj (columnApp hB q h) ≫ B.action (l', θ.obj 0 0 r') g h :=
  castIso (((frameFun θ y g).map _ _).mapIso (W.interchange (y h).ev.hom q))
    ((congrArg arr ((frameFun θ y g).map_comp _ _)).trans ((arr_comp_eq _ _).trans
      ((congrArg₂ hcomp (arr_action_frames hB l r g h).symm ((congrArg (mapArr (frameFun θ y g))
        ((y h).leftArr_ev_right (arr q))).trans (arr_columnApp hB q g).symm)).trans
          (arr_comp_eq _ _).symm)))
    ((congrArg arr ((frameFun θ y g).map_comp _ _)).trans ((arr_comp_eq _ _).trans
      ((congrArg₂ hcomp ((congrArg (mapArr (frameFun θ y g)) ((y h).leftArr_ev_left (arr q))).trans
        ((leftArr_frames hB g h (arr q)).symm.trans
          (congrArg (leftArr D (B.obj g h)) (arr_columnApp hB q h).symm)))
            (arr_action_frames hB l' r' g h).symm).trans (arr_comp_eq _ _).symm)))

/-- The commutation of the homomorphism of a 1-morphism with the actions, in words. -/
theorem cell_columnNat (g h : G) : Cells.cell (columnNat hB q g h).hom =
    mapFun (frameFun θ y g) (Cells.cross W (y h).ev.hom q) :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- The homomorphism of free left modules of a 1-morphism. -/
def columnHom : B.ModuleHom (l, θ.obj 0 0 r) (l', θ.obj 0 0 r') where
  app := columnApp hB q
  nat := columnNat hB q
  nat_mul g h m := by
    have e := congrArg (mapFun (frameFun θ y g)) (Cells.cross_natural_right W (y h).ev.hom
      (W.interchange (y m).ev.hom q).hom)
    rw [Cells.cross_comp_right, Cells.cross_comp_right] at e
    simp only [map_mul, mul_assoc] at e
    refine (congrArg₂ (· * ·) (left_eq_mapFun _ ?_ ?_) (congrArg₂ (· * ·) (right_eq_mapFun _ ?_ ?_)
      (left_eq_mapFun _ ?_ ?_))).trans (e.trans (congrArg₂ (· * ·) (right_eq_mapFun _ ?_ ?_)
        (congrArg₂ (· * ·) (left_eq_mapFun _ ?_ ?_) (right_eq_mapFun _ ?_ ?_))).symm)
    · refine (B.arr_action (m, B.value (l, θ.obj 0 0 r) m) g h).symm.trans
        ((congrArg (fun s => arr (B.action (m, s) g h)) (value_frames hB l r m)).trans
          ((arr_action_frames hB m _ g h).trans (congrArg
            (fun x => mapArr (frameFun θ y g) (rightArr W x (y h).ev)) ?_)))
      exact (W.tensor_assoc _ _ _).symm.trans (congrArg (W.tensor · _) (y m).isEvaluation.left.symm)
    · exact (cell_columnNat hB q g m).trans (congrArg (mapFun _) ((y h).tensorLeft_ev_right _).symm)
    · exact (arr_action_frames hB l' r' g m).trans
        (congrArg (mapArr _) ((y h).leftArr_ev_right _).symm)
    · exact (cross_frames hB g h m (arr_columnApp hB q m)).trans
        (congrArg (fun p : Quiver.Total (W.hom i o) => mapFun (frameFun θ y g)
          (Cells.cross W (y h).ev.hom p.hom)) ((y m).leftArr_ev_left (arr q)).symm)
    · change leftArr D (B.obj g h) (leftArr D (B.obj h m) (arr (columnApp hB q m))) =
        mapArr (frameFun θ y g) (leftArr W (y h).ev.left (leftArr W (y m).ev.left (arr q)))
      rw [arr_columnApp, leftArr_frames hB, leftArr_frames hB, (y h).leftArr_ev_left,
        (y m).leftArr_ev_left]
    · exact associator_frames hB l' r' g h m
    · exact (arr_columnApp hB q g).trans (congrArg (mapArr _)
        (((y h).leftArr_ev_right _).trans ((y m).leftArr_ev_right (arr q))).symm)
    · exact associator_frames hB l r g h m
    · exact (congrArg (leftArr D (B.obj g h)) (arr_action_frames hB l r h m)).trans
        ((leftArr_frames hB g h _).trans (congrArg (mapArr _) ((y h).leftArr_ev_left _).symm))
    · exact (cell_columnNat hB q g h).trans (congrArg (fun p : Quiver.Total (W.hom i o) =>
        mapFun (frameFun θ y g) (Cells.cross W (y h).ev.hom p.hom))
          ((y m).leftArr_ev_right (arr q)).symm)
    · refine (arr_action_frames hB l' r' g h).trans (congrArg
        (fun x => mapArr (frameFun θ y g) (rightArr W x (y h).ev)) ?_)
      exact (W.unit_tensor _).symm.trans (congrArg (W.tensor · _) (y m).isEvaluation.right.symm)
    · exact (congrArg (tensorLeft D (B.obj g h)) (cell_columnNat hB q h m)).trans
        ((tensorLeft_frames hB g h _).trans (congrArg (mapFun _) ((y h).tensorLeft_ev_left _).symm))

end

variable {G : ι → Type u} {y : ∀ i, G i → Frame W i o} {B : Algebroid D (G i)} {g h : G i}
  {r s : W.hom o o} {x x' : W.hom i o}

/-- Every 1-morphism between multiples of frames has a column. -/
theorem exists_isColumn (hy : B = (ofFrames W o (y i)).map θ) (hx : x = W.tensor (y i g).obj r)
    (hx' : x' = W.tensor (y i h).obj s) (q : x ⟶ x') :
    ∃ p : B.ModuleHom (g, θ.obj 0 0 r) (h, θ.obj 0 0 s), IsColumn θ y (arr q) p := by
  subst hx hx'
  exact ⟨columnHom hy q, arr_columnApp hy q, fun l m => (cell_columnNat hy q l m).trans
    (mapFun_frameFun θ (y i) l _)⟩

/-- 2-morphisms between multiples of frames have columns. -/
theorem IsColumn.exists_hom (hy : B = (ofFrames W o (y i)).map θ)
    (hx : x = W.tensor (y i g).obj r) (hx' : x' = W.tensor (y i h).obj s) {q q' : x ⟶ x'}
    {p p' : B.ModuleHom (g, θ.obj 0 0 r) (h, θ.obj 0 0 s)} (hp : IsColumn θ y (arr q) p)
    (hp' : IsColumn θ y (arr q') p') (η : q ⟶ q') : ∃ κ : p ⟶ p', ∀ l : G i,
      Cells.cell (component κ l) =
        mapFun (θ.fn 0 0) (tensorLeft W (y i l).dual (Cells.cell η)) := by
  subst hx hx'
  let c (l : G i) : p.app l ⟶ p'.app l :=
    castCell (((frameFun θ (y i) l).map _ _).map η) (hp.arr_app l).symm (hp'.arr_app l).symm
  have hc (l : G i) : Cells.cell (c l) = mapFun (frameFun θ (y i) l) (Cells.cell η) :=
    cell_of_cell (cell_castCell _ _ _)
  refine ⟨⟨c, mem_maps fun l m => ?_⟩, fun l => (hc l).trans (mapFun_frameFun θ (y i) l _)⟩
  have e := congrArg (mapFun (frameFun θ (y i) l)) (Cells.cross_natural_right W (y i m).ev.hom η)
  rw [map_mul, map_mul] at e
  rw [hc, hc]
  refine (congrArg₂ (· * ·) (left_eq_mapFun _ (arr_action_frames hy g r l m) (congrArg (mapFun _)
    ((y i m).tensorLeft_ev_right _).symm)) ?_).trans (e.trans (congrArg₂ (· * ·) ?_
      (right_eq_mapFun _ (arr_action_frames hy h s l m) ?_)).symm)
  · exact (hp'.cell_nat l m).trans (mapFun_frameFun θ (y i) l _).symm
  · exact (hp.cell_nat l m).trans (mapFun_frameFun θ (y i) l _).symm
  · exact (tensorLeft_frames hy l m _).trans
      (congrArg (mapFun _) ((y i m).tensorLeft_ev_left _).symm)

/-- Isomorphic 1-morphisms between multiples of frames have isomorphic columns. -/
theorem IsColumn.exists_iso (hy : B = (ofFrames W o (y i)).map θ)
    (hx : x = W.tensor (y i g).obj r) (hx' : x' = W.tensor (y i h).obj s) {q q' : x ⟶ x'}
    {p p' : B.ModuleHom (g, θ.obj 0 0 r) (h, θ.obj 0 0 s)} (hp : IsColumn θ y (arr q) p)
    (hp' : IsColumn θ y (arr q') p') (η : q ≅ q') : ∃ κ : p ≅ p', ∀ l : G i,
      Cells.cell (ModuleHom.component κ.hom l) =
        mapFun (θ.fn 0 0) (tensorLeft W (y i l).dual (Cells.cell η.hom)) := by
  obtain ⟨κ, hκ⟩ := hp.exists_hom hy hx hx' hp' η.hom
  obtain ⟨κ', hκ'⟩ := hp'.exists_hom hy hx hx' hp η.inv
  have e {q q' : x ⟶ x'} {α : q ⟶ q'} {β : q' ⟶ q} (h : α ≫ β = 𝟙 q) (l : G i) : mapFun
      (frameFun θ (y i) l) (Cells.cell α) * mapFun (frameFun θ (y i) l) (Cells.cell β) = 1 := by
    rw [← map_mul, ← Cells.cell_comp, h, Cells.cell_id, map_one]
  refine ⟨⟨κ, κ', maps_ext fun l => ?_, maps_ext fun l => ?_⟩, hκ⟩
  · exact (Cells.cell_comp _ _).trans ((congrArg₂ (· * ·) (hκ l) (hκ' l)).trans
      ((e η.hom_inv_id l).trans (Cells.cell_id _).symm))
  · exact (Cells.cell_comp _ _).trans ((congrArg₂ (· * ·) (hκ' l) (hκ l)).trans
      ((e η.inv_hom_id l).trans (Cells.cell_id _).symm))

end FurtherProofs.MultifusionClassification
