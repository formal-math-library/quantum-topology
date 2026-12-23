import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.GrayCat

/-!
# The ends of the equivalences in a linear Gray category

The source and the target are strict functors from the linear Gray category of equivalences in `D`
to `D`, and the constant equivalences are a common section of them.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- The source of an equivalence, as a strict functor. -/
def pathSource : LinearGrayCat.Functor (path D) D where
  obj _ _ := Path.src
  fn i j := source (D.hom i j)
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

/-- The target of an equivalence, as a strict functor. -/
def pathTarget : LinearGrayCat.Functor (path D) D where
  obj _ _ := Path.tgt
  fn i j := target (D.hom i j)
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

variable {D}

/-- The constant equivalence at a tensor product. -/
theorem constObj_tensor (a : D.hom i j) (b : D.hom j l) :
    constObj (D.tensor a b) = tensorPath D (constObj a) (constObj b) := by
  apply Path.ext_arr
  refine (congrArg arr ((congrArg₂ (· ≫ ·) ((D.right b).map_id a) ((D.left a).map_id b)).trans
    (Strict.id_comp _))).symm

/-- The constant square on a 1-morphism tensored on the left. -/
theorem constant_left (a : D.hom i j) (x y : D.hom j l) :
    HEq ((D.left a).map x y ⋙ (constant (D.hom i l)).map _ _)
      ((constant (D.hom j l)).map x y ⋙ (leftPath (constObj a)).map _ _) := by
  refine heq_functor (constObj_tensor a x) (constObj_tensor a y) HEq.rfl HEq.rfl fun f => ?_
  refine Eq.trans ?_ (sq_leftHom (constObj a) (constHom f)).symm
  refine Eq.trans ?_ (congrArg₂ hpaste (crossSqInv_id D a f) (mapSq_idNat (D.left a) f)).symm
  exact (idNat_hpaste rfl).symm

/-- The constant square on a 1-morphism tensored on the right. -/
theorem constant_right (b : D.hom j l) (x y : D.hom i j) :
    HEq ((D.right b).map x y ⋙ (constant (D.hom i l)).map _ _)
      ((constant (D.hom i j)).map x y ⋙ (rightPath (constObj b)).map _ _) := by
  refine heq_functor (constObj_tensor x b) (constObj_tensor y b) HEq.rfl HEq.rfl fun f => ?_
  refine Eq.trans ?_ (sq_rightHom (constObj b) (constHom f)).symm
  refine Eq.trans ?_ (congrArg₂ hpaste (mapSq_idNat (D.right b) f) (crossSq_id D f b)).symm
  exact (idNat_hpaste rfl).symm

/-- The constant square on a 1-morphism tensored on the left, with its ends. -/
theorem arr_constHom_left (a : D.hom i j) {x y : D.hom j l} (f : x ⟶ y) :
    arr (constHom (((D.left a).map x y).obj f)) = arr (leftHom (constObj a) (constHom f)) :=
  arr_of_heq (B := pathTwoCat (D.hom i l)) (constObj_tensor a x) (constObj_tensor a y)
    (constant_left a x y) f

/-- The constant square on a 1-morphism tensored on the right, with its ends. -/
theorem arr_constHom_right (b : D.hom j l) {x y : D.hom i j} (f : x ⟶ y) :
    arr (constHom (((D.right b).map x y).obj f)) = arr (rightHom (constObj b) (constHom f)) :=
  arr_of_heq (B := pathTwoCat (D.hom i l)) (constObj_tensor x b) (constObj_tensor y b)
    (constant_right b x y) f

variable (D)

/-- The constant equivalences, as a strict functor. -/
def pathConstant : LinearGrayCat.Functor D (path D) where
  obj _ _ := constObj
  fn i j := constant (D.hom i j)
  obj_unit _ := rfl
  obj_tensor := constObj_tensor
  fn_left := constant_left
  fn_right := constant_right
  fn_interchange {i _ l a a' b b'} p q := heq_hom
    ((congrArg arr ((constant (D.hom i l)).map_comp _ _)).trans
      (arr_comp (arr_constHom_right b p) (arr_constHom_left a' q)))
    ((congrArg arr ((constant (D.hom i l)).map_comp _ _)).trans
      (arr_comp (arr_constHom_left a q) (arr_constHom_right b' p)))
    rfl rfl

/-- The constant equivalences start where they are. -/
theorem pathConstant_pathSource :
    CategoryStruct.comp (Y := path D) (pathConstant D) (pathSource D) = 𝟙 D := rfl

/-- The constant equivalences end where they are. -/
theorem pathConstant_pathTarget :
    CategoryStruct.comp (Y := path D) (pathConstant D) (pathTarget D) = 𝟙 D := rfl

end FurtherNotions.PathGray
