import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells

/-!
# Squares of linear Gray categories without their sides

Squares with different but equal sides agree in a linear Gray category.  Here a square is
considered together with its sides, so that pasting and tensoring become functions on all squares
and their laws become equations.

## Main definitions

* `FurtherNotions.PathGray.Square B`: the squares of a bicategory with their sides.
* `FurtherNotions.PathGray.hpaste S T`: two squares pasted along a common side.
* `FurtherNotions.PathGray.mapSq F S`: the image of a square under a strict 2-functor.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

section Bicategory

variable {B : Type*} [Bicategory B]

variable (B) in
/-- The squares of a bicategory with their sides. -/
structure Square where
  /-- The first corner. -/
  {a : B}
  /-- The second corner. -/
  {b : B}
  /-- The corner below the first. -/
  {a' : B}
  /-- The corner below the second. -/
  {b' : B}
  /-- The left side. -/
  left : a ⟶ a'
  /-- The right side. -/
  right : b ⟶ b'
  /-- The upper side. -/
  top : a ⟶ b
  /-- The lower side. -/
  bottom : a' ⟶ b'
  /-- The 2-morphism in the square. -/
  iso : left ≫ bottom ≅ top ≫ right

variable {a b c a' b' c' d e d' e' : B}

/-- A square with its sides. -/
abbrev sq {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) : Square B :=
  ⟨u, v, x, x', n⟩

/-- Squares with the same sides and the same 2-morphism are equal. -/
theorem sq_ext {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {u₁ : d ⟶ d'} {v₁ : e ⟶ e'} {x₁ : d ⟶ e} {x₁' : d' ⟶ e'} {n₁ : u₁ ≫ x₁' ≅ x₁ ≫ v₁}
    (hu : arr u = arr u₁) (hv : arr v = arr v₁) (hx : arr x = arr x₁) (hx' : arr x' = arr x₁')
    (hn : cell n.hom = cell n₁.hom) : sq n = sq n₁ := by
  cases hu; cases hv; cases hx; cases hx'
  obtain rfl := Iso.ext (eq_of_cell hn)
  rfl

/-- Two squares pasted along a common side; the first one if they have none. -/
noncomputable def hpaste (S T : Square B) : Square B :=
  open Classical in
  if h : ∃ (c c' : B) (w : c ⟶ c') (y : S.b ⟶ c) (y' : S.b' ⟶ c') (m : S.right ≫ y' ≅ y ≫ w),
      sq m = T then
    sq (pasteNat S.iso h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose) else S

/-- Pastings of equal squares are equal. -/
theorem sq_pasteNat_congr {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {w₁ : d ⟶ d'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {y₁ : b ⟶ d} {y₁' : b' ⟶ d'} (n : u ≫ x' ≅ x ≫ v)
    {m : v ≫ y' ≅ y ≫ w} {m₁ : v ≫ y₁' ≅ y₁ ≫ w₁} (h : sq m = sq m₁) :
    sq (pasteNat n m) = sq (pasteNat n m₁) := by
  cases h; rfl

/-- The pasting of two squares, with its sides. -/
theorem sq_pasteNat {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c}
    {y' : b' ⟶ c'} (n : u ≫ x' ≅ x ≫ v) (m : v ≫ y' ≅ y ≫ w) :
    sq (pasteNat n m) = hpaste (sq n) (sq m) := by
  have h : ∃ (c₁ c₁' : B) (w₁ : c₁ ⟶ c₁') (y₁ : (sq n).b ⟶ c₁) (y₁' : (sq n).b' ⟶ c₁')
      (m₁ : (sq n).right ≫ y₁' ≅ y₁ ≫ w₁), sq m₁ = sq m := ⟨c, c', w, y, y', m, rfl⟩
  rw [hpaste, dif_pos h]
  exact sq_pasteNat_congr n
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.symm

/-- Pasting along common sides is associative. -/
theorem hpaste_assoc [Strict B] {S T U : Square B} (h : arr S.right = arr T.left)
    (h' : arr T.right = arr U.left) : hpaste (hpaste S T) U = hpaste S (hpaste T U) := by
  obtain ⟨u, v, x, x', n⟩ := S
  obtain ⟨v, w, y, y', m⟩ := T
  obtain ⟨w, r, z, z', k⟩ := U
  cases h; cases h'
  simp only [← sq_pasteNat]
  refine sq_ext rfl rfl (congrArg arr (Strict.assoc _ _ _)) (congrArg arr (Strict.assoc _ _ _)) ?_
  have h : (pasteNat (pasteNat n m) k).hom =
      u ◁ (α_ x' y' z').hom ≫ (pasteNat n (pasteNat m k)).hom ≫ (α_ x y z).inv ▷ r := by
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  rw [h, Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom]

/-- An identity square is an identity 2-morphism. -/
theorem cell_idNat [Strict B] (f : a ⟶ b) : cell (idNat f).hom = idCell (arr f) := by
  rw [idNat, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, Iso.trans_hom, eqToIso.hom,
    cell_eqToHom_comp, Iso.symm_hom, eqToIso.inv, cell_eqToHom]

/-- The square on a 1-morphism whose other sides are identities. -/
abbrev endNat (x : a ⟶ b) : 𝟙 a ≫ x ≅ x ≫ 𝟙 b := λ_ x ≪≫ (ρ_ x).symm

/-- The square on a 1-morphism is an identity 2-morphism. -/
theorem cell_endNat [Strict B] (x : a ⟶ b) : cell (endNat x).hom = idCell (arr x) := by
  rw [Iso.trans_hom, Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom,
    cell_eqToHom_comp, Iso.symm_hom, eqToIso.inv, cell_eqToHom]

/-- The squares on two 1-morphisms are pasted to that on their composite. -/
theorem pasteNat_endNat (x : a ⟶ b) (y : b ⟶ c) :
    pasteNat (endNat x) (endNat y) = endNat (x ≫ y) := by
  ext
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- An identity square may be dropped at the beginning of a pasting. -/
theorem idNat_hpaste [Strict B] {f : a ⟶ a'} {S : Square B} (h : arr f = arr S.left) :
    hpaste (sq (idNat f)) S = S := by
  obtain ⟨u, v, x, x', n⟩ := S
  cases h
  rw [← sq_pasteNat]
  refine sq_ext rfl rfl (congrArg arr (Strict.id_comp _)) (congrArg arr (Strict.id_comp _)) ?_
  have h : (pasteNat (idNat u) n).hom = u ◁ (λ_ x').hom ≫ n.hom ≫ (λ_ x).inv ▷ v := by
    simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  rw [h, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom]

/-- An identity square may be dropped at the end of a pasting. -/
theorem hpaste_idNat [Strict B] {f : a ⟶ a'} {S : Square B} (h : arr S.right = arr f) :
    hpaste S (sq (idNat f)) = S := by
  obtain ⟨u, v, x, x', n⟩ := S
  cases h
  rw [← sq_pasteNat]
  refine sq_ext rfl rfl (congrArg arr (Strict.comp_id _)) (congrArg arr (Strict.comp_id _)) ?_
  have h : (pasteNat n (idNat v)).hom = u ◁ (ρ_ x').hom ≫ n.hom ≫ (ρ_ x).inv ▷ v := by
    simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  rw [h, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom]

end Bicategory

variable {k : Type w} [Field k]

section Functor

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- The image of a square under a strict 2-functor. -/
def mapSquare {a b a' b' : B} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) : (F.map _ _).obj u ≫ (F.map _ _).obj x' ≅
      (F.map _ _).obj x ≫ (F.map _ _).obj v :=
  eqToIso (F.map_comp u x').symm ≪≫ (F.map _ _).mapIso n ≪≫ eqToIso (F.map_comp x v)

/-- The image of a square without its sides. -/
@[simp]
theorem cell_mapSquare {a b a' b' : B} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) : cell (mapSquare F n).hom = mapCell F (cell n.hom) := by
  simp [mapSquare]

/-- A strict 2-functor on all squares. -/
def mapSq (S : Square B) : Square C := sq (mapSquare F S.iso)

/-- The image of a pasting is the pasting of the images. -/
theorem mapSq_hpaste {S T : Square B} (h : arr S.right = arr T.left) :
    mapSq F (hpaste S T) = hpaste (mapSq F S) (mapSq F T) := by
  obtain ⟨u, v, x, x', n⟩ := S
  obtain ⟨v, w, y, y', m⟩ := T
  cases h
  rw [← sq_pasteNat, mapSq, mapSq, mapSq, ← sq_pasteNat]
  refine sq_ext rfl rfl (congrArg arr (F.map_comp _ _)) (congrArg arr (F.map_comp _ _)) ?_
  rw [cell_mapSquare, ← cell_map]
  simp [pasteNat, LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight,
    Strict.associator_eqToIso, eqToHom_map]

/-- The image of the square on a 1-morphism. -/
theorem mapSq_endNat {a b : B} (x : a ⟶ b) :
    mapSq F (sq (endNat x)) = sq (endNat ((F.map a b).obj x)) :=
  sq_ext (congrArg arr (F.map_id a)) (congrArg arr (F.map_id b)) rfl rfl (by
    rw [cell_mapSquare, cell_endNat, cell_endNat]
    exact congrArg cell ((F.map a b).map_id x))

/-- The image of an identity square. -/
theorem mapSq_idNat {a b : B} (p : a ⟶ b) :
    mapSq F (sq (idNat p)) = sq (idNat ((F.map a b).obj p)) :=
  sq_ext rfl rfl (congrArg arr (F.map_id a)) (congrArg arr (F.map_id b)) (by
    rw [cell_mapSquare, cell_idNat, cell_idNat]
    exact congrArg cell ((F.map a b).map_id p))

/-- The image of two squares pasted along an end. -/
theorem mapSq_sqVPaste {a a' b b' c c' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') :
    mapSq F (sq (sqVPaste σ τ)) = sq (sqVPaste (mapSquare F σ) (mapSquare F τ)) := by
  refine sq_ext (congrArg arr (F.map_comp u v)) (congrArg arr (F.map_comp u' v')) rfl rfl ?_
  rw [cell_mapSquare, ← cell_map]
  simp [sqVPaste, LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight,
    Strict.associator_eqToIso, eqToHom_map]

/-- Commuting 2-morphisms between the sides of two squares commute with their images. -/
theorem legsComm_mapSquare {a b a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) :
    LegsComm (mapSquare F n) (mapSquare F m) ((F.map _ _).map s) ((F.map _ _).map t) := by
  apply eq_of_cell
  replace h := congrArg (fun η => cell ((F.map _ _).map η)) h
  simpa [F.map_whiskerLeft, F.map_whiskerRight] using h

/-- The image of a left whiskering, without its ends. -/
theorem cell_map_whiskerLeft {a b c : B} (p : a ⟶ b) {q q' : b ⟶ c} (θ : q ⟶ q') :
    cell ((F.map a c).map (p ◁ θ)) = cell ((F.map a b).obj p ◁ (F.map b c).map θ) := by
  rw [F.map_whiskerLeft, cell_eqToHom_comp, cell_comp_eqToHom]

/-- The image of a right whiskering, without its ends. -/
theorem cell_map_whiskerRight {a b c : B} {p p' : a ⟶ b} (η : p ⟶ p') (q : b ⟶ c) :
    cell ((F.map a c).map (η ▷ q)) = cell ((F.map a b).map η ▷ (F.map b c).obj q) := by
  rw [F.map_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom]

end Functor

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- Tensoring all squares on the left with an object. -/
def leftSq (x : D.hom i j) (S : Square (D.hom j l)) : Square (D.hom i l) := mapSq (D.left x) S

/-- Tensoring all squares on the right with an object. -/
def rightSq (y : D.hom j l) (S : Square (D.hom i j)) : Square (D.hom i l) := mapSq (D.right y) S

/-- Tensoring on the left with a unit. -/
theorem leftSq_unit (S : Square (D.hom i j)) : leftSq D (D.unit i) S = S :=
  sq_ext (leftArr_unit D (arr S.left)) (leftArr_unit D (arr S.right)) (leftArr_unit D (arr S.top))
    (leftArr_unit D (arr S.bottom)) ((cell_mapSquare _ _).trans (leftCell_unit D _))

/-- Tensoring on the right with a unit. -/
theorem rightSq_unit (S : Square (D.hom i j)) : rightSq D (D.unit j) S = S :=
  sq_ext (rightArr_unit D (arr S.left)) (rightArr_unit D (arr S.right))
    (rightArr_unit D (arr S.top)) (rightArr_unit D (arr S.bottom))
    ((cell_mapSquare _ _).trans (rightCell_unit D _))

/-- The image of a square under tensoring on the left, without its sides. -/
@[simp]
theorem cell_leftSq (x : D.hom i j) (S : Square (D.hom j l)) :
    cell (leftSq D x S).iso.hom = leftCell D x (cell S.iso.hom) :=
  cell_mapSquare (D.left x) S.iso

/-- The image of a square under tensoring on the right, without its sides. -/
@[simp]
theorem cell_rightSq (y : D.hom j l) (S : Square (D.hom i j)) :
    cell (rightSq D y S).iso.hom = rightCell D y (cell S.iso.hom) :=
  cell_mapSquare (D.right y) S.iso

/-- Tensoring twice on the left. -/
theorem leftSq_leftSq (x : D.hom i j) (y : D.hom j l) (S : Square (D.hom l m)) :
    leftSq D x (leftSq D y S) = leftSq D (D.tensor x y) S :=
  sq_ext (leftArr_leftArr D x y (arr S.left)) (leftArr_leftArr D x y (arr S.right))
    (leftArr_leftArr D x y (arr S.top)) (leftArr_leftArr D x y (arr S.bottom)) (by simp)

/-- Tensoring twice on the right. -/
theorem rightSq_rightSq (x : D.hom j l) (y : D.hom l m) (S : Square (D.hom i j)) :
    rightSq D y (rightSq D x S) = rightSq D (D.tensor x y) S :=
  sq_ext (rightArr_rightArr D x y (arr S.left)) (rightArr_rightArr D x y (arr S.right))
    (rightArr_rightArr D x y (arr S.top)) (rightArr_rightArr D x y (arr S.bottom)) (by simp)

/-- Tensoring on both sides. -/
theorem leftSq_rightSq (x : D.hom i j) (y : D.hom l m) (S : Square (D.hom j l)) :
    leftSq D x (rightSq D y S) = rightSq D y (leftSq D x S) :=
  sq_ext (leftArr_rightArr D x y (arr S.left)) (leftArr_rightArr D x y (arr S.right))
    (leftArr_rightArr D x y (arr S.top)) (leftArr_rightArr D x y (arr S.bottom))
    (by simp [leftCell_rightCell])

/-- The interchange of two 1-morphisms as a square between the copies of the first. -/
def crossSq (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) : Square (D.hom i l) :=
  sq (D.interchange p.hom q.hom)

/-- The interchange of two 1-morphisms as a square between the copies of the second. -/
def crossSqInv (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) :
    Square (D.hom i l) :=
  sq (D.interchange p.hom q.hom).symm

/-- Tensoring an interchange on the left. -/
theorem leftSq_crossSq (x : D.hom i j) (p : Quiver.Total (D.hom j l))
    (q : Quiver.Total (D.hom l m)) : leftSq D x (crossSq D p q) = crossSq D (leftArr D x p) q :=
  sq_ext (leftArr_rightArr D x q.left p) (leftArr_rightArr D x q.right p)
    (leftArr_leftArr D x p.left q) (leftArr_leftArr D x p.right q)
    ((cell_leftSq D x _).trans (leftCell_cross D x p q))

/-- Tensoring an interchange on the left. -/
theorem leftSq_crossSqInv (x : D.hom i j) (p : Quiver.Total (D.hom j l))
    (q : Quiver.Total (D.hom l m)) :
    leftSq D x (crossSqInv D p q) = crossSqInv D (leftArr D x p) q :=
  sq_ext (leftArr_leftArr D x p.left q) (leftArr_leftArr D x p.right q)
    (leftArr_rightArr D x q.left p) (leftArr_rightArr D x q.right p)
    ((cell_leftSq D x _).trans (leftCell_crossInv D x p q))

/-- Tensoring an interchange on the right. -/
theorem rightSq_crossSq (y : D.hom l m) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom j l)) : rightSq D y (crossSq D p q) = crossSq D p (rightArr D y q) :=
  sq_ext (rightArr_rightArr D q.left y p) (rightArr_rightArr D q.right y p)
    (leftArr_rightArr D p.left y q).symm (leftArr_rightArr D p.right y q).symm
    ((cell_rightSq D y _).trans (rightCell_cross D y p q))

/-- Tensoring an interchange on the right. -/
theorem rightSq_crossSqInv (y : D.hom l m) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom j l)) :
    rightSq D y (crossSqInv D p q) = crossSqInv D p (rightArr D y q) :=
  sq_ext (leftArr_rightArr D p.left y q).symm (leftArr_rightArr D p.right y q).symm
    (rightArr_rightArr D q.left y p) (rightArr_rightArr D q.right y p)
    ((cell_rightSq D y _).trans (rightCell_crossInv D y p q))

/-- An object in the middle of an interchange. -/
theorem crossSq_middle (c : D.hom j l) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom l m)) :
    crossSq D (rightArr D c p) q = crossSq D p (leftArr D c q) :=
  sq_ext (rightArr_rightArr D c q.left p) (rightArr_rightArr D c q.right p)
    (leftArr_leftArr D p.left c q).symm (leftArr_leftArr D p.right c q).symm (cross_middle D c p q)

/-- An object in the middle of an interchange. -/
theorem crossSqInv_middle (c : D.hom j l) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom l m)) :
    crossSqInv D (rightArr D c p) q = crossSqInv D p (leftArr D c q) :=
  sq_ext (leftArr_leftArr D p.left c q).symm (leftArr_leftArr D p.right c q).symm
    (rightArr_rightArr D c q.left p) (rightArr_rightArr D c q.right p) (crossInv_middle D c p q)

/-- The interchange with a composite of second 1-morphisms is pasted of two. -/
theorem crossSq_comp {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') : crossSq D (arr f) (arr (g ≫ g')) =
      hpaste (crossSq D (arr f) (arr g)) (crossSq D (arr f) (arr g')) := by
  refine Eq.trans ?_ (sq_pasteNat (D.interchange f g) (D.interchange f g'))
  refine sq_ext rfl rfl (congrArg arr ((D.left a).map_comp _ _))
    (congrArg arr ((D.left a').map_comp _ _))
    ((congrArg cell (D.interchange_comp_right f g g')).trans ?_)
  simp [pasteNat]

/-- The interchange with a composite of first 1-morphisms is pasted of two. -/
theorem crossSqInv_comp {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') : crossSqInv D (arr (f ≫ f')) (arr g) =
      hpaste (crossSqInv D (arr f) (arr g)) (crossSqInv D (arr f') (arr g)) := by
  refine Eq.trans ?_ (sq_pasteNat (D.interchange f g).symm (D.interchange f' g).symm)
  refine sq_ext rfl rfl (congrArg arr ((D.right b).map_comp _ _))
    (congrArg arr ((D.right b').map_comp _ _)) ?_
  have h := crossInv_comp_left D f f' g
  rw [← arr_comp_eq] at h
  refine h.trans ?_
  simp [pasteNat]

/-- The interchange with an identity is an identity square. -/
theorem crossSq_id {a a' : D.hom i j} (f : a ⟶ a') (b : D.hom j l) :
    crossSq D (arr f) (arr (𝟙 b)) = sq (idNat (((D.right b).map a a').obj f)) := by
  exact sq_ext rfl rfl (congrArg arr ((D.left a).map_id b)) (congrArg arr ((D.left a').map_id b))
    ((cross_id_right D f b).trans (cell_idNat _).symm)

/-- The interchange with an identity is an identity square. -/
theorem crossSqInv_id (a : D.hom i j) {b b' : D.hom j l} (g : b ⟶ b') :
    crossSqInv D (arr (𝟙 a)) (arr g) = sq (idNat (((D.left a).map b b').obj g)) := by
  exact sq_ext rfl rfl (congrArg arr ((D.right b).map_id a)) (congrArg arr ((D.right b').map_id a))
    ((crossInv_id_left D a g).trans (cell_idNat _).symm)

/-- The interchange with an identity is an identity 2-morphism. -/
theorem crossSq_id_left (a : D.hom i j) {b b' : D.hom j l} (g : b ⟶ b') :
    crossSq D (arr (𝟙 a)) (arr g) = sq (endNat (((D.left a).map b b').obj g)) :=
  sq_ext (congrArg arr ((D.right b).map_id a)) (congrArg arr ((D.right b').map_id a)) rfl rfl
    ((cross_id_left D a g).trans (cell_endNat _).symm)

/-- The interchange with an identity is an identity 2-morphism. -/
theorem crossSqInv_id_right {a a' : D.hom i j} (f : a ⟶ a') (b : D.hom j l) :
    crossSqInv D (arr f) (arr (𝟙 b)) = sq (endNat (((D.right b).map a a').obj f)) :=
  sq_ext (congrArg arr ((D.left a).map_id b)) (congrArg arr ((D.left a').map_id b)) rfl rfl
    ((crossInv_id_right D f b).trans (cell_endNat _).symm)

/-- The interchange with a composite of first 1-morphisms is pasted of two along an end. -/
theorem crossSq_comp_left {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') : crossSq D (arr (f ≫ f')) (arr g) =
      sq (sqVPaste (D.interchange f g) (D.interchange f' g)) := by
  refine sq_ext (congrArg arr ((D.right b).map_comp f f'))
    (congrArg arr ((D.right b').map_comp f f')) rfl rfl
    ((congrArg cell (D.interchange_comp_left f f' g)).trans ?_)
  simp [sqVPaste]

/-- The interchange with a composite of second 1-morphisms is pasted of two along an end. -/
theorem crossSqInv_comp_right {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') : crossSqInv D (arr f) (arr (g ≫ g')) =
      sq (sqVPaste (D.interchange f g).symm (D.interchange f g').symm) := by
  have h := crossInv_comp_right D f g g'
  rw [← arr_comp_eq] at h
  refine sq_ext (congrArg arr ((D.left a).map_comp g g')) (congrArg arr ((D.left a').map_comp g g'))
    rfl rfl (h.trans ?_)
  simp [sqVPaste]

/-- Tensoring a square on the left with two 1-morphisms, one after the other. -/
theorem hpaste_crossSqInv_crossSqInv {a a' : D.hom i j} {b b' : D.hom j l} {c c' : D.hom l m}
    (p : a ⟶ a') (q : b ⟶ b') (f : c ⟶ c') {S : Square (D.hom l m)} (hS : arr f = arr S.left) :
    hpaste (crossSqInv D (arr p) (arr (((D.left b).map c c').obj f)))
        (leftSq D a' (hpaste (crossSqInv D (arr q) (arr f)) (leftSq D b' S))) =
      hpaste (crossSqInv D (arr (((D.right b).map a a').obj p ≫ ((D.left a').map b b').obj q))
        (arr f)) (leftSq D (D.tensor a' b') S) := by
  have h₁ : leftSq D a' (hpaste (crossSqInv D (arr q) (arr f)) (leftSq D b' S)) =
      hpaste (crossSqInv D (arr (((D.left a').map b b').obj q)) (arr f))
        (leftSq D (D.tensor a' b') S) :=
    (mapSq_hpaste (D.left a') (congrArg (leftArr D b') hS)).trans
      (congrArg₂ hpaste (leftSq_crossSqInv D a' (arr q) (arr f)) (leftSq_leftSq D a' b' S))
  have h₂ := crossSqInv_middle D b (arr p) (arr f)
  rw [h₁, crossSqInv_comp, hpaste_assoc]
  · exact congrArg (hpaste · _) h₂.symm
  · rfl
  · exact congrArg (leftArr D (D.tensor a' b')) hS

/-- Tensoring a square on the right with two 1-morphisms, one after the other. -/
theorem hpaste_crossSq_crossSq {a a' : D.hom i j} {b b' : D.hom j l} {c c' : D.hom l m}
    (f : a ⟶ a') (p : b ⟶ b') (q : c ⟶ c') {S : Square (D.hom i j)} (hS : arr S.right = arr f) :
    hpaste (rightSq D c (hpaste (rightSq D b S) (crossSq D (arr f) (arr p))))
        (crossSq D (arr (((D.right b').map a a').obj f)) (arr q)) =
      hpaste (rightSq D (D.tensor b c) S) (crossSq D (arr f)
        (arr (((D.right c).map b b').obj p ≫ ((D.left b').map c c').obj q))) := by
  have h₁ : rightSq D c (hpaste (rightSq D b S) (crossSq D (arr f) (arr p))) =
      hpaste (rightSq D (D.tensor b c) S)
        (crossSq D (arr f) (arr (((D.right c).map b b').obj p))) :=
    (mapSq_hpaste (D.right c) (congrArg (rightArr D b) hS)).trans
      (congrArg₂ hpaste (rightSq_rightSq D b c S) (rightSq_crossSq D c (arr f) (arr p)))
  rw [h₁, crossSq_comp, hpaste_assoc]
  · exact congrArg (hpaste _ <| hpaste _ ·) (crossSq_middle D b' (arr f) (arr q))
  · exact congrArg (rightArr D (D.tensor b c)) hS
  · exact (rightArr_rightArr D b' c (arr f)).symm

/-- Tensoring a square on both sides with 1-morphisms. -/
theorem hpaste_crossSqInv_crossSq {a a' : D.hom i j} {b b' c c' : D.hom j l} {d d' : D.hom l m}
    (p : a ⟶ a') (f : b ⟶ b') (g : c ⟶ c') (q : d ⟶ d') {S : Square (D.hom j l)}
    (hS : arr f = arr S.left) (hS' : arr S.right = arr g) :
    hpaste (crossSqInv D (arr p) (arr (((D.right d).map b b').obj f)))
        (leftSq D a' (hpaste (rightSq D d S) (crossSq D (arr g) (arr q)))) =
      hpaste (rightSq D d (hpaste (crossSqInv D (arr p) (arr f)) (leftSq D a' S)))
        (crossSq D (arr (((D.left a').map c c').obj g)) (arr q)) := by
  have h₁ : leftSq D a' (hpaste (rightSq D d S) (crossSq D (arr g) (arr q))) =
      hpaste (rightSq D d (leftSq D a' S))
        (crossSq D (arr (((D.left a').map c c').obj g)) (arr q)) :=
    (mapSq_hpaste (D.left a') (congrArg (rightArr D d) hS')).trans
      (congrArg₂ hpaste (leftSq_rightSq D a' d S) (leftSq_crossSq D a' (arr g) (arr q)))
  have h₂ : rightSq D d (hpaste (crossSqInv D (arr p) (arr f)) (leftSq D a' S)) =
      hpaste (crossSqInv D (arr p) (arr (((D.right d).map b b').obj f)))
        (rightSq D d (leftSq D a' S)) :=
    (mapSq_hpaste (D.right d) (congrArg (leftArr D a') hS)).trans
      (congrArg (hpaste · _) (rightSq_crossSqInv D d (arr p) (arr f)))
  rw [h₁, h₂, hpaste_assoc]
  · exact (leftArr_rightArr D a' d (arr f)).trans
      (congrArg (rightArr D d) (congrArg (leftArr D a') hS))
  · exact congrArg (rightArr D d) (congrArg (leftArr D a') hS')

end FurtherNotions.PathGray
