/-
The laws of homomorphisms of free left modules under strict functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.CoherenceMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FreeModules

/-!
# Images of the laws of homomorphisms

The two sides of the law of a homomorphism of free left modules over an algebroid are parallel
2-morphisms, and a strict functor carries them to those of the image.

## Main result

* `Algebroid.exists_isOver_nat`: the images of the two sides of the law.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

open Cells (left right tensorLeft mapFun)

variable {k : Type w} [Field k] {D D' : LinearGrayCat.{w, u} k (Fin 1)}
  (Φ : LinearGrayCat.Functor D D') {G : Type u} {A : Algebroid D G} {X Y : G × D.hom 0 0}

/-- The multiplication of the image of an algebroid, with its ends. -/
theorem arr_map_mulHom (g h l : G) :
    arr ((A.map Φ).mulHom g h l) = mapArr (Φ.fn 0 0) (arr (A.mulHom g h l)) :=
  (arr_castArr _ _ _).trans (congrArg (mapArr _) (arr_castArr _ _ _).symm)

/-- The action on the image of a free left module, with its ends. -/
theorem arr_map_action (X : G × D.hom 0 0) (g h : G) :
    arr ((A.map Φ).action (X.1, Φ.obj 0 0 X.2) g h) = mapArr (Φ.fn 0 0) (arr (A.action X g h)) := by
  rw [arr_action, arr_action, mapArr_rightArr, arr_map_mulHom]

section

variable (A) (a : ∀ g, A.value X g ⟶ A.value Y g)
  (n : ∀ g h, A.action X g h ≫ a g ≅ ((D.left (A.obj g h)).map _ _).obj (a h) ≫ A.action Y g h)
  (g h l : G)

/-- The first side of the law of a homomorphism. -/
noncomputable def natLeft : Cells (D.hom 0 0) :=
  left (((D.right (A.value X l)).map _ _).obj (A.mulHom g h l)) (Cells.cell (n g l).hom) *
    (right (A.action Y g l) (Cells.cross D (A.mulHom g h l) (a l)) *
      left (((D.left (A.obj g h)).map _ _).obj (((D.left (A.obj h l)).map _ _).obj (a l)))
        (A.associator Y g h l))

/-- The second side of the law of a homomorphism. -/
noncomputable def natRight : Cells (D.hom 0 0) :=
  right (a g) (A.associator X g h l) *
    (left (((D.left (A.obj g h)).map _ _).obj (A.action X h l)) (Cells.cell (n g h).hom) *
      right (A.action Y g h) (tensorLeft D (A.obj g h) (Cells.cell (n h l).hom)))

end

section

variable {a b c d : D.hom 0 0} {a' b' c' d' : D'.hom 0 0} {f : a ⟶ b} {f' : a' ⟶ b'}
  (hf : arr f' = mapArr (Φ.fn 0 0) (arr f))

include hf

/-- Whiskering on the right with a 1-morphism whose image is given. -/
theorem isOver_right {p q : Quiver.Total (D.hom 0 0)} {x : Cells (D.hom 0 0)}
    {x' : Cells (D'.hom 0 0)} (h : IsOver (Φ.fn 0 0) p q x x') (ha : p.right = a) :
    IsOver (Φ.fn 0 0) (hcomp p (arr f)) (hcomp q (arr f)) (right f x) (right f' x') := by
  have := h.right (r := arr f) ha
  rwa [← hf] at this

/-- Interchange of 1-morphisms whose images are given. -/
theorem isOver_cross {g : c ⟶ d} {g' : c' ⟶ d'} (hg : arr g' = mapArr (Φ.fn 0 0) (arr g)) :
    IsOver (Φ.fn 0 0) (hcomp (rightArr D c (arr f)) (leftArr D b (arr g)))
      (hcomp (leftArr D a (arr g)) (rightArr D d (arr f))) (Cells.cross D f g)
        (Cells.cross D' f' g') := by
  have := IsOver.cross (Φ := Φ) (arr f) (arr g)
  rwa [← hf, ← hg] at this

end

variable {a : ∀ g, A.value X g ⟶ A.value Y g}
  {n : ∀ g h, A.action X g h ≫ a g ≅ ((D.left (A.obj g h)).map _ _).obj (a h) ≫ A.action Y g h}
  {a' : ∀ g, (A.map Φ).value (X.1, Φ.obj 0 0 X.2) g ⟶ (A.map Φ).value (Y.1, Φ.obj 0 0 Y.2) g}
  {n' : ∀ g h, (A.map Φ).action (X.1, Φ.obj 0 0 X.2) g h ≫ a' g ≅
    ((D'.left ((A.map Φ).obj g h)).map _ _).obj (a' h) ≫
      (A.map Φ).action (Y.1, Φ.obj 0 0 Y.2) g h}
  (ha : ∀ g, arr (a' g) = mapArr (Φ.fn 0 0) (arr (a g)))
  (hn : ∀ g h, Cells.cell (n' g h).hom = mapFun (Φ.fn 0 0) (Cells.cell (n g h).hom))
  (g h l : G)

include hn

/-- The image of the commutation of a homomorphism with the actions. -/
theorem isOver_nat : IsOver (Φ.fn 0 0) (hcomp (arr (A.action X g h)) (arr (a g)))
    (hcomp (leftArr D (A.obj g h) (arr (a h))) (arr (A.action Y g h)))
      (Cells.cell (n g h).hom) (Cells.cell (n' g h).hom) :=
  ⟨cell (n g h).hom, arr_comp_eq _ _, arr_comp_eq _ _, rfl, (hn g h).symm⟩

include ha

/-- **The images of the two sides** of the law of a homomorphism. -/
theorem exists_isOver_nat : ∃ p q,
    IsOver (Φ.fn 0 0) p q (A.natLeft a n g h l) ((A.map Φ).natLeft a' n' g h l) ∧
      IsOver (Φ.fn 0 0) p q (A.natRight a n g h l) ((A.map Φ).natRight a' n' g h l) := by
  have key := isOver_nat Φ hn
  have hX (X : G × D.hom 0 0) (g h : G) := arr_map_action (A := A) Φ X g h
  have hm (g h l : G) := arr_map_mulHom (A := A) Φ g h l
  refine ⟨_, _, .mul (.left (r := rightArr D (A.value X l) (arr (A.mulHom g h l)))
    (r' := rightArr D' ((A.map Φ).value (X.1, Φ.obj 0 0 X.2) l) (arr ((A.map Φ).mulHom g h l)))
      (key g l) ?_ ?_) ?_ (.mul (isOver_right Φ (hX Y g l) (isOver_cross Φ (hm g h l) (ha l)) ?_) ?_
        (.left (r := leftArr D (A.obj g h) (leftArr D (A.obj h l) (arr (a l))))
          (r' := leftArr D' ((A.map Φ).obj g h) (leftArr D' ((A.map Φ).obj h l) (arr (a' l))))
            (.tensorRight (A.isOver_assoc g h l Y.1 Φ) Y.2) ?_ ?_)),
    .congr (.mul (isOver_right Φ (ha g) (.tensorRight (A.isOver_assoc g h l X.1 Φ) X.2) ?_) ?_
      (.mul (.left (r := leftArr D (A.obj g h) (arr (A.action X h l)))
        (r' := leftArr D' ((A.map Φ).obj g h) (arr ((A.map Φ).action (X.1, Φ.obj 0 0 X.2) h l)))
          (key g h) ?_ ?_) ?_ (isOver_right Φ (hX Y g h) (.tensorLeft (key h l) _) ?_))) ?_ ?_⟩
  · rw [mapArr_rightArr, ← hm, Φ.obj_tensor]
    rfl
  on_goal 5 => rw [mapArr_leftArr, mapArr_leftArr, ← ha]; rfl
  on_goal 8 => rw [mapArr_leftArr, ← hX]; rfl
  all_goals
    have hm (g h l : G) : arr (A.mulHom g h l) = A.mul g h l := arr_castArr _ _ _
    obtain ⟨p, hp, hl, hr⟩ : ∃ p : G → Quiver.Total (D.hom 0 0), (∀ g, arr (a g) = p g) ∧
      (∀ g, (p g).left = A.value X g) ∧ ∀ g, (p g).right = A.value Y g :=
        ⟨fun g => arr (a g), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    simp only [hp, hl, hr, A.arr_action, hm, left_rightArr, right_rightArr, left_leftArr,
      right_leftArr, left_hcomp, right_hcomp, A.mul_left, A.mul_right, rightArr_hcomp_of,
      hcomp_leftArr, hcomp_assoc, leftArr_leftArr, rightArr_rightArr, leftArr_rightArr,
      D.tensor_assoc]

end FurtherProofs.MultifusionClassification.Algebroid
