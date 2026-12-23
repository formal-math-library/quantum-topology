/-
Coherent algebroids and strict functors of linear Gray monoids.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Coherence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordEnds

/-!
# Images of coherent algebroids

The two sides of the pentagon of an algebroid, and those of the law of its units, are parallel
2-morphisms.  Strict functors carry them to those of the image, so they preserve coherence, and
reflect it if they are surjective on 1-morphisms and fully faithful on 2-morphisms.

## Main results

* `Algebroid.IsCoherent.map`: the image of a coherent algebroid under a strict functor is coherent.
* `Algebroid.IsCoherent.of_map`: algebroids with coherent images are coherent.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

open Cells (left right tensorLeft tensorRight)

variable {k : Type w} [Field k] {D D' : LinearGrayCat.{w, u} k (Fin 1)} {G : Type v}
  (A : Algebroid D G)

section Words

variable (g h l m n : G) (η : Quiver.Total (D.hom 0 0)) (ρ : G → Cell (D.hom 0 0))

/-- The first side of the pentagon. -/
noncomputable def pentagonLeft : Cells (D.hom 0 0) :=
  right (A.mul g m n).hom (tensorRight D (A.obj m n) (Cells.cell (A.assoc g h l m).hom)) *
    left (rightArr D (A.obj m n) (leftArr D (A.obj g h) (A.mul h l m))).hom
      (Cells.cell (A.assoc g h m n).hom) *
    right (A.mul g h n).hom (tensorLeft D (A.obj g h) (Cells.cell (A.assoc h l m n).hom))

/-- The second side of the pentagon. -/
noncomputable def pentagonRight : Cells (D.hom 0 0) :=
  left (rightArr D (A.obj m n) (rightArr D (A.obj l m) (A.mul g h l))).hom
      (Cells.cell (A.assoc g l m n).hom) *
    right (A.mul g l n).hom (Cells.cross D (A.mul g h l).hom (A.mul l m n).hom) *
    left (leftArr D (A.obj g h) (leftArr D (A.obj h l) (A.mul l m n))).hom
      (Cells.cell (A.assoc g h l n).hom)

/-- The first side of the law of the units. -/
noncomputable def unitLeft : Cells (D.hom 0 0) :=
  left (leftArr D (A.obj g h) (leftArr D (A.obj h l) η)).hom (Cells.cell (A.assoc g h l l).hom) *
    right (A.mul g h l).hom (tensorLeft D (A.obj g h) (Cells.cell (ρ h).hom))

/-- The second side of the law of the units. -/
noncomputable def unitRight : Cells (D.hom 0 0) :=
  right (A.mul g l l).hom (Cells.crossInv D (A.mul g h l).hom η.hom) *
    left (A.mul g h l).hom (Cells.cell (ρ g).hom)

variable (Φ : LinearGrayCat.Functor D D')

/-- The image of an associator. -/
theorem isOver_assoc : IsOver (Φ.fn 0 0)
    (hcomp (rightArr D (A.obj l m) (A.mul g h l)) (A.mul g l m))
    (hcomp (leftArr D (A.obj g h) (A.mul h l m)) (A.mul g h m)) (Cells.cell (A.assoc g h l m).hom)
      (Cells.cell ((A.map Φ).assoc g h l m).hom) :=
  ⟨A.assoc g h l m, A.assoc_dom g h l m, A.assoc_cod g h l m, rfl, rfl⟩

/-- The images of the two sides of the pentagon. -/
theorem exists_isOver_pentagon : ∃ p q,
    IsOver (Φ.fn 0 0) p q (A.pentagonLeft g h l m n) ((A.map Φ).pentagonLeft g h l m n) ∧
      IsOver (Φ.fn 0 0) p q (A.pentagonRight g h l m n) ((A.map Φ).pentagonRight g h l m n) := by
  refine ⟨_, _, .mul (.mul (.right (.tensorRight (A.isOver_assoc g h l m Φ) _) ?_) ?_
    (.left (A.isOver_assoc g h m n Φ) ((mapArr_rightArr _ _ _).trans
      (congrArg _ (mapArr_leftArr _ _ _))) ?_)) ?_
        (.right (.tensorLeft (A.isOver_assoc h l m n Φ) _) ?_), .congr (.mul (.mul
          (.left (A.isOver_assoc g l m n Φ) ((mapArr_rightArr _ _ _).trans
            (congrArg _ (mapArr_rightArr _ _ _))) ?_) ?_ (.right (.cross _ _) ?_)) ?_
              (.left (A.isOver_assoc g h l n Φ) ((mapArr_leftArr _ _ _).trans
                (congrArg _ (mapArr_leftArr _ _ _))) ?_)) ?_ ?_⟩ <;>
    simp only [left_rightArr, right_rightArr, left_leftArr, right_leftArr, left_hcomp, right_hcomp,
      A.mul_left, A.mul_right, hcomp_rightArr, hcomp_leftArr, hcomp_assoc, leftArr_leftArr,
      rightArr_rightArr, leftArr_rightArr, D.tensor_assoc]

variable {l η ρ} (hη : η.left = D.unit 0 ∧ η.right = A.obj l l)
  (hρ : ∀ g, arr (ρ g).dom = hcomp (leftArr D (A.obj g l) η) (A.mul g l l) ∧
    arr (ρ g).cod = idArr (A.obj g l))

include hη hρ

/-- The images of the two sides of the law of the units. -/
theorem exists_isOver_unit : ∃ p q, IsOver (Φ.fn 0 0) p q (A.unitLeft g h l η ρ)
      ((A.map Φ).unitLeft g h l (mapArr (Φ.fn 0 0) η) fun g => mapCell (Φ.fn 0 0) (ρ g)) ∧
    IsOver (Φ.fn 0 0) p q (A.unitRight g h l η ρ)
      ((A.map Φ).unitRight g h l (mapArr (Φ.fn 0 0) η) fun g => mapCell (Φ.fn 0 0) (ρ g)) := by
  have key (g : G) : IsOver (Φ.fn 0 0) (hcomp (leftArr D (A.obj g l) η) (A.mul g l l))
      (idArr (A.obj g l)) (Cells.cell (ρ g).hom) (Cells.cell (mapCell (Φ.fn 0 0) (ρ g)).hom) :=
    ⟨ρ g, (hρ g).1, (hρ g).2, rfl, rfl⟩
  refine ⟨_, _, .mul (.left (A.isOver_assoc g h l l Φ) ((mapArr_leftArr _ _ _).trans
    (congrArg _ (mapArr_leftArr _ _ _))) ?_) ?_ (.right (.tensorLeft (key h) _) ?_),
      .congr (.mul (.right (.crossInv _ _) ?_) ?_ (.left (key g) rfl ?_)) ?_ ?_⟩ <;>
    simp only [left_rightArr, right_rightArr, left_leftArr, right_leftArr, left_hcomp, right_hcomp,
      A.mul_left, A.mul_right, hη.1, hη.2, hcomp_leftArr, hcomp_assoc, leftArr_leftArr,
      leftArr_id, rightArr_unit, hcomp_id, id_hcomp, D.tensor_assoc, D.tensor_unit]

end Words

variable {A}

/-- **The image** of a coherent algebroid under a strict functor is coherent. -/
theorem IsCoherent.map (h : A.IsCoherent) (Φ : LinearGrayCat.Functor D D') :
    (A.map Φ).IsCoherent where
  pentagon g h' l m n := by
    obtain ⟨p, q, h₁, h₂⟩ := A.exists_isOver_pentagon g h' l m n Φ
    exact h₁.map_eq h₂ (h.pentagon g h' l m n)
  exists_unit l := by
    obtain ⟨η, ρ, h₁, h₂, h₃⟩ := h.exists_unit l
    obtain ⟨η', e⟩ : ∃ η' : D'.unit 0 ⟶ (A.map Φ).obj l l, mapArr (Φ.fn 0 0) (arr η) = arr η' :=
      ⟨castArr (((Φ.fn 0 0).map _ _).obj η) (Φ.obj_unit 0) rfl, (arr_castArr _ _ _).symm⟩
    refine ⟨η', fun g => mapCell (Φ.fn 0 0) (ρ g), fun g => ⟨?_, ?_, ?_⟩, fun g h' => ?_,
      fun g => ?_⟩
    · exact (congrArg (mapArr (Φ.fn 0 0)) (h₁ g).1).trans ((mapArr_hcomp _
        (A.mul_left g l l).symm).trans (congrArg (hcomp · _) ((mapArr_leftArr Φ _ _).trans
          (congrArg (leftArr D' _) e))))
    · exact (congrArg (mapArr (Φ.fn 0 0)) (h₁ g).2.1).trans (mapArr_id _ _)
    · have := (h₁ g).2.2
      exact inferInstanceAs (IsIso (((Φ.fn 0 0).map _ _).map (ρ g).hom))
    · obtain ⟨p, q, h₄, h₅⟩ := A.exists_isOver_unit g h' Φ (η := arr η) ⟨rfl, rfl⟩
        fun g => ⟨(h₁ g).1, (h₁ g).2.1⟩
      rw [e] at h₄ h₅
      exact h₄.map_eq h₅ (h₂ g h')
    · obtain ⟨c, hc, h₄, h₅⟩ := h₃ g
      refine ⟨mapCell (Φ.fn 0 0) c, inferInstanceAs (IsIso (((Φ.fn 0 0).map _ _).map c.hom)),
        (congrArg (mapArr (Φ.fn 0 0)) h₄).trans (mapArr_id _ _), ?_⟩
      exact (congrArg (mapArr (Φ.fn 0 0)) h₅).trans ((mapArr_hcomp _
        (A.mul_left l l g).symm).trans (congrArg (hcomp · _) ((mapArr_rightArr Φ _ _).trans
          (congrArg (rightArr D' _) e))))

/-- An algebroid with a **coherent image** is coherent, if the functor is surjective on 1-morphisms
and fully faithful on 2-morphisms. -/
theorem IsCoherent.of_map {Φ : LinearGrayCat.Functor D D'}
    (hΦ : ∀ x y, ((Φ.fn 0 0).map x y).IsEquivalence)
    (hs : ∀ x y, Function.Surjective ((Φ.fn 0 0).map x y).obj) (h : (A.map Φ).IsCoherent) :
    A.IsCoherent where
  pentagon g h' l m n := by
    obtain ⟨p, q, h₁, h₂⟩ := A.exists_isOver_pentagon g h' l m n Φ
    exact h₁.eq_of_map hΦ h₂ (h.pentagon g h' l m n)
  exists_unit l := by
    obtain ⟨η', ρ', h₁, h₂, h₃⟩ := h.exists_unit l
    obtain ⟨η, e⟩ : ∃ η : D.unit 0 ⟶ A.obj l l, mapArr (Φ.fn 0 0) (arr η) = arr η' := by
      obtain ⟨η, h⟩ := hs (D.unit 0) (A.obj l l) (castArr η' (Φ.obj_unit 0).symm rfl)
      exact ⟨η, (congrArg arr h).trans (arr_castArr _ _ _)⟩
    have hl (g : G) : (leftArr D (A.obj g l) (arr η)).right = (A.mul g l l).left :=
      (A.mul_left g l l).symm
    have hr (g : G) : (rightArr D (A.obj l g) (arr η)).right = (A.mul l l g).left :=
      (A.mul_left l l g).symm
    have key (g : G) := exists_mapCell_eq (Φ.fn 0 0) hΦ (c := ρ' g)
      (p := hcomp (leftArr D (A.obj g l) (arr η)) (A.mul g l l)) (q := idArr (A.obj g l))
      ((left_hcomp _ _).trans (D.tensor_unit _)) ((right_hcomp (hl g)).trans (A.mul_right g l l))
      ((h₁ g).1.trans (by rw [mapArr_hcomp _ (hl g), mapArr_leftArr, e]; rfl))
      ((h₁ g).2.1.trans (mapArr_id _ _).symm)
    choose ρ hρ hρ' hρ'' using key
    obtain rfl : (fun g => mapCell (Φ.fn 0 0) (ρ g)) = ρ' := funext hρ''
    have iso {c : Cell (D.hom 0 0)} (h : IsIso (mapCell (Φ.fn 0 0) c).hom) : IsIso c.hom :=
      have := hΦ c.src c.tgt
      (isIso_iff_of_reflects_iso _ ((Φ.fn 0 0).map _ _)).1 h
    refine ⟨η, ρ, fun g => ⟨hρ g, hρ' g, iso (h₁ g).2.2⟩, fun g h' => ?_, fun g => ?_⟩
    · obtain ⟨p, q, h₄, h₅⟩ := A.exists_isOver_unit g h' Φ (η := arr η) ⟨rfl, rfl⟩
        fun g => ⟨hρ g, hρ' g⟩
      rw [e] at h₄ h₅
      exact h₄.eq_of_map hΦ h₅ (h₂ g h')
    · obtain ⟨c', hc, h₄, h₅⟩ := h₃ g
      obtain ⟨c, hc₁, hc₂, rfl⟩ := exists_mapCell_eq (Φ.fn 0 0) hΦ (c := c')
        (p := hcomp (rightArr D (A.obj l g) (arr η)) (A.mul l l g)) (q := idArr (A.obj l g))
        ((left_hcomp _ _).trans (D.unit_tensor _)) ((right_hcomp (hr g)).trans (A.mul_right l l g))
        (h₅.trans (by rw [mapArr_hcomp _ (hr g), mapArr_rightArr, e]; rfl))
        (h₄.trans (mapArr_id _ _).symm)
      exact ⟨c, iso hc, hc₂, hc₁⟩

end FurtherProofs.MultifusionClassification.Algebroid
