/-
The algebroid of some frames is coherent.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.RightAction

/-!
# Coherence of the algebroid of some frames

The multiplications of the algebroid of some frames are evaluations of dual pairs, its associators
are their interchanges.  So the pentagon is the naturality of an interchange at another one, and the
coevaluations are units by the zigzags of the dual pairs.

## Main results

* `Algebroid.isCoherent_ofFrames`: the algebroid of some frames is coherent.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

section

variable {B : Type*} [Bicategory B] {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'} {x x' : Cells B}

/-- Whiskering on the left depends only on the 1-morphism with its ends. -/
theorem left_congr (h : arr f = arr f') (h' : x = x') : left f x = left f' x' := by
  cases h
  rw [h']

/-- Whiskering on the right depends only on the 1-morphism with its ends. -/
theorem right_congr (h : arr f = arr f') (h' : x = x') : right f x = right f' x' := by
  cases h
  rw [h']

end

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i a : ι}

/-- The evaluation of a dual pair, with a coevaluation and its zigzags. -/
theorem IsEvaluation.exists_zigzags {x : D.hom i a} {y : D.hom a i}
    {e : Quiver.Total (D.hom a a)} (h : IsEvaluation D x y e) :
    ∃ (ev : D.tensor y x ⟶ D.unit a) (coev : D.unit i ⟶ D.tensor x y) (z : x ⟶ x) (z' : y ⟶ y),
      arr ev = e ∧ arr z = hcomp (rightArr D x (arr coev)) (leftArr D x e) ∧
        arr z' = hcomp (leftArr D y (arr coev)) (rightArr D y e) ∧ Nonempty (z ≅ 𝟙 x) ∧
          Nonempty (z' ≅ 𝟙 y) := by
  obtain ⟨ev, coev, rfl, h, h'⟩ := h
  exact ⟨ev, coev, _, _, rfl, by simp, by simp, h, h'⟩

namespace Algebroid

variable (D)

section

variable {G : Type v} {x : G → D.hom i a} {y : G → D.hom a i}
  {ev : ∀ g, D.tensor (y g) (x g) ⟶ D.unit a} {e : G → Quiver.Total (D.hom a a)}
  (he : ∀ g, arr (ev g) = e g)

include he

/-- The naturality of the interchange with an evaluation at an interchange of two evaluations. -/
theorem pentagon_interchange (g h l m n : G) :
    right (leftArr D (x g) (rightArr D (y n) (e m))).hom
        (tensorRight D (D.tensor (x m) (y n)) (tensorLeft D (x g) (tensorRight D (y m)
          (Cells.cross D (e h).hom (e l).hom)))) *
      left (rightArr D (D.tensor (x m) (y n)) (leftArr D (D.tensor (x g) (y h))
          (leftArr D (x h) (rightArr D (y m) (e l))))).hom
        (tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (e h).hom (e m).hom))) *
      right (leftArr D (x g) (rightArr D (y n) (e h))).hom
        (tensorLeft D (D.tensor (x g) (y h)) (tensorLeft D (x h) (tensorRight D (y n)
          (Cells.cross D (e l).hom (e m).hom)))) =
    left (rightArr D (D.tensor (x m) (y n)) (rightArr D (D.tensor (x l) (y m))
          (leftArr D (x g) (rightArr D (y l) (e h))))).hom
        (tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (e l).hom (e m).hom))) *
      right (leftArr D (x g) (rightArr D (y n) (e l))).hom
        (Cells.cross D (leftArr D (x g) (rightArr D (y l) (e h))).hom
          (leftArr D (x l) (rightArr D (y n) (e m))).hom) *
      left (leftArr D (D.tensor (x g) (y h)) (leftArr D (D.tensor (x h) (y l))
          (leftArr D (x l) (rightArr D (y n) (e m))))).hom
        (tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (e h).hom (e l).hom))) := by
  obtain rfl : e = fun g => arr (ev g) := funext fun g => (he g).symm
  have H := Cells.cross_natural_right D (ev h) (D.interchange (ev l) (ev m)).hom
  rw [Cells.cross_comp_right, Cells.cross_comp_right] at H
  have H' := congrArg (fun t => tensorLeft D (x g) (tensorRight D (y n) t)) H
  simp only [map_mul, Cells.cross, Cells.mapFun_cell, Cells.mapFun_left, Cells.mapFun_right] at H'
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (right_congr ?_ ?_) (left_congr ?_ ?_))
    (right_congr ?_ ?_)).trans (H'.symm.trans ((mul_assoc _ _ _).symm.trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (left_congr ?_ ?_) (right_congr ?_ ?_))
        (left_congr ?_ ?_)).symm))
  · change leftArr D (x g) (rightArr D (y n) (arr (ev m))) = leftArr D (x g) (rightArr D (y n)
      (leftArr D (D.unit a) (leftArr D (D.unit a) (arr (ev m)))))
    rw [leftArr_unit, leftArr_unit]
  · change _ = tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (ev h)
      (((D.right (D.tensor (y m) (x m))).map _ _).obj (ev l))))
    simp only [← Cells.tensorRight_cross, Cells.tensorRight_tensor, Cells.tensorLeft_tensorRight]
  · change rightArr D _ (leftArr D _ (leftArr D _ (rightArr D _ _))) =
      leftArr D (x g) (rightArr D (y n) (leftArr D (D.tensor (y h) (x h))
        (rightArr D (D.tensor (y m) (x m)) (arr (ev l)))))
    simp only [leftArr_rightArr, leftArr_leftArr, rightArr_rightArr, D.tensor_assoc]
  · change _ = tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (ev h)
      (((D.left (D.unit a)).map _ _).obj (ev m))))
    exact congrArg (fun p => tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (ev h) p.hom)))
      (leftArr_unit D (arr (ev m))).symm
  · change leftArr D (x g) (rightArr D (y n) (arr (ev h))) = leftArr D (x g) (rightArr D (y n)
      (rightArr D (D.tensor (D.unit a) (D.unit a)) (arr (ev h))))
    rw [D.tensor_unit, rightArr_unit]
  · change _ = tensorLeft D (x g) (tensorRight D (y n) (tensorLeft D (D.tensor (y h) (x h))
      (Cells.cross D (ev l) (ev m))))
    simp only [Cells.tensorLeft_tensor, Cells.tensorLeft_tensorRight]
  · change rightArr D _ (rightArr D _ (leftArr D _ (rightArr D _ _))) =
      leftArr D (x g) (rightArr D (y n) (rightArr D (D.tensor (D.tensor (y l) (x l))
        (D.tensor (y m) (x m))) (arr (ev h))))
    simp only [leftArr_rightArr, rightArr_rightArr, D.tensor_assoc]
  · change _ = tensorLeft D (x g) (tensorRight D (y n) (tensorLeft D (D.unit a)
      (Cells.cross D (ev l) (ev m))))
    rw [Cells.tensorLeft_unit]
  · change leftArr D (x g) (rightArr D (y n) (arr (ev l))) = leftArr D (x g) (rightArr D (y n)
      (leftArr D (D.unit a) (rightArr D (D.unit a) (arr (ev l)))))
    rw [leftArr_unit, rightArr_unit]
  · change _ = tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (ev h)
      (((D.left (D.tensor (y l) (x l))).map _ _).obj (ev m))))
    refine (Cells.tensorLeft_cross D _ _ _).symm.trans (congrArg (tensorLeft D (x g))
      ((Cells.cross_middle D _ _ _).trans (Eq.trans ?_ (Cells.tensorRight_cross D _ _ _).symm)))
    exact congrArg (fun p => Cells.cross D (ev h) p.hom) ((leftArr_leftArr D _ _ _).trans
      (leftArr_rightArr D _ _ (arr (ev m))))
  · change leftArr D _ (leftArr D _ (leftArr D _ (rightArr D _ _))) =
      leftArr D (x g) (rightArr D (y n) (leftArr D (D.tensor (y h) (x h))
        (leftArr D (D.tensor (y l) (x l)) (arr (ev m)))))
    simp only [leftArr_rightArr, leftArr_leftArr, D.tensor_assoc]
  · change _ = tensorLeft D (x g) (tensorRight D (y n) (Cells.cross D (ev h)
      (((D.right (D.unit a)).map _ _).obj (ev l))))
    rw [← Cells.tensorRight_cross, Cells.tensorRight_unit]

/-- The naturality of the interchange with an evaluation at a zigzag. -/
theorem unit_interchange {l : G} (η : D.unit i ⟶ D.tensor (x l) (y l)) {z : y l ⟶ y l}
    (hz : arr z = hcomp (leftArr D (y l) (arr η)) (rightArr D (y l) (e l))) (ζ : z ≅ 𝟙 (y l))
    (g h : G) :
    left (leftArr D (D.tensor (x g) (y h)) (leftArr D (D.tensor (x h) (y l)) (arr η))).hom
        (tensorLeft D (x g) (tensorRight D (y l) (Cells.cross D (e h).hom (e l).hom))) *
      right (leftArr D (x g) (rightArr D (y l) (e h))).hom
        (tensorLeft D (D.tensor (x g) (y h)) (tensorLeft D (x h) (Cells.cell ζ.hom))) =
    right (leftArr D (x g) (rightArr D (y l) (e l))).hom
        (Cells.crossInv D (leftArr D (x g) (rightArr D (y l) (e h))).hom η) *
      left (leftArr D (x g) (rightArr D (y l) (e h))).hom
        (tensorLeft D (x g) (Cells.cell ζ.hom)) := by
  obtain rfl : e = fun g => arr (ev g) := funext fun g => (he g).symm
  have e₁ : y l = D.tensor (y l) (D.unit i) := (D.tensor_unit (y l)).symm
  have e₂ : y l = D.tensor (D.unit a) (y l) := (D.unit_tensor (y l)).symm
  obtain ⟨p, hp⟩ : ∃ p : D.tensor (y l) (D.unit i) ⟶ D.tensor (D.tensor (y l) (x l)) (y l),
      arr p = leftArr D (y l) (arr η) :=
    ⟨castArr (((D.left (y l)).map _ _).obj η) rfl (D.tensor_assoc _ _ _).symm, arr_castArr _ _ _⟩
  obtain ⟨ζ', hζ⟩ : ∃ ζ' : p ≫ ((D.right (y l)).map _ _).obj (ev l) ≅ castArr (𝟙 (y l)) e₁ e₂,
      Cells.cell ζ'.hom = Cells.cell ζ.hom :=
    ⟨castIso ζ (by rw [hz, arr_comp_eq, hp]; rfl) (arr_castArr _ _ _).symm,
      ModuleHom.cell_of_cell (cell_castIso_hom _ _ _)⟩
  have H := Cells.cross_natural_right D (ev h) ζ'.hom
  have h₁ : Cells.cross D (ev h) (castArr (𝟙 (y l)) e₁ e₂) = 1 :=
    (congrArg (fun t => Cells.cross D (ev h) t.hom) (arr_castArr _ _ _)).trans
      (Cells.cross_id_right D _ _)
  rw [Cells.cross_comp_right, h₁, mul_one] at H
  have H' := congrArg (fun t => tensorLeft D (x g) t) H
  simp only [map_mul, Cells.cross, Cells.mapFun_cell, Cells.mapFun_left, Cells.mapFun_right] at H'
  have h₂ : Cells.crossInv D (leftArr D (x g) (rightArr D (y l) (arr (ev h)))).hom η =
      tensorLeft D (x g) (Cells.crossInv D (ev h) p) :=
    (Cells.tensorLeft_crossInv D _ _ _).symm.trans (congrArg (tensorLeft D (x g))
      ((Cells.crossInv_middle D _ _ _).trans
        (congrArg (fun t => Cells.crossInv D (ev h) t.hom) hp.symm)))
  have key {M : Type _} [Monoid M] {c t t₁ t₂ t₃ : M} (ht : t = t₁ * t₂ * t₃) (hc : c * t₁ = 1) :
      t₂ * t₃ = c * t := by
    rw [ht, ← mul_assoc, ← mul_assoc, hc, one_mul]
  refine (congrArg₂ (· * ·) (left_congr ?_ ?_) (right_congr ?_ ?_)).trans ((key H' ?_).trans
    (congrArg (_ * ·) (left_congr ?_ ?_)))
  · change leftArr D _ (leftArr D _ (arr η)) =
      leftArr D (x g) (leftArr D (D.tensor (y h) (x h)) (arr p))
    simp only [hp, leftArr_leftArr, D.tensor_assoc]
  · change _ = tensorLeft D (x g) (Cells.cross D (ev h) (((D.right (y l)).map _ _).obj (ev l)))
    rw [Cells.tensorRight_cross]
  · change leftArr D (x g) (rightArr D (y l) (arr (ev h))) =
      leftArr D (x g) (rightArr D (D.tensor (D.unit a) (y l)) (arr (ev h)))
    rw [D.unit_tensor]
  · change _ = tensorLeft D (x g) (tensorLeft D (D.tensor (y h) (x h)) (Cells.cell ζ'.hom))
    simp only [hζ, Cells.tensorLeft_tensor]
  · rw [h₂]
    refine (congrArg (_ * ·) (right_congr (f' := (leftArr D (x g) (rightArr D (y l)
      (arr (ev l)))).hom) ?_ rfl)).trans ?_
    · change leftArr D (x g) (leftArr D (D.unit a) (rightArr D (y l) (arr (ev l)))) =
        leftArr D (x g) (rightArr D (y l) (arr (ev l)))
      rw [leftArr_unit]
    · refine (map_mul _ _ _).symm.trans ((congrArg _ ((map_mul _ _ _).symm.trans
        (congrArg _ (Cells.crossInv_mul_cross D (ev h) p)))).trans ?_)
      rw [map_one, map_one]
  · change leftArr D (x g) (rightArr D (D.tensor (y l) (D.unit i)) (arr (ev h))) =
      leftArr D (x g) (rightArr D (y l) (arr (ev h)))
    rw [D.tensor_unit]
  · change tensorLeft D (x g) (tensorLeft D (D.unit a) (Cells.cell ζ'.hom)) = _
    rw [Cells.tensorLeft_unit, hζ]

end

variable {D} {G : Type v} (y : G → Frame D a i)

/-- **The algebroid of some frames** is coherent. -/
theorem isCoherent_ofFrames : (ofFrames D i y).IsCoherent := by
  choose ev coev z z' he hz hz' ζ ζ' using fun g => (y g).isEvaluation.exists_zigzags
  refine ⟨pentagon_interchange D he, fun l => ?_⟩
  obtain ⟨ζ⟩ := ζ l
  obtain ⟨ζ'⟩ := ζ' l
  have e₁ : (leftArr D (y l).obj (arr (coev l))).right = (rightArr D (y l).obj (y l).ev).left := by
    rw [← he]
    exact (D.tensor_assoc _ _ _).symm
  have e₂ : (rightArr D (y l).dual (arr (coev l))).right =
      (leftArr D (y l).dual (y l).ev).left := by
    rw [← he]
    exact D.tensor_assoc _ _ _
  refine ⟨coev l, fun g => leftCell D (y g).dual (cell ζ'.hom), fun g => ⟨?_, leftArr_id D _ _,
    inferInstanceAs (IsIso (((D.left (y g).dual).map _ _).map ζ'.hom))⟩,
    unit_interchange D he (coev l) (hz' l) ζ', fun g => ⟨rightCell D (y g).obj (cell ζ.hom),
      inferInstanceAs (IsIso (((D.right (y g).obj).map _ _).map ζ.hom)), rightArr_id D _ _, ?_⟩⟩
  · refine (congrArg (leftArr D (y g).dual) (hz' l)).trans ((leftArr_hcomp_of D _ e₁).trans ?_)
    exact congrArg (hcomp · _) (leftArr_leftArr D _ _ _)
  · refine (congrArg (rightArr D (y g).obj) (hz l)).trans ((rightArr_hcomp_of D _ e₂).trans ?_)
    exact congrArg₂ hcomp (rightArr_rightArr D _ _ _) (leftArr_rightArr D _ _ _).symm

end Algebroid

end FurtherProofs.MultifusionClassification
