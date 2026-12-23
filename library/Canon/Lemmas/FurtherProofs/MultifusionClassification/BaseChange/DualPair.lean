/-
Strict functors of linear Gray categories preserve duals, and equivalences reflect them.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.FunctorCells

/-!
# Strict functors and duals

## Main results

* `FurtherProofs.MultifusionClassification.isDualPair_map`: strict functors of linear Gray
  categories preserve dual pairs.
* `FurtherProofs.MultifusionClassification.isDualPair_of_map`: those that are equivalences on
  1-morphisms reflect them.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι}
  (Φ : LinearGrayCat.Functor D D') {i j : ι}

/-- **Strict functors preserve dual pairs.** -/
theorem isDualPair_map {x : D.hom i j} {y : D.hom j i} (h : D.IsDualPair x y) :
    D'.IsDualPair (Φ.obj i j x) (Φ.obj j i y) := by
  obtain ⟨ev, coev, ⟨a⟩, ⟨b⟩⟩ := h
  refine ⟨castArr (((Φ.fn j j).map _ _).obj ev) (Φ.obj_tensor y x) (Φ.obj_unit j),
    castArr (((Φ.fn i i).map _ _).obj coev) (Φ.obj_unit i) (Φ.obj_tensor x y),
    ⟨castIso (((Φ.fn i j).map _ _).mapIso a) ?_ ?_⟩,
    ⟨castIso (((Φ.fn j i).map _ _).mapIso b) ?_ ?_⟩⟩
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc x y x), mapArr_rightArr, mapArr_leftArr]
  · exact congrArg arr ((Φ.fn i j).map_id x)
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc y x y).symm, mapArr_rightArr, mapArr_leftArr]
  · exact congrArg arr ((Φ.fn j i).map_id y)

/-- **Strict functors that are equivalences on 1-morphisms reflect dual pairs.** -/
theorem isDualPair_of_map (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) {x : D.hom i j}
    {y : D.hom j i} (h : D'.IsDualPair (Φ.obj i j x) (Φ.obj j i y)) : D.IsDualPair x y := by
  obtain ⟨ev, coev, ⟨a⟩, ⟨b⟩⟩ := h
  let F₁ := (Φ.fn j j).map (D.tensor y x) (D.unit j)
  let F₂ := (Φ.fn i i).map (D.unit i) (D.tensor x y)
  obtain ⟨ev', ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F₁)
    (castArr ev (Φ.obj_tensor y x).symm (Φ.obj_unit j).symm)
  obtain ⟨coev', ⟨c⟩⟩ := Functor.EssSurj.mem_essImage (F := F₂)
    (castArr coev (Φ.obj_unit i).symm (Φ.obj_tensor x y).symm)
  let e' : castArr (F₁.obj ev') (Φ.obj_tensor y x) (Φ.obj_unit j) ≅ ev :=
    castIso e (by simp) (by simp)
  let c' : castArr (F₂.obj coev') (Φ.obj_unit i) (Φ.obj_tensor x y) ≅ coev :=
    castIso c (by simp) (by simp)
  refine ⟨ev', coev', ⟨((Φ.fn i j).map x x).preimageIso (castIso (whiskerLeftIso _
    (whiskerRightIso (((D'.right _).map _ _).mapIso c') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _
      (whiskerRightIso (((D'.left _).map _ _).mapIso e') _))) ≪≫ a) ?_ ?_)⟩,
    ⟨((Φ.fn j i).map y y).preimageIso (castIso (whiskerLeftIso _
    (whiskerRightIso (((D'.left _).map _ _).mapIso c') _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _
      (whiskerRightIso (((D'.right _).map _ _).mapIso e') _))) ≪≫ b) ?_ ?_)⟩⟩
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc x y x), mapArr_rightArr, mapArr_leftArr]
    rfl
  · exact (congrArg arr ((Φ.fn i j).map_id x)).symm
  · simp
    rw [mapArr_hcomp _ (D.tensor_assoc y x y).symm, mapArr_rightArr, mapArr_leftArr]
    rfl
  · exact (congrArg arr ((Φ.fn j i).map_id y)).symm

end FurtherProofs.MultifusionClassification
