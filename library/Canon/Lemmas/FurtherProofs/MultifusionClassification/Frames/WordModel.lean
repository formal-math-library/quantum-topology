/-
Free left modules are a model of the representations of algebroids.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.NameMaps
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.RealizedContexts

/-!
# Free left modules as a model of representations

The linear Gray category of words of free left modules over some algebroids is a representation of
these algebroids.  It is related to all others, as they have frames for the elements of the
algebroids.  So it is a model of the representations.

## Main definitions

* `wordRepresentation m`: free left modules as a representation of `m`.
* `Representation.frames`: the frames of a representation, with the trivial one.
* `wordModel m`: free left modules as a model of the representations of `m`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid

section

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

/-- Images do not depend on the names of the ends. -/
theorem IsImage.of_arr {P : (moduleFamily hA).FunctorClass} {x x' : W.hom i j} {f : x ⟶ x'}
    {F F' F₁ F₁' : P.functors i j} {T : F ⟶ F'} {T₁ : F₁ ⟶ F₁'} (e : arr T = arr T₁)
    (h : IsImage θ y (U := F.1) (V := F'.1) f T) :
    IsImage θ y (U := F₁.1) (V := F₁'.1) f T₁ := by
  cases e
  exact h

/-- The evaluation of a frame and the evaluations of free left modules have the same values. -/
theorem isImage_eval (hy : ∀ i, A i = (ofFrames W o (y i)).map θ) (g : G i) {r : D.hom 0 0}
    (hr : r = D.unit 0) : IsImage θ y (y i g).eval (evalTrans hA g hr) where
  isColumn l := by
    rw [(y i g).arr_eval]
    exact (isColumn_evaluation hy l g).of_arr (hA := hA) (arr_evalApp (hA i) g hr _).symm
  cell_nat l m g' := by
    refine (mapFun_evalAppNat (hA i) g hr (evaluation (hA i) (l, D.unit 0) m) g').trans
      (((isColumn_evaluation (hA := hA) hy l m).cell_nat g' g).trans ?_)
    rw [← (y i g).arr_eval]

end

variable {k : Type u} [Field k] {n : ℕ} {z : BimoduleContext k 0}
  {m : Fin n → RealizedAlgebroid z}

variable (m) in
/-- **Free left modules** as a representation of some algebroids. -/
noncomputable def wordRepresentation : Representation m where
  context := ⟨pointedCat m, invertibleContext_pointedCat m⟩
  corner := ⟨cornerHom _ _ _ _ (isTrivial_pointed m),
    isWeakEquivalence_unitValueFunctor _ _ _ (isTrivial_pointed m)⟩
  frame j := wordFrame (A := fun i => (pointed m i).toAlgebroid) (i := j.succ) _ _ _
    (isTrivial_pointed m) (m j).isRealized.not_isZero
  toAlgebroid_eq j := eq_map_wordFrame (A := fun i => (pointed m i).toAlgebroid) (i := j.succ)
    _ _ _ (isTrivial_pointed m) (m j).isRealized.not_isZero

namespace Representation

variable (W : Representation m)

/-- The frames of a representation, with the trivial one. -/
def frames : ∀ i, (pointed m i).index → Frame (gray W.context) i 0 :=
  Fin.cases (fun _ => Frame.trivial W.context 0) W.frame

/-- The algebroids of the frames. -/
theorem toAlgebroid_eq_frames (i : Fin (n + 1)) : (pointed m i).toAlgebroid =
    (ofFrames (gray W.context) 0 (W.frames i)).map W.corner.1.functor := by
  revert i
  exact Fin.cases (trivial_eq_map W.context 0 W.corner.1.functor) W.toAlgebroid_eq

/-- Morphisms of representations preserve frames. -/
theorem preservesFrames {V W : Representation m} (f : V ⟶ W) :
    PreservesFrames f.hom.1.functor V.corner.1.functor W.corner.1.functor V.frames W.frames where
  map_corner := congrArg (fun x => x.1.functor) f.map_corner
  map_frame := Fin.cases (fun _ => Prod.ext (f.hom.1.functor.obj_unit 0)
    (Prod.ext (f.hom.1.functor.obj_unit 0) ((mapArr_id _ _).trans
      (congrArg idArr (f.hom.1.functor.obj_unit 0)))))
        fun j g => congrArg Subtype.val (f.map_frame j g)

/-- The relation between a representation and free left modules. -/
def rel : GrayRelation (gray W.context) (gray (wordRepresentation m).context) :=
  frameRelation W.toAlgebroid_eq_frames (words _ _ _)

/-- The frames and the free left modules have a common name. -/
theorem isNamed_frame (j : Fin n) (g : (m j).index) :
    W.rel.obj (W.frame j g).obj ((wordRepresentation m).frame j g).obj := by
  have h := IsNamed.word (θ := W.corner.1.functor) (y := W.frames)
    (hA := fun i => (pointed m i).isRealized.isCoherent) (i := j.succ) (j := 0) g
      ((gray W.context).unit 0) PUnit.unit
  have e : (gray W.context).tensor (W.frames j.succ g).obj ((gray W.context).tensor
      ((gray W.context).unit 0) ((gray W.context).unit 0)) = (W.frame j g).obj := by
    rw [(gray W.context).tensor_unit, (gray W.context).tensor_unit]
    rfl
  have e' : W.corner.1.functor.obj 0 0 ((gray W.context).unit 0) = (gray z).unit 0 :=
    W.corner.1.functor.obj_unit 0
  rw [e'] at h
  exact (congrArg (fun x => IsNamed W.corner.1.functor W.frames _ x _) e).mp h

/-- The duals of the frames and the values of free left modules have a common name. -/
theorem isNamed_dual (j : Fin n) (g : (m j).index) :
    W.rel.obj (W.frame j g).dual ((wordRepresentation m).frame j g).dual := by
  have h := IsNamed.word (θ := W.corner.1.functor) (y := W.frames)
    (hA := fun i => (pointed m i).isRealized.isCoherent) (i := 0) (j := j.succ) PUnit.unit
      ((gray W.context).unit 0) g
  have e : (gray W.context).tensor ((gray W.context).unit 0) ((gray W.context).tensor
      ((gray W.context).unit 0) (W.frames j.succ g).dual) = (W.frame j g).dual := by
    rw [(gray W.context).unit_tensor, (gray W.context).unit_tensor]
    rfl
  have e' : W.corner.1.functor.obj 0 0 ((gray W.context).unit 0) = (gray z).unit 0 :=
    W.corner.1.functor.obj_unit 0
  rw [e'] at h
  exact (congrArg (fun x => IsNamed W.corner.1.functor W.frames _ x _) e).mp h

/-- 1-morphisms over the object `0` that belong together have equal images. -/
theorem arr_corner {a b : W.rel.P.Obj 0 0} (p : PairPredicates.Hom a b) :
    arr ((W.cornerFun.map _ _).obj p.fst) =
      arr (((wordRepresentation m).cornerFun.map _ _).obj p.snd) :=
  IsImage.arr_corner (θ := W.corner.1.functor) (y := W.frames) (U := a.snd.1) (V := b.snd.1)
    (hA := fun i => (pointed m i).isRealized.isCoherent) (e := PUnit.unit) rfl rfl p.mem

/-- 2-morphisms over the object `0` that belong together have equal images. -/
theorem cell_corner {a b : W.rel.P.Obj 0 0} {p q : PairPredicates.Hom a b} {η : p.fst ⟶ q.fst}
    {κ : p.snd ⟶ q.snd} (h : W.rel.two η κ) : GrayCategories.cell ((W.cornerFun.map _ _).map η) =
      GrayCategories.cell (((wordRepresentation m).cornerFun.map _ _).map κ) :=
  cell_eq_of_arr (W.arr_corner p) (W.arr_corner q)
    (IsImageTwo.cell_corner (θ := W.corner.1.functor) (y := W.frames) (U := a.snd.1) (V := b.snd.1)
      (hA := fun i => (pointed m i).isRealized.isCoherent) (e := PUnit.unit) rfl rfl h)

end Representation

/-- **Free left modules are a model** of the representations of `m`. -/
noncomputable def wordModel (m : Fin n → RealizedAlgebroid z) : RepresentationModel m where
  base := wordRepresentation m
  rel W := W.rel
  map_obj f _ _ a := a.mem.map (Representation.preservesFrames f)
  map_one f _ _ _ _ p := p.mem.map (Representation.preservesFrames f)
  map_two f _ _ _ _ _ _ _ _ h := h.map (Representation.preservesFrames f)
  exists_one W _ _ a b p := exists_isImage W.toAlgebroid_eq_frames a.mem b.mem p
  exists_dual W _ _ a := frameRelation_hasDuals W.toAlgebroid_eq_frames _ _
    W.context.isInvertible.hasAdjoints W.context.isInvertible.hasDuals a
  obj_frame W := W.isNamed_frame
  obj_dual W := W.isNamed_dual
  one_eval W j g := by
    have h := isImage_eval (i := j.succ) W.toAlgebroid_eq_frames g
      (hA := fun i => (pointed m i).isRealized.isCoherent)
      (tensor_wordObject_eq (A := fun i => (pointed m i).toAlgebroid) (o := 0) (e := PUnit.unit)
        (isTrivial_pointed m))
    exact IsImage.of_arr (f := (W.frames j.succ g).eval) (F := wordObject _ _ _ _ _ _)
      (F' := (gray (wordRepresentation m).context).unit _)
        ((wordRepresentation m).frame j g).arr_eval.symm h
  corner_eq W _ _ _ _ _ _ h := W.cell_corner h

end FurtherProofs.MultifusionClassification
