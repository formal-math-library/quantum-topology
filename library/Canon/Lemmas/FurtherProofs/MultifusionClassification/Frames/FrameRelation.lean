/-
The relation between a linear Gray category with frames and free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ExistsTwoImage
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.TwoImages
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordCorner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.AdjointDuals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Contexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Strict

/-!
# Frames and free left modules

Let the objects of a linear Gray category have frames over one of them, and let a strict functor
send these to some algebroids. Then the linear Gray category is related to that of words of free
left modules over the algebroids: objects belong together if they have a common name, and morphisms
if they have the same values at the frames.

## Main definitions

* `frameRelation hy P`: the relation.

## Main results

* `frameRelation_hasDuals`: objects with a name have duals with a name.
* `frameRelation_corner`: the members of a pair have the same image over the object of the frames.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Algebroid
open Cells (tensorLeft tensorRight mapFun)

/-! ### Duals -/

section

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}
  (hD : ∀ {i j : ι} {x y : D.hom i j} (f : x ⟶ y), HasAdjoints f) {x : D.hom i j} {y : D.hom j i}

include hD

/-- If all 1-morphisms have adjoints, then those of dual pairs do. -/
theorem isAdjointPair_of_isDualPair (h : D.IsDualPair x y) : IsAdjointPair x y := by
  obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 h
  exact ⟨ev, coev, h, hD ev, hD coev⟩

/-- If all 1-morphisms have adjoints, then the members of dual pairs may be exchanged. -/
theorem isAdjointPair_symm (h : IsAdjointPair x y) : IsAdjointPair y x := by
  obtain ⟨ev, coev, h, he, hc⟩ := h
  obtain ⟨ev', ⟨a⟩⟩ := he.1
  obtain ⟨coev', ⟨b⟩⟩ := hc.1
  exact ⟨coev', ev', (ArrowClasses.isDual_reverse_iff a b).1 h, hD _, hD _⟩

end

/-- 2-morphisms are equal, with their ends, if the elements they give are. -/
theorem cell_eq_of_arr {B : Type*} [Bicategory B] {a b a' b' : B} {f f' : a ⟶ b} {g g' : a' ⟶ b'}
    {η : f ⟶ f'} {κ : g ⟶ g'} (h : arr f = arr g) (h' : arr f' = arr g')
    (e : Cells.cell η = Cells.cell κ) : GrayCategories.cell η = GrayCategories.cell κ := by
  cases h
  obtain rfl := eq_of_arr h'
  exact congrArg GrayCategories.cell (Cells.cell_injective e)

/-! ### The relation -/

variable {k : Type w} [Field k] {ι : Type} {W : LinearGrayCat.{w, u} k ι} {o : ι}
  {D : LinearGrayCat.{w, u} k (Fin 1)} {θ : (W.reindex fun _ => o) ⟶ D} {G : ι → Type u}
  {y : ∀ i, G i → Frame W i o} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

/-- **The relation** between a linear Gray category with frames and free left modules: objects
belong together if they have a common name, and morphisms if they have the same values at the
frames. -/
def frameRelation (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (P : (moduleFamily hA).FunctorClass) : GrayRelation W P.gray where
  P := framePredicates θ y hA P
  unit := .one
  tensor a b := a.mem.tensor hy b.mem
  one_id a := isImage_id hy a.mem
  one_comp f g := f.mem.comp hy g.mem
  one_left a _ _ f := f.mem.under hy a.mem
  one_right a b c f := f.mem.after hy a.mem b.mem c.mem
  exists_two {_ _ a b} f g η := exists_isImageTwo hy a.mem b.mem f.mem g.mem η
  eq_of_two h h' := h.eq h'
  two_add {_ _ _ _ f g} _ _ _ _ h h' := h.add h' f.mem g.mem
  two_smul {_ _ _ _ f g} c _ _ h := h.smul c f.mem g.mem
  two_id f := isImageTwo_id f.fst f.snd
  two_comp h h' := h.comp h'
  two_whiskerLeft f _ _ _ _ h := h.whiskerLeft f.mem
  two_whiskerRight h g := h.whiskerRight g.mem
  two_left a _ _ _ _ _ _ h := h.under hy a.mem
  two_right a _ _ _ _ _ _ h := h.after hy a.mem
  two_interchange {_ _ _ a a' b b'} f g :=
    isImageTwo_cross hy a.mem a'.mem b.mem b'.mem f.mem g.mem

/-- **Objects with a name have duals with a name**, if all 1-morphisms have adjoints. -/
theorem IsNamed.exists_isAdjointPair
    (hW : ∀ {i j : ι} {x y : W.hom i j} (f : x ⟶ y), HasAdjoints f) (hW' : W.HasDuals)
    {x : W.hom i j} {U : (moduleFamily hA).Fun i j} (h : IsNamed θ y hA x U) :
    ∃ (x' : W.hom j i) (V : (moduleFamily hA).Fun j i),
      IsNamed θ y hA x' V ∧ IsWord hA V ∧ IsAdjointPair x x' := by
  have hy {i : ι} (g : G i) : IsAdjointPair (y i g).dual (y i g).obj := by
    obtain ⟨ev, coev, -, h⟩ := (y i g).isEvaluation
    exact isAdjointPair_of_isDualPair hW ⟨ev, coev, h⟩
  cases h with
  | one =>
    obtain ⟨ev, coev, -, h⟩ := isEvaluation_unit W i
    exact ⟨_, _, .one i, .one i, isAdjointPair_of_isDualPair hW ⟨ev, coev, h⟩⟩
  | word g r h =>
    obtain ⟨⟨r', hr⟩, -⟩ := hW' r
    refine ⟨_, _, .word h r' g, .word _ _ _, ?_⟩
    have h₁ := (isAdjointPair_symm hW (hy g)).tensor
      ((isAdjointPair_of_isDualPair hW hr).tensor (hy h))
    rwa [W.tensor_assoc] at h₁

/-- **The frame relation has duals.** -/
theorem frameRelation_hasDuals (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit)
    (hW : ∀ {i j : ι} {x y : W.hom i j} (f : x ⟶ y), HasAdjoints f) (hW' : W.HasDuals) :
    (frameRelation hy (words hA hG hs)).HasDuals := fun a => by
  obtain ⟨x, V, h, hV, h'⟩ := a.mem.exists_isAdjointPair hW hW'
  exact ⟨⟨⟨x, ⟨V, hV⟩, h⟩, h'.isDualPair⟩, ⟨x, ⟨V, hV⟩, h⟩, (isAdjointPair_symm hW h').isDualPair⟩

/-! ### The object of the frames -/

section

variable {e : G o} (h₁ : (y o e).obj = W.unit o) (h₂ : (y o e).dual = W.unit o)
  {x x' : W.hom o o} {U V : (moduleFamily hA).Fun o o}

include h₁ h₂

/-- 1-morphisms that belong together have the same image over the object of the frames. -/
theorem IsImage.arr_corner {f : x ⟶ x'} {T : ActedFamily.Trans U V} (h : IsImage θ y f T) :
    mapArr (θ.fn 0 0) (arr f) = arr (ModuleHom.app (T.app (e, D.unit 0)) e) := by
  have h₃ := (h.isColumn e).arr_app e
  rw [h₁, h₂, rightArr_unit] at h₃
  exact ((h₃.trans (congrArg (mapArr (θ.fn 0 0)) (leftArr_unit W _)))).symm

/-- 2-morphisms that belong together have the same image over the object of the frames. -/
theorem IsImageTwo.cell_corner {f f' : x ⟶ x'} {T T' : ActedFamily.Trans U V} {η : f ⟶ f'}
    {κ : T ⟶ T'} (h : IsImageTwo θ y η κ) : mapFun (θ.fn 0 0) (Cells.cell η) =
      Cells.cell (ModuleHom.component (ActedFamily.component κ (e, D.unit 0)) e) := by
  have h₃ := h e e
  rw [h₁, h₂, Cells.tensorRight_unit, Cells.tensorLeft_unit] at h₃
  exact h₃.symm

end

/-- **Both members of a pair** have the same image over the object of the frames. -/
theorem frameRelation_corner (hy : ∀ i, A i = (ofFrames W o (y i)).map θ)
    (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) {e : G o} (he : (A o).IsTrivial e)
    (h₁ : (y o e).obj = W.unit o) (h₂ : (y o e).dual = W.unit o) :
    (LinearGrayCat.reindexFunctor fun _ => o).map (frameRelation hy (words hA hG hs)).fstFunctor ≫
      θ = (LinearGrayCat.reindexFunctor fun _ => o).map
        (frameRelation hy (words hA hG hs)).sndFunctor ≫ cornerFunctor hA hG hs he :=
  GrayCategories.functor_ext fun {i j x y p q} α => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact cell_eq_of_arr (p.mem.arr_corner h₁ h₂) (q.mem.arr_corner h₁ h₂)
      (IsImageTwo.cell_corner h₁ h₂ (GrayRelation.two_second α))

end FurtherProofs.MultifusionClassification
