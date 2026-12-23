/-
Operations on the pure tensors of a relative tensor product.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.TwoMorphisms

/-!
# Operations on pure tensors

Composition and whiskering of the pure tensors of a relative tensor product in words of 2-morphisms.
Moving a morphism of `E` from one factor to the other is compatible with these operations, which
satisfy the laws of a 2-category up to such moves.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct)
open MonoidalCategory (tensorObj tensorUnit)

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X D : CentralCat.{w, u} k ι E}
  {i j l m : ι} {O P Q R S : Pair X D i j}

namespace PureTensor

section Words

variable {p q r t : PairHom P Q}

theorem cell_ofPair_fst (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) :
    cell (ofPair a b).fst = cell a * left q.fst (cell (actUnit X Q.fst).hom) := by
  rw [ofPair, cell_comp, cell_comp, cell_rightUnitor_inv, one_mul, left_cell]

theorem cell_ofPair_snd (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) :
    cell (ofPair a b).snd = right p.snd (cell (actUnit D P.snd).inv) * cell b := by
  rw [ofPair, cell_comp, cell_comp, cell_leftUnitor_hom, one_mul, right_cell]

theorem cell_comp_fst (a : PureTensor p q) (b : PureTensor q r) : cell (a.comp b).fst =
    cell a.fst * right (act X Q.fst a.coeff) (cell b.fst) *
      left r.fst (cell (actTensor X Q.fst b.coeff a.coeff).hom) := by
  rw [comp, cell_comp, cell_comp, cell_comp, cell_associator_hom, one_mul, left_cell, right_cell,
    mul_assoc]

theorem cell_comp_snd (a : PureTensor p q) (b : PureTensor q r) : cell (a.comp b).snd =
    right p.snd (cell (actTensor D P.snd b.coeff a.coeff).inv) *
      left (act D P.snd b.coeff) (cell a.snd) * cell b.snd := by
  rw [comp, cell_comp, cell_comp, cell_comp, cell_associator_hom, one_mul, left_cell, right_cell,
    mul_assoc]

theorem cell_whiskerLeft_fst (o : PairHom O P) (a : PureTensor p q) :
    cell (a.whiskerLeft o).fst = left o.fst (cell a.fst) := by
  rw [whiskerLeft, cell_comp, cell_associator_inv, mul_one, left_cell]

theorem cell_whiskerLeft_snd (o : PairHom O P) (a : PureTensor p q) :
    cell (a.whiskerLeft o).snd =
      right p.snd (cell (pass D a.coeff o.snd).hom) * left o.snd (cell a.snd) := by
  rw [whiskerLeft, cell_comp, cell_comp, cell_comp, cell_associator_inv, cell_associator_hom,
    one_mul, one_mul, left_cell, right_cell]

theorem cell_whiskerRight_fst (a : PureTensor p q) (r : PairHom Q R) :
    cell (a.whiskerRight r).fst =
      right r.fst (cell a.fst) * left q.fst (cell (pass X a.coeff r.fst).hom) := by
  rw [whiskerRight, cell_comp, cell_comp, cell_comp, cell_associator_inv, cell_associator_hom,
    one_mul, mul_one, left_cell, right_cell]

theorem cell_whiskerRight_snd (a : PureTensor p q) (r : PairHom Q R) :
    cell (a.whiskerRight r).snd = right r.snd (cell a.snd) := by
  rw [whiskerRight, cell_comp, cell_associator_inv, one_mul, right_cell]

end Words

section Moves

variable {p q r t : PairHom P Q}

theorem Moves.comp {a a' : PureTensor p q} {b b' : PureTensor q r} (h : a.Moves a')
    (h' : b.Moves b') : (a.comp b).Moves (a'.comp b') := by
  obtain ⟨s, h₁, h₂⟩ := h
  obtain ⟨s', h₁', h₂'⟩ := h'
  refine ⟨MonoidalCategory.tensorHom s' s, ?_, ?_⟩
  · have h : left q.fst (actMap X Q.fst s) * right (act X Q.fst a'.coeff) (cell b'.fst) =
      right (act X Q.fst a.coeff) (cell b'.fst) *
        left (r.fst ≫ act X Q.fst b'.coeff) (actMap X Q.fst s) := exchange _ _
    rw [cell_comp_fst, cell_comp_fst, ← h₁, mul_assoc (cell a.fst) (left _ _), h, ← h₁', mul_assoc,
      ← map_mul, ← actTensor_natural]
    simp only [map_mul, left_comp_apply, left_right_apply, mul_assoc]
  · have h : left (act D P.snd b.coeff) (cell a.snd) * right q.snd (actMap D P.snd s') =
      right (act D P.snd a.coeff ≫ p.snd) (actMap D P.snd s') *
        left (act D P.snd b'.coeff) (cell a.snd) := exchange _ _
    rw [cell_comp_snd, cell_comp_snd, ← h₂', mul_assoc (right p.snd _) (left _ (cell a.snd)),
      ← mul_assoc (left _ (cell a.snd)), h, ← h₂, ← mul_assoc, ← mul_assoc, ← map_mul,
      actTensor_inv_natural]
    simp only [map_mul, right_comp_apply, left_right_apply, mul_assoc]

theorem Moves.whiskerLeft (o : PairHom O P) {a a' : PureTensor p q} (h : a.Moves a') :
    (a.whiskerLeft o).Moves (a'.whiskerLeft o) := by
  obtain ⟨s, h₁, h₂⟩ := h
  refine ⟨s, ?_, ?_⟩
  · rw [cell_whiskerLeft_fst, cell_whiskerLeft_fst, ← h₁, map_mul, left_comp_apply]
  · rw [cell_whiskerLeft_snd, cell_whiskerLeft_snd, ← h₂, ← mul_assoc, right_comp_apply, ← map_mul,
      actMap_pass]
    simp only [map_mul, left_right_apply, mul_assoc]

theorem Moves.whiskerRight {a a' : PureTensor p q} (h : a.Moves a') (r : PairHom Q R) :
    (a.whiskerRight r).Moves (a'.whiskerRight r) := by
  obtain ⟨s, h₁, h₂⟩ := h
  refine ⟨s, ?_, ?_⟩
  · rw [cell_whiskerRight_fst, cell_whiskerRight_fst, ← h₁, mul_assoc, left_comp_apply, ← map_mul,
      ← actMap_pass]
    simp only [map_mul, left_right_apply, mul_assoc]
  · rw [cell_whiskerRight_snd, cell_whiskerRight_snd, ← h₂, map_mul, right_comp_apply]

end Moves

section Laws

variable {p p' p'' q q' r t : PairHom P Q}

theorem id_comp (a : PureTensor p q) : ((ofPair (𝟙 p.fst) (𝟙 p.snd)).comp a).Moves a := by
  refine ⟨(MonoidalCategory.rightUnitor a.coeff).hom, ?_, ?_⟩
  · have h := exchange a.fst (actUnit X Q.fst).hom
    rw [right_id_cell] at h
    rw [cell_comp_fst, cell_ofPair_fst, cell_id, one_mul, h, mul_assoc, left_comp_apply, mul_assoc,
      ← map_mul, ← map_mul, ← mul_assoc, actUnit_right, map_one, mul_one]
  · rw [cell_comp_snd, cell_ofPair_snd, cell_id, mul_one, ← actUnit_right_inv, map_mul,
      left_right_apply]

theorem comp_id (a : PureTensor p q) : (a.comp (ofPair (𝟙 q.fst) (𝟙 q.snd))).Moves a := by
  refine ⟨(MonoidalCategory.leftUnitor a.coeff).hom, ?_, ?_⟩
  · rw [cell_comp_fst, cell_ofPair_fst, cell_id, one_mul, mul_assoc, mul_assoc, ← left_right_apply,
      ← map_mul, ← map_mul, ← mul_assoc, actUnit_left, map_one, mul_one]
  · have h := exchange (actUnit D P.snd).inv a.snd
    rw [left_id_cell] at h
    rw [cell_comp_snd, cell_ofPair_snd, cell_id, mul_one, mul_assoc, h, ← actUnit_left_inv, map_mul,
      mul_assoc, right_comp_apply]

theorem comp_assoc (a : PureTensor p q) (b : PureTensor q r) (c : PureTensor r t) :
    (a.comp (b.comp c)).Moves ((a.comp b).comp c) := by
  refine ⟨(MonoidalCategory.associator c.coeff b.coeff a.coeff).hom, ?_, ?_⟩
  · have h := exchange c.fst (actTensor X Q.fst b.coeff a.coeff).hom
    have h' := congrArg (left t.fst) (actTensor_assoc X c.coeff b.coeff a.coeff Q.fst)
    simp only [map_mul, mul_assoc] at h'
    rw [cell_comp_fst, cell_comp_fst, cell_comp_fst, cell_comp_fst]
    dsimp only [comp]
    rw [mul_assoc (_ * _) (left r.fst _), h]
    simp only [map_mul, mul_assoc, left_comp_apply, right_comp_apply, ← h', left_right_apply]
  · have h := exchange (actTensor D P.snd c.coeff b.coeff).inv a.snd
    have h' := congrArg (right p.snd) (actTensor_inv_assoc D c.coeff b.coeff a.coeff P.snd)
    simp only [map_mul] at h'
    rw [cell_comp_snd, cell_comp_snd, cell_comp_snd, cell_comp_snd]
    dsimp only [comp]
    simp only [mul_assoc]
    rw [← mul_assoc (left (act D P.snd (tensorObj _ _)) _), h]
    simp only [map_mul, mul_assoc, left_comp_apply, right_comp_apply, left_right_apply]
    rw [← mul_assoc (right p.snd (cell (actTensor D P.snd (tensorObj c.coeff b.coeff) _).inv)),
      ← h']
    simp only [mul_assoc]

section Whisker

theorem whiskerLeft_ofPair (o : PairHom O P) (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) :
    ((ofPair a b).whiskerLeft o).Moves (ofPair (p := o.comp p) (q := o.comp q)
      (o.fst ◁ a) (o.snd ◁ b)) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerLeft_fst, cell_ofPair_fst, cell_ofPair_fst,
      map_mul, left_comp_apply, left_cell o.fst a]
  · rw [actMap_id, map_one, one_mul, cell_whiskerLeft_snd, cell_ofPair_snd, cell_ofPair_snd,
      map_mul, right_comp_apply, left_right_apply, ← mul_assoc, ← map_mul, pass_unit_inv,
      left_cell o.snd b]

theorem whiskerRight_ofPair (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) (r : PairHom Q R) :
    ((ofPair a b).whiskerRight r).Moves (ofPair (p := p.comp r) (q := q.comp r)
      (a ▷ r.fst) (b ▷ r.snd)) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerRight_fst, cell_ofPair_fst, cell_ofPair_fst,
      map_mul, left_comp_apply, ← left_right_apply, mul_assoc, ← map_mul, pass_unit,
      right_cell r.fst a]
  · rw [actMap_id, map_one, one_mul, cell_whiskerRight_snd, cell_ofPair_snd, cell_ofPair_snd,
      map_mul, right_comp_apply, right_cell r.snd b]

theorem whiskerLeft_comp (o : PairHom O P) (a : PureTensor p q) (b : PureTensor q r) :
    ((a.comp b).whiskerLeft o).Moves ((a.whiskerLeft o).comp (b.whiskerLeft o)) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerLeft_fst, cell_comp_fst, cell_comp_fst,
      cell_whiskerLeft_fst, cell_whiskerLeft_fst]
    simp only [map_mul, left_comp_apply, left_right_apply]
  · rw [actMap_id, map_one, one_mul, cell_whiskerLeft_snd, cell_comp_snd, cell_comp_snd,
      cell_whiskerLeft_snd, cell_whiskerLeft_snd]
    have h := exchange (pass D b.coeff o.snd).hom a.snd
    have h' := congrArg (right p.snd) (pass_tensor_inv D b.coeff a.coeff o.snd)
    simp only [map_mul, left_comp_apply, right_comp_apply, left_right_apply] at h h' ⊢
    simp only [← mul_assoc] at h' ⊢
    rw [mul_assoc _ _ (right q.snd _), h, ← h']
    simp only [mul_assoc]

theorem whiskerRight_comp (a : PureTensor p q) (b : PureTensor q r) (t : PairHom Q R) :
    ((a.comp b).whiskerRight t).Moves ((a.whiskerRight t).comp (b.whiskerRight t)) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerRight_fst, cell_comp_fst, cell_comp_fst,
      cell_whiskerRight_fst, cell_whiskerRight_fst]
    have h := exchange b.fst (pass X a.coeff t.fst).hom
    have h' := congrArg (left r.fst) (pass_tensor X b.coeff a.coeff t.fst)
    simp only [map_mul, left_comp_apply, right_comp_apply, left_right_apply, mul_assoc] at h h' ⊢
    rw [h', CoherentSections.mul_mul_eq h]
  · rw [actMap_id, map_one, one_mul, cell_whiskerRight_snd, cell_comp_snd, cell_comp_snd,
      cell_whiskerRight_snd, cell_whiskerRight_snd]
    simp only [map_mul, right_comp_apply, left_right_apply]

theorem mul_mul_mul_eq {M : Type*} [Monoid M] {a b c d e : M} (h : a * (b * c) = d * e) (x : M) :
    a * (b * (c * x)) = d * (e * x) := by
  rw [← mul_assoc b, ← mul_assoc a, h, mul_assoc]

theorem whisker_exchange {q q' : PairHom Q R} (a : PureTensor p p') (b : PureTensor q q') :
    ((b.whiskerLeft p).comp (a.whiskerRight q')).Moves
      ((a.whiskerRight q).comp (b.whiskerLeft p')) := by
  refine ⟨(BraidedCategory.braiding a.coeff b.coeff).hom, ?_, ?_⟩
  · rw [cell_comp_fst, cell_comp_fst, cell_whiskerRight_fst, cell_whiskerRight_fst,
      cell_whiskerLeft_fst, cell_whiskerLeft_fst]
    have h₁ := exchange a.fst b.fst
    have h₂ := congrArg (left p'.fst) (congrArg (left q'.fst) (pass_act X a.coeff b.coeff R.fst))
    have h₃ := congrArg (left p'.fst) (pass_natural X a.coeff b.fst)
    rw [pass_comp] at h₃
    simp only [map_mul, left_comp_apply, right_comp_apply, left_right_apply, mul_assoc]
      at h₁ h₂ h₃ ⊢
    rw [← h₂, CoherentSections.mul_mul_eq h₁, mul_mul_mul_eq h₃]
  · rw [cell_comp_snd, cell_comp_snd, cell_whiskerRight_snd, cell_whiskerRight_snd,
      cell_whiskerLeft_snd, cell_whiskerLeft_snd]
    have h₁ := exchange a.snd b.snd
    have h₂ := congrArg (right q.snd) (congrArg (right p.snd)
      (pass_act_inv D b.coeff a.coeff P.snd))
    have h₃ := congrArg (right q.snd) (pass_natural D b.coeff a.snd)
    have h₄ := congrArg (right q.snd) (congrArg (right p.snd) (actMap_braiding D P.snd a.coeff
      b.coeff))
    rw [pass_comp] at h₃
    simp only [map_mul, map_one, left_comp_apply, right_comp_apply, left_right_apply, mul_assoc]
      at h₁ h₂ h₃ h₄ ⊢
    rw [h₁, CoherentSections.mul_mul_eq h₃, CoherentSections.mul_mul_eq h₂, ← mul_assoc, h₄,
      one_mul]
    simp only [mul_assoc]

theorem whiskerLeft_id (a : PureTensor p q) : (a.whiskerLeft (PairHom.id P)).Moves a := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerLeft_fst, left_id_cell]
  · rw [actMap_id, map_one, one_mul, cell_whiskerLeft_snd, pass_id, map_one, one_mul, left_id_cell]

theorem whiskerRight_id (a : PureTensor p q) : (a.whiskerRight (PairHom.id Q)).Moves a := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerRight_fst, pass_id, map_one, mul_one,
      right_id_cell]
  · rw [actMap_id, map_one, one_mul, cell_whiskerRight_snd, right_id_cell]

theorem comp_whiskerLeft {q q' : PairHom Q R} (o : PairHom O P) (p : PairHom P Q)
    (a : PureTensor q q') :
    (a.whiskerLeft (o.comp p)).Moves ((a.whiskerLeft p).whiskerLeft o) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerLeft_fst, cell_whiskerLeft_fst,
      cell_whiskerLeft_fst, left_comp_apply]
  · rw [actMap_id, map_one, one_mul, cell_whiskerLeft_snd, cell_whiskerLeft_snd,
      cell_whiskerLeft_snd, pass_comp]
    simp only [map_mul, left_comp_apply, right_comp_apply, left_right_apply, mul_assoc]

theorem whiskerRight_whiskerRight (a : PureTensor p q) (r : PairHom Q R) (t : PairHom R S) :
    (a.whiskerRight (r.comp t)).Moves ((a.whiskerRight r).whiskerRight t) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerRight_fst, cell_whiskerRight_fst,
      cell_whiskerRight_fst, pass_comp]
    simp only [map_mul, left_comp_apply, right_comp_apply, left_right_apply, mul_assoc]
  · rw [actMap_id, map_one, one_mul, cell_whiskerRight_snd, cell_whiskerRight_snd,
      cell_whiskerRight_snd, right_comp_apply]

theorem whiskerLeft_whiskerRight (o : PairHom O P) (a : PureTensor p q) (r : PairHom Q R) :
    ((a.whiskerLeft o).whiskerRight r).Moves ((a.whiskerRight r).whiskerLeft o) := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [actMap_id, map_one, mul_one, cell_whiskerLeft_fst, cell_whiskerRight_fst,
      cell_whiskerRight_fst, cell_whiskerLeft_fst]
    simp only [map_mul, left_comp_apply, left_right_apply]
  · rw [actMap_id, map_one, one_mul, cell_whiskerLeft_snd, cell_whiskerRight_snd,
      cell_whiskerRight_snd, cell_whiskerLeft_snd]
    simp only [map_mul, right_comp_apply, left_right_apply]

end Whisker

end Laws

end PureTensor

end FurtherProofs.RelativeProduct
