/-
Composition of pure tensors with pairs of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.PureTensors

/-!
# Composition with pairs

The composite of a pure tensor with a pair of 2-morphisms is the composite in each factor.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open scoped MonoidalCategory

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι} {O P Q R : Pair X D i j} {p q r : PairHom P Q}

namespace PureTensor

/-- A pure tensor followed by a pair. -/
def postPair (a : PureTensor p q) (c : q.fst ⟶ r.fst) (d : q.snd ⟶ r.snd) : PureTensor p r :=
  ⟨a.coeff, a.fst ≫ c ▷ _, a.snd ≫ d⟩

/-- A pure tensor preceded by a pair. -/
def prePair (c : p.fst ⟶ q.fst) (d : p.snd ⟶ q.snd) (a : PureTensor q r) : PureTensor p r :=
  ⟨a.coeff, c ≫ a.fst, _ ◁ d ≫ a.snd⟩

theorem cell_postPair_fst (a : PureTensor p q) (c : q.fst ⟶ r.fst) (d : q.snd ⟶ r.snd) :
    cell (a.postPair c d).fst = cell a.fst * right (act X Q.fst a.coeff) (cell c) :=
  (cell_comp _ _).trans (congrArg (_ * ·) (right_cell _ _).symm)

theorem cell_prePair_snd (c : p.fst ⟶ q.fst) (d : p.snd ⟶ q.snd) (a : PureTensor q r) :
    cell (prePair c d a).snd = left (act D P.snd a.coeff) (cell d) * cell a.snd :=
  (cell_comp _ _).trans (congrArg (· * _) (left_cell _ _).symm)

private theorem mul_mul_exchange {M : Type*} [Monoid M] {a b c d e f : M} (h : c * d = b * e) :
    a * b * (e * f) = a * c * (d * f) := by
  rw [mul_assoc a, mul_assoc a, ← mul_assoc b, ← mul_assoc c, h]

theorem moves_comp_ofPair (a : PureTensor p q) (c : q.fst ⟶ r.fst) (d : q.snd ⟶ r.snd) :
    (a.comp (ofPair c d)).Moves (a.postPair c d) := by
  refine ⟨(λ_ a.coeff).hom, ?_, ?_⟩
  · have h := congrArg (left r.fst) (actUnit_left X a.coeff Q.fst)
    rw [map_mul, map_mul, map_one, left_right_apply, mul_assoc] at h
    rw [cell_postPair_fst, cell_comp_fst, cell_ofPair_fst, map_mul]
    simp only [mul_assoc]
    exact congrArg (_ * ·) ((congrArg (_ * ·) h).trans (mul_one _))
  · have h := congrArg (right p.snd) (actUnit_left_inv D a.coeff P.snd)
    have h' := exchange (actUnit D P.snd).inv a.snd
    rw [map_mul] at h
    rw [left_id_cell, right_comp_apply] at h'
    have e : cell (a.comp (ofPair c d)).snd =
      right p.snd (cell (actTensor D P.snd (𝟙_ E) a.coeff).inv) *
        left (act D P.snd (𝟙_ E)) (cell a.snd) *
        (right q.snd (cell (actUnit D P.snd).inv) * cell d) :=
      (cell_comp_snd a (ofPair c d)).trans (congrArg (_ * ·) (cell_ofPair_snd c d))
    change right p.snd (actMap D P.snd (λ_ a.coeff).hom) * cell (a.snd ≫ d) = _
    rw [e, ← mul_mul_exchange h', h, cell_comp]

theorem moves_ofPair_comp (c : p.fst ⟶ q.fst) (d : p.snd ⟶ q.snd) (a : PureTensor q r) :
    ((ofPair c d).comp a).Moves (prePair c d a) := by
  refine ⟨(ρ_ a.coeff).hom, ?_, ?_⟩
  · have h := congrArg (left r.fst) (actUnit_right X a.coeff Q.fst)
    have h' := exchange a.fst (actUnit X Q.fst).hom
    rw [map_mul, map_mul, map_one, mul_assoc] at h
    rw [right_id_cell, left_comp_apply] at h'
    have e : cell ((ofPair c d).comp a).fst = cell c * left q.fst (cell (actUnit X Q.fst).hom) *
        right (act X Q.fst (𝟙_ E)) (cell a.fst) *
        left r.fst (cell (actTensor X Q.fst a.coeff (𝟙_ E)).hom) :=
      (cell_comp_fst (ofPair c d) a).trans (congrArg (· * _ * _) (cell_ofPair_fst c d))
    change _ * left r.fst (actMap X Q.fst (ρ_ a.coeff).hom) = cell (c ≫ a.fst)
    rw [e, mul_assoc (cell c), h', cell_comp]
    simp only [mul_assoc]
    rw [h, mul_one]
  · have h := congrArg (right p.snd) (actUnit_right_inv D a.coeff P.snd)
    rw [map_mul, ← left_right_apply] at h
    have e : cell ((ofPair c d).comp a).snd =
      right p.snd (cell (actTensor D P.snd a.coeff (𝟙_ E)).inv) *
        left (act D P.snd a.coeff) (right p.snd (cell (actUnit D P.snd).inv) * cell d) *
        cell a.snd :=
      (cell_comp_snd (ofPair c d) a).trans (congrArg (_ * left _ · * _) (cell_ofPair_snd c d))
    change right p.snd (actMap D P.snd (ρ_ a.coeff).hom) * cell (_ ◁ d ≫ a.snd) = _
    rw [e, map_mul, ← mul_assoc, h, cell_comp, left_cell, mul_assoc]

end PureTensor

end FurtherProofs.RelativeProduct
