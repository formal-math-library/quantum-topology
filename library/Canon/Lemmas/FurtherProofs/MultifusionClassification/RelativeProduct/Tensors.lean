/-
Elements of 2-morphisms of a relative tensor product.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Ends
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.PairWords

/-!
# 2-morphisms given by elements

A 2-morphism of a relative tensor product is determined by a coefficient and two elements of the
universal monoids of 2-morphisms.

* `IsTensor u e x y`: the 2-morphism `u` is the pure tensor with coefficient `e` and elements `x`
  and `y`.
* `IsPair u x y`: the 2-morphism `u` is the pair with elements `x` and `y`.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (arr cell_eq_iff)
open scoped MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι}
  {O P Q R : (homCore X D i j).toTwoCat} {p q r : P ⟶ Q}

/-- A 2-morphism is the pure tensor with the given coefficient and elements. -/
def IsTensor (u : p ⟶ q) (e : E) (x : Cells (X.toGrayCat.hom i j))
    (y : Cells (D.toGrayCat.hom i j)) : Prop :=
  ∃ (a : PairHom.fst p ⟶ PairHom.fst q ≫ act X (Pair.fst Q) e)
    (b : act D (Pair.snd P) e ≫ PairHom.snd p ⟶ PairHom.snd q),
    u = (⟨e, a, b⟩ : PureTensor p q).toHom ∧ cell a = x ∧ cell b = y

/-- A 2-morphism is the pair of 2-morphisms with the given elements. -/
def IsPair (u : p ⟶ q) (x : Cells (X.toGrayCat.hom i j)) (y : Cells (D.toGrayCat.hom i j)) :
    Prop :=
  ∃ (a : PairHom.fst p ⟶ PairHom.fst q) (b : PairHom.snd p ⟶ PairHom.snd q),
    u = (PureTensor.ofPair a b).toHom ∧ cell a = x ∧ cell b = y

section

variable {e e' : E} {x x' : Cells (X.toGrayCat.hom i j)} {y y' : Cells (D.toGrayCat.hom i j)}

theorem exists_isTensor (u : p ⟶ q) : ∃ e x y, IsTensor u e x y :=
  ⟨_, _, _, u, _, (PureTensor.toHom_ofHom u).symm, rfl, rfl⟩

theorem IsTensor.eq {u v : p ⟶ q} (h : IsTensor u e x y) (h' : IsTensor v e x y) : u = v := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  obtain ⟨a', b', rfl, h, h'⟩ := h'
  rw [cell_injective h, cell_injective h']

theorem IsPair.eq {u v : p ⟶ q} (h : IsPair u x y) (h' : IsPair v x y) : u = v := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  obtain ⟨a', b', rfl, h, h'⟩ := h'
  rw [cell_injective h, cell_injective h']

theorem IsPair.congr {u : p ⟶ q} (h : IsPair u x y) (hx : x = x') (hy : y = y') : IsPair u x' y' :=
  hx ▸ hy ▸ h

theorem IsTensor.congr {u : p ⟶ q} (h : IsTensor u e x y) (hx : x = x') (hy : y = y') :
    IsTensor u e x' y' := hx ▸ hy ▸ h

theorem isPair_id (p : P ⟶ Q) : IsPair (𝟙 p) 1 1 := ⟨𝟙 _, 𝟙 _, rfl, cell_id _, cell_id _⟩

theorem isPair_eqToHom (h : p = q) : IsPair (eqToHom h) 1 1 := by
  subst h
  exact isPair_id p

theorem IsTensor.comp {u : p ⟶ q} {v : q ⟶ r} (h : IsTensor u e x y) (h' : IsPair v x' y') :
    IsTensor (u ≫ v) e (x * right (act X (Pair.fst Q) e) x') (y * y') := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl, rfl⟩ := h'
  exact ⟨_, _, (toHom_comp _ _).symm.trans (PureTensor.moves_comp_ofPair _ c d).toHom_eq,
    PureTensor.cell_postPair_fst _ c d, cell_comp _ _⟩

theorem IsPair.comp_tensor {u : p ⟶ q} {v : q ⟶ r} (h : IsPair u x y) (h' : IsTensor v e x' y') :
    IsTensor (u ≫ v) e (x * x') (left (act D (Pair.snd P) e) y * y') := by
  obtain ⟨c, d, rfl, rfl, rfl⟩ := h
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h'
  exact ⟨_, _, (toHom_comp _ _).symm.trans (PureTensor.moves_ofPair_comp c d _).toHom_eq,
    cell_comp _ _, PureTensor.cell_prePair_snd c d _⟩

theorem IsPair.isTensor {u : p ⟶ q} (h : IsPair u x y) : IsTensor u (𝟙_ E)
    (x * left (PairHom.fst q) (cell (actUnit X (Pair.fst Q)).hom))
    (right (PairHom.snd p) (cell (actUnit D (Pair.snd P)).inv) * y) := by
  obtain ⟨c, d, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, PureTensor.cell_ofPair_fst c d, PureTensor.cell_ofPair_snd c d⟩

theorem IsPair.comp {u : p ⟶ q} {v : q ⟶ r} (h : IsPair u x y) (h' : IsPair v x' y') :
    IsPair (u ≫ v) (x * x') (y * y') := by
  have h₁ := h.comp_tensor h'.isTensor
  obtain ⟨c, d, rfl, rfl, rfl⟩ := h
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h'
  refine ⟨c ≫ a, d ≫ b, ?_, cell_comp _ _, cell_comp _ _⟩
  refine IsTensor.eq h₁ (IsTensor.congr (IsPair.isTensor ⟨_, _, rfl, cell_comp c a, cell_comp d b⟩)
    (mul_assoc _ _ _) ?_)
  have h := exchange (actUnit D (Pair.snd P)).inv d
  rw [left_id_cell] at h
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) h.symm

theorem IsTensor.whiskerLeft {u : p ⟶ q} (h : IsTensor u e x y) (o : O ⟶ P) :
    IsTensor (o ◁ u) e (left (PairHom.fst o) x)
      (right (PairHom.snd p) (cell (pass D e (PairHom.snd o)).hom) * left (PairHom.snd o) y) := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, PureTensor.toHom_whiskerLeft o _, PureTensor.cell_whiskerLeft_fst o ⟨e, a, b⟩,
    PureTensor.cell_whiskerLeft_snd o ⟨e, a, b⟩⟩

theorem IsTensor.whiskerRight {u : p ⟶ q} (h : IsTensor u e x y) (o : Q ⟶ R) :
    IsTensor (u ▷ o) e
      (right (PairHom.fst o) x * left (PairHom.fst q) (cell (pass X e (PairHom.fst o)).hom))
      (right (PairHom.snd o) y) := by
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, PureTensor.toHom_whiskerRight _ o, PureTensor.cell_whiskerRight_fst ⟨e, a, b⟩ o,
    PureTensor.cell_whiskerRight_snd ⟨e, a, b⟩ o⟩

theorem IsPair.whiskerLeft {u : p ⟶ q} (h : IsPair u x y) (o : O ⟶ P) :
    IsPair (o ◁ u) (left (PairHom.fst o) x) (left (PairHom.snd o) y) := by
  have h₁ := h.isTensor.whiskerLeft o
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  refine ⟨PairHom.fst o ◁ a, PairHom.snd o ◁ b,
    h₁.eq ((IsPair.isTensor ⟨_, _, rfl, rfl, rfl⟩).congr ?_ ?_), (left_cell _ _).symm,
    (left_cell _ _).symm⟩
  · exact (congrArg₂ (· * ·) (left_cell (PairHom.fst o) a).symm
      (left_comp_apply (PairHom.fst o) (PairHom.fst q) _)).trans (map_mul _ _ _).symm
  · have h := congrArg (right (PairHom.snd p)) (pass_unit_inv D (PairHom.snd o))
    rw [map_mul, ← left_right_apply] at h
    rw [map_mul, ← mul_assoc, h, left_cell]
    exact congrArg (· * _) (right_comp_apply (PairHom.snd o) (PairHom.snd p) _)

theorem IsPair.whiskerRight {u : p ⟶ q} (h : IsPair u x y) (o : Q ⟶ R) :
    IsPair (u ▷ o) (right (PairHom.fst o) x) (right (PairHom.snd o) y) := by
  have h₁ := h.isTensor.whiskerRight o
  obtain ⟨a, b, rfl, rfl, rfl⟩ := h
  refine ⟨a ▷ PairHom.fst o, b ▷ PairHom.snd o,
    h₁.eq ((IsPair.isTensor ⟨_, _, rfl, rfl, rfl⟩).congr ?_ ?_), (right_cell _ _).symm,
    (right_cell _ _).symm⟩
  · have h := congrArg (left (PairHom.fst q)) (pass_unit X (PairHom.fst o))
    rw [map_mul, left_right_apply] at h
    rw [map_mul, mul_assoc, h, right_cell]
    exact congrArg (_ * ·) (left_comp_apply (PairHom.fst q) (PairHom.fst o) _)
  · exact (congrArg₂ (· * ·) (right_comp_apply (PairHom.snd p) (PairHom.snd o) _)
      (right_cell (PairHom.snd o) b).symm).trans (map_mul _ _ _).symm

end

end FurtherProofs.RelativeProduct
