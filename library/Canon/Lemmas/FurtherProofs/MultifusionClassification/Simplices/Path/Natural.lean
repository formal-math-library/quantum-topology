/-
The naturality of pasting squares of 1-morphisms in a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Paste

/-!
# Naturality of pasting

The 2-morphisms of squares are pairs of 2-morphisms that agree on the squares.  They are preserved
by products with squares, and the interchanges on both sides agree.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l i' j' l' : ι}
  {q₁ : D.hom i i'} {q₂ : D.hom j j'} {q₃ : D.hom l l'}

/-- The order in which the four exchanges of the interchange law of squares are applied. -/
private theorem assemble {M : Type*} [Monoid M] {a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ : M}
    (h₁ : b₁ * (c₁ * c₂) = a₁ * a₂ * c₃) (h₂ : a₃ * a₄ = c₃ * c₄) (h₃ : b₂ * b₃ = c₁ * c₅)
    (h₄ : c₂ * (c₄ * a₅) = c₅ * (b₄ * b₅)) :
    a₁ * (a₂ * a₃ * (a₄ * a₅)) = b₁ * b₂ * (b₃ * b₄) * b₅ := by
  calc a₁ * (a₂ * a₃ * (a₄ * a₅)) = a₁ * a₂ * (a₃ * a₄) * a₅ := by simp only [mul_assoc]
    _ = a₁ * a₂ * c₃ * (c₄ * a₅) := by rw [h₂]; simp only [mul_assoc]
    _ = b₁ * c₁ * (c₂ * (c₄ * a₅)) := by rw [← h₁]; simp only [mul_assoc]
    _ = b₁ * (c₁ * c₅) * (b₄ * b₅) := by rw [h₄]; simp only [mul_assoc]
    _ = b₁ * b₂ * (b₃ * b₄) * b₅ := by rw [← h₃]; simp only [mul_assoc]

/-- Invertible factors at the ends of an equation are moved to the other side. -/
private theorem cancel_ends {M : Type*} [Monoid M] {a a' b b' c c' d d' : M}
    (h : b * (b' * a') = c' * d * d') (ha : a' * a = 1) (hc : c * c' = 1) :
    d * (d' * a) = c * (b * b') := by
  calc d * (d' * a) = c * c' * (d * (d' * a)) := by rw [hc, one_mul]
    _ = c * (c' * d * d') * a := by simp only [mul_assoc]
    _ = c * (b * b') * (a' * a) := by rw [← h]; simp only [mul_assoc]
    _ = c * (b * b') := by rw [ha, mul_one]

section

variable {a a' : D.hom i j} {b b' : D.hom i' j'} {v : D.tensor a q₂ ⟶ D.tensor q₁ b}
  {v' : D.tensor a' q₂ ⟶ D.tensor q₁ b'} {f : a ⟶ a'} {g : b ⟶ b'}
  (e : ((D.right q₂).map _ _).obj f ≫ v' ≅ v ≫ ((D.left q₁).map _ _).obj g)
  {x x' : D.hom j l} {y y' : D.hom j' l'} {u : D.tensor x q₃ ⟶ D.tensor q₂ y}
  {u' : D.tensor x' q₃ ⟶ D.tensor q₂ y'} {h : x ⟶ x'} {s : y ⟶ y'}
  (d : ((D.right q₃).map _ _).obj h ≫ u' ≅ u ≫ ((D.left q₂).map _ _).obj s)

/-- Whiskering on the left by two squares side by side. -/
theorem left_paste (X : Cells (D.hom i l')) : left (paste v u) X =
    left (((D.left a).map _ _).obj u) (left (((D.right y).map _ _).obj v) X) := by
  rw [paste, left_eqToHom_comp, left_comp_apply, left_eqToHom_comp, left_comp_eqToHom]

/-- Whiskering on the right by two squares side by side. -/
theorem right_paste (X : Cells (D.hom i l')) : right (paste v u) X =
    right (((D.right y).map _ _).obj v) (right (((D.left a).map _ _).obj u) X) := by
  rw [paste, right_eqToHom_comp, right_comp_apply, right_eqToHom_comp, right_comp_eqToHom]

/-- The interchanges of the two sides of a product of squares agree. -/
theorem paste_interchange :
    right (paste v' u') (tensorRight D q₃ (cross D f h)) *
        (left (((D.right q₃).map _ _).obj (((D.left a).map _ _).obj h))
            (cell (pasteRight e u').hom) *
          right (((D.left q₁).map _ _).obj (((D.right y').map _ _).obj g))
            (cell (pasteLeft v d).hom)) =
      left (((D.right q₃).map _ _).obj (((D.right x).map _ _).obj f)) (cell (pasteLeft v' d).hom) *
          right (((D.left q₁).map _ _).obj (((D.left b').map _ _).obj s))
            (cell (pasteRight e u).hom) *
        left (paste v u) (tensorLeft D q₁ (cross D g s)) := by
  have h₁ := congrArg (right (((D.right y').map _ _).obj v')) (cross_natural_right D f d.hom)
  rw [cross_comp_right, cross_comp_right] at h₁
  have h₂ := exchange_of_eq (D.tensor_assoc _ _ _).symm (((D.left a).map _ _).map d.hom)
    (((D.right y').map _ _).map e.hom)
  rw [← mapFun_cell, ← mapFun_cell] at h₂
  have h₃ := exchange_of_eq (D.tensor_assoc _ _ _).symm (D.interchange f u).hom
    (D.interchange v' s).inv
  rw [← cross, ← crossInv] at h₃
  have h₄ := cross_natural_left D e.hom s
  rw [cross_comp_left, cross_comp_left] at h₄
  have h₅ := congrArg (left (((D.left a).map _ _).obj u)) (cancel_ends h₄
    (by rw [← map_mul, cross_mul_crossInv, map_one])
    (by rw [← map_mul, crossInv_mul_cross, map_one]))
  rw [cell_pasteLeft, cell_pasteRight, cell_pasteLeft, cell_pasteRight, left_paste, right_paste,
    tensorRight_cross, tensorLeft_cross]
  simp only [map_mul, LinearTwoFun.map_comp, left_comp_apply, right_comp_apply, left_left_right,
    right_left_right, left_tensor_right, right_tensor_right, left_tensor_left,
    right_tensor_left, left_right_apply, cross_middle] at h₁ h₂ h₃ h₅ ⊢
  exact assemble h₁ h₂ h₃ h₅

end

section

variable {a : D.hom i j} {b : D.hom i' j'} (v : D.tensor a q₂ ⟶ D.tensor q₁ b) {x x' : D.hom j l}
  {y y' : D.hom j' l'} {u : D.tensor x q₃ ⟶ D.tensor q₂ y} {u' : D.tensor x' q₃ ⟶ D.tensor q₂ y'}
  {f f' : x ⟶ x'} {g g' : y ⟶ y'}
  (e : ((D.right q₃).map _ _).obj f ≫ u' ≅ u ≫ ((D.left q₂).map _ _).obj g)
  (e' : ((D.right q₃).map _ _).obj f' ≫ u' ≅ u ≫ ((D.left q₂).map _ _).obj g')
  {η : f ⟶ f'} {θ : g ⟶ g'}

/-- The product of a square and a 1-morphism of squares is natural. -/
theorem pasteLeft_natural (h : right u' (tensorRight D q₃ (cell η)) * cell e'.hom =
      cell e.hom * left u (tensorLeft D q₂ (cell θ))) :
    right (paste v u') (tensorRight D q₃ (tensorLeft D a (cell η))) * cell (pasteLeft v e').hom =
      cell (pasteLeft v e).hom * left (paste v u) (tensorLeft D q₁ (tensorLeft D b (cell θ))) := by
  have h₁ := congrArg (fun t => right (((D.right y').map _ _).obj v) (tensorLeft D a t)) h
  have h₂ := congrArg (left (((D.left a).map _ _).obj u)) (crossInv_natural_right D v θ)
  rw [map_mul, map_mul, map_mul, map_mul, mapFun_cell, mapFun_right, mapFun_cell _ θ, mapFun_left,
    ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, tensorLeft_tensorRight] at h₁
  rw [map_mul, map_mul, tensorLeft_tensor, tensorLeft_tensor, left_right_apply] at h₂
  rw [cell_pasteLeft, cell_pasteLeft, left_paste, right_paste, ← mul_assoc, h₁, mul_assoc, h₂,
    ← mul_assoc]

/-- The product of a 1-morphism of squares and a square is natural. -/
theorem pasteRight_natural {a a' : D.hom i j} {b b' : D.hom i' j'}
    {v : D.tensor a q₂ ⟶ D.tensor q₁ b} {v' : D.tensor a' q₂ ⟶ D.tensor q₁ b'}
    {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (e : ((D.right q₂).map _ _).obj f ≫ v' ≅ v ≫ ((D.left q₁).map _ _).obj g)
    (e' : ((D.right q₂).map _ _).obj f' ≫ v' ≅ v ≫ ((D.left q₁).map _ _).obj g')
    {x : D.hom j l} {y : D.hom j' l'} (u : D.tensor x q₃ ⟶ D.tensor q₂ y)
    {η : f ⟶ f'} {θ : g ⟶ g'} (h : right v' (tensorRight D q₂ (cell η)) * cell e'.hom =
      cell e.hom * left v (tensorLeft D q₁ (cell θ))) :
    right (paste v' u) (tensorRight D q₃ (tensorRight D x (cell η))) * cell (pasteRight e' u).hom =
      cell (pasteRight e u).hom *
        left (paste v u) (tensorLeft D q₁ (tensorRight D y (cell θ))) := by
  have h₁ := congrArg (fun t => left (((D.left a).map _ _).obj u) (tensorRight D y t)) h
  have h₂ := congrArg (right (((D.right y).map _ _).obj v')) (cross_natural_left D η u)
  rw [map_mul, map_mul, map_mul, map_mul, mapFun_cell, mapFun_right, mapFun_cell _ θ, mapFun_left,
    ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, ← mapFun_cell, ← tensorLeft_tensorRight,
    ← tensorRight_tensor] at h₁
  rw [map_mul, map_mul, ← left_right_apply] at h₂
  rw [cell_pasteRight, cell_pasteRight, left_paste, right_paste, ← tensorRight_tensor, ← mul_assoc,
    h₂, mul_assoc, h₁, ← mul_assoc]

end

end FurtherProofs.MultifusionClassification
