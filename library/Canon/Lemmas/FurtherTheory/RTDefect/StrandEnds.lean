/-
Strands that are joined to one object of a row.
-/
import Canon.DefectTQFT.RTDefect.PointLabels
import Canon.Lemmas.FurtherTheory.RTDefect.Equator

/-!
# Strands with one end at a row

A strand of the algebra of a wall enters on the left of a morphism between two rows of objects and
is joined to one of them.  The walls at the punctures of a surface act on the objects in this way.

## Main definitions

* `DefectTQFT.RTDefect.withStrand f behind b i a`: the morphism `f` with such a strand.
* `DefectTQFT.RTDefect.strandTurn θ behind sign b b' i i' A`: its turn on the way to another object.
* `DefectTQFT.RTDefect.EquatorialSphere.Label d`: the labels of a point.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Strands

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The full turn that a strand makes at the place `i` of the row `b` if the other end of its piece
of wall is at the place `i'` of the row `b'`.  It turns at the negative end of a piece between two
places of one row: of the upper row if the piece runs to the left behind it or to the right in front
of it, of the lower row in the other two cases. -/
def strandTurn (θ : 𝟭 B ≅ 𝟭 B) (behind : Bool) (sign : ℤˣ) (b b' : Bool) (i i' : ℕ) (A : B) :
    A ⟶ A :=
  if sign = -1 ∧ b = b' ∧ (i' < i ↔ behind = b) then θ.hom.app A else 𝟙 A

/-- The morphism `f` from a lower row of objects to an upper one with a strand that is joined by `a`
to an object of the lower row, before `f`, or of the upper row, after it. -/
def withStrand {n : Bool → ℕ} {X : ∀ b, Fin (n b) → B}
    (f : orderedTensor (X false) ⟶ orderedTensor (X true)) (behind : Bool) {A : B} :
    ∀ (b : Bool) (i : Fin (n b)), (A ⊗ X b i ⟶ X b i) →
      (A ⊗ orderedTensor (X false) ⟶ orderedTensor (X true))
  | false, i, a => passAlong behind (X false) i a ≫ f
  | true, i, a => A ◁ f ≫ passAlong behind (X true) i a

end Strands

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The equator of a surface. -/
theorem EquatorialSphere.isEquator (d : EquatorialSphere P E) :
    IsEquator d.toSphereDrawing d.left d.right d.back := by
  refine ⟨d.left_ne_right, d.label_ends, d.chain_circle, fun b i => ?_⟩
  obtain ⟨l, h₁, h₂⟩ := d.isAround b i
  refine ⟨l, h₁, ?_⟩
  rw [← d.next_append, List.take_left, List.drop_left]
  exact h₂

/-- The labels of a point with a surface around it that has an equator. -/
abbrev EquatorialSphere.Label (d : EquatorialSphere P E) : Type v :=
  PointLabel d.isEquator

end DefectTQFT.RTDefect

end
