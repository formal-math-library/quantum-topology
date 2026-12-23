/-
The objects of punctures and the walls that act on them.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing

/-!
# The objects of punctures and the walls that act on them

## Main definitions

* `DefectTQFT.RTDefect.WallAction P E M`: a wall with a sign and an action on `M`.
* `DefectTQFT.RTDefect.SphereDrawing.obj d b i`: the object of a puncture.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- A wall with a sign and an action of its algebra on `M`. -/
abbrev WallAction {I : Finset ι} (M : (regionProduct E I).carrier) : Type (v + 1) :=
  Σ w : WallAmong P I, ℤˣ × ((w.mon E).X ⊗ M ⟶ M)

variable {P E}

/-- The object of a puncture. -/
abbrev SphereDrawing.obj (d : SphereDrawing P E) (b : Bool) (i : Fin (d.marks b).length) :
    (regionProduct E d.regions).carrier :=
  (d.strand b i).obj

end DefectTQFT.RTDefect

end
