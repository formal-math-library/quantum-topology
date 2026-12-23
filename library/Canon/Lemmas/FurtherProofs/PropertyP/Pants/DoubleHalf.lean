/-
The parts of the double of the product of pants and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.MiddlePart

/-!
# The parts of the double

The double of the product of pants and a surface consists of two copies of this product, of a part
in the middle for each of the three ends, and of tubes between them.  The copies and the parts in
the middle are a family of halves of twisted spaces.

## Main definitions

* `FurtherProofs.PropertyP.DoubleSlices α`: the slices of the necks of the parts.
* `FurtherProofs.PropertyP.doubleFrame α n u`, `doubleTurn α n`, `doubleField α n`: their frames,
  the rotations of the frames and the complex structures.
* `FurtherProofs.PropertyP.doubleHalf hn M`: the parts.
-/

open scoped Manifold ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] {α : Fin 2 → C(R, Circle)}

variable (α) in
/-- The slices of the parts of the double: those of the pants, for each of the two copies, and two
copies of the slices of each end. -/
def DoubleSlices : ℤˣ ⊕ Fin 3 → Type
  | .inl _ => (endRoots α).Cover
  | .inr l => Sheets ℤˣ (circleProductRoots α l).Cover

namespace DoubleSlices

instance : ∀ a, TopologicalSpace (DoubleSlices α a)
  | .inl _ => inferInstanceAs (TopologicalSpace (endRoots α).Cover)
  | .inr l => inferInstanceAs (TopologicalSpace (Sheets ℤˣ (circleProductRoots α l).Cover))

instance : ∀ a, MulAction (Fin 2 → ℤˣ) (DoubleSlices α a)
  | .inl _ => inferInstanceAs (MulAction _ (endRoots α).Cover)
  | .inr l => inferInstanceAs (MulAction _ (Sheets ℤˣ (circleProductRoots α l).Cover))

instance [T2Space R] : ∀ a, T2Space (DoubleSlices α a)
  | .inl _ => inferInstanceAs (T2Space (endRoots α).Cover)
  | .inr l => inferInstanceAs (T2Space (Sheets ℤˣ (circleProductRoots α l).Cover))

instance [CompactSpace R] : ∀ a, CompactSpace (DoubleSlices α a)
  | .inl _ => inferInstanceAs (CompactSpace (endRoots α).Cover)
  | .inr l => inferInstanceAs (CompactSpace (Sheets ℤˣ (circleProductRoots α l).Cover))

variable [ChartedSpace ℂ R]

instance : ∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (DoubleSlices α a)
  | .inl _ => inferInstanceAs (ChartedSpace _ (endRoots α).Cover)
  | .inr l => inferInstanceAs (ChartedSpace _ (Sheets ℤˣ (circleProductRoots α l).Cover))

instance [IsManifold 𝓘(ℝ, ℂ) ∞ R] : ∀ a, IsManifold (𝓡 3) ∞ (DoubleSlices α a)
  | .inl _ => inferInstanceAs (IsManifold (𝓡 3) ∞ (endRoots α).Cover)
  | .inr l => inferInstanceAs (IsManifold (𝓡 3) ∞ (Sheets ℤˣ (circleProductRoots α l).Cover))

end DoubleSlices

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

variable (α n u) in
/-- The frames of the slices. -/
def doubleFrame : ∀ a, Fin 3 → (y : DoubleSlices α a) → TangentSpace (𝓡 3) y
  | .inl _ => (endRoots α).liftFrame (endSlicesFrame n u)
  | .inr l =>
    sheetsFrame (fun _ => -1) ((circleProductRoots α l).liftFrame (circleProductFrame n u))

variable (α n) in
/-- The rotations of the frames. -/
def doubleTurn : ∀ a, DoubleSlices α a → Matrix (Fin 4) (Fin 4) ℝ
  | .inl _ => fun y => endRotation n ((endRoots α).proj y)
  | .inr l => fun y => (((-1 : ℤˣ) : ℤ) : ℝ) • circleRotation α l n (Sheets.proj y)

variable (α n) in
/-- The complex structures on the slices. -/
def doubleField : ∀ a, DoubleSlices α a → ℍ[ℝ]
  | .inl _ => fun y => normalField n ((endRoots α).proj y).proj.2
  | .inr l => fun y => circleNormal α l n (Sheets.proj y)

variable [T2Space R] [CompactSpace R] [Nonempty R]

/-- The parts of the double: two copies of the half over the pants, and the half `M l` in the middle
for each end `l`. -/
def doubleHalf (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (M : ∀ l : Fin 3, TwistedHalf (doubleFrame α n u (.inr l)) (doubleTurn α n (.inr l))
      (doubleField α n (.inr l))) :
    ∀ a, TwistedHalf (doubleFrame α n u a) (doubleTurn α n a) (doubleField α n a)
  | .inl _ => pantsHalf α hn
  | .inr l => M l

end FurtherProofs.PropertyP
