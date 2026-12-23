/-
The matrix of transfer linking numbers is the matrix of the Gordon–Litherland form.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GordonLitherland.Transfer

/-!
# Transfer matrices

`Knot.GordonLitherland.IsTransferMatrix F a G` says that `G` is the matrix of the linking numbers of
the loops `a i` of the surface `F` with the two-sided push-offs of the loops `a j`.  Its entries are
the official transfer linking numbers (`Knot.IsTransferLinkingNumber`), for all sets `F` and all
loops.  For smooth loops of a surface spanning a link it is the matrix of the official
Gordon–Litherland form (`Knot.IsGordonLitherlandForm`) at the classes of the loops.
-/

open scoped Manifold ContDiff

namespace Published3.Links.TransferMatrix

open Knot GordonLitherland

variable {ι : Type*} {F : Set (EuclideanSpace ℝ (Fin 3))} {G : Matrix ι ι ℤ}

/-- The entries of a transfer matrix are the transfer linking numbers of the loops. -/
theorem isTransferMatrix_iff {a : ι → ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsTransferMatrix F a G ↔ ∀ i j, IsTransferLinkingNumber F (a i) (a j) (G i j) :=
  Iff.rfl

/-- **Transfer matrices and the Gordon–Litherland form.**  The transfer matrix of smooth loops of a
spanning surface is the matrix of the values of the Gordon–Litherland form at their classes. -/
theorem isTransferMatrix_iff_eq_form
    {B : LinearMap.BilinForm ℤ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
    (hB : IsGordonLitherlandForm F B) {a : ι → C(Circle, F)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    IsTransferMatrix F (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) G ↔
      ∀ i j, G i j = B (IsGordonLitherlandForm.curveClass (a i))
        (IsGordonLitherlandForm.curveClass (a j)) := by
  obtain ⟨n, L, hL⟩ := hB.1
  refine ⟨fun h i j => ?_, fun h i j => ?_⟩
  · exact IsTransferLinkingNumber.unique hL.2.2.1 hL.2.2.2 (fun t => (a j _).2)
      (hB.2 (a i) (a j) (ha i) (ha j)) (h i j)
  · rw [h]
    exact hB.2 (a i) (a j) (ha i) (ha j)

end Published3.Links.TransferMatrix
