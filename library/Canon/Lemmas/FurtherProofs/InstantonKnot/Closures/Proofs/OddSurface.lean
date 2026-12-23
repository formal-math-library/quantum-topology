/-
A closure with an odd curve has an odd surface.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.OddSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official.Basic

/-!
# Closures with an odd surface

## Main result

* `FurtherProofs.InstantonKnot.exists_isOddSurface_closure`: a closure with an odd curve, as a
  manifold with an odd surface.
-/

open scoped Manifold ContDiff
open Set Topology Filter Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap HasDegree)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

variable [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]

variable [ConnectedSpace Z]

section Closures

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- A closure with an odd curve, as a manifold with an odd surface. -/
theorem exists_isOddSurface_closure [ConnectedSpace Y] (C : γ.Closure oY) {w : Set Y}
    (hw : MeetsOddly C.fibreSurface w) {g : ℕ} (hg : (g : ℤ) = C.genus)
    (ht : Surface.IsOfType {y | C.dual y = 1} g 0 0) :
    ∃ h : IsOddSurface w C.dual g,
      Marked.ofClosure C hw isCircleMap_neg_one = h.ungraded oY := by
  have h : IsOddSurface w C.dual g := ⟨⟨C.contMDiff_dual, C.norm_dual⟩,
    fun y hy => mfderiv_ne_zero hy (C.dual_regular y hy), ht, hw.1, hw.2⟩
  refine ⟨h, ?_⟩
  simp only [Marked.ofClosure, ← hg]
  rfl

end Closures

end FurtherProofs.InstantonKnot
