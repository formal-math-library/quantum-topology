/-
The type of the sheet of a surface exterior.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Meridian
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.Orientation.Coorientation

/-!
# The sheet of a surface exterior

The sheet of the exterior of a Seifert surface is the surface less a collar, so it is homeomorphic
to the surface: it has the same genus and one boundary circle.  A sheet is oriented by the
imaginary part of its angle.

## Main results

* `Canon.Sutured.Piece.IsSheetSurface.nonempty_orientation`
* `Canon.Sutured.IsSurfaceExterior.isOfType_sheet`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

/-- A sheet in an oriented manifold is orientable. -/
theorem Piece.IsSheetSurface.nonempty_orientation {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
    [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)] [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)]
    (hS : P.IsSheetSurface φ) (hφ : P.IsSheet φ) (o : Manifold.Orientation (𝓡 3) N) :
    Nonempty (Manifold.Orientation (𝓡∂ 2) (P.sheet φ)) := by
  obtain ⟨R, -⟩ := o.exists_coorientation (F := fun y => (φ y).im)
    (finBasis ℝ ℝ).orientation (hS.contMDiff_val.of_le (by simp)) (hφ.contMDiff_im.of_le (by simp))
    (fun y => by simp [y.2.2]) hS.injective_mfderiv
    (fun y h => hφ.regular _ y.2.1 y.2.2 h) (by simp)
  exact ⟨R⟩

namespace IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The sheet has the genus of the surface and one boundary circle. -/
theorem isOfType_sheet (hX : IsSurfaceExterior F τ E φ) {g : ℕ} (hg : F.HasGenus g) :
    _root_.Surface.IsOfType (E.sheet φ) g 1 0 := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph_sheet
  refine (?_ : _root_.Surface.IsOfType F.carrier g 1 0).of_homeomorph e.symm
  have key : ∀ (L : Link), L.IsKnot → ∀ S : SeifertSurface L, S.HasGenus g →
      _root_.Surface.IsOfType S.carrier g 1 0 := fun L hL => by
    obtain ⟨k, rfl⟩ : ∃ k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        k.toPeriodOne = L := by
      obtain ⟨m, c, h₁, h₂, h₃, h₄⟩ := L
      obtain rfl : m = 1 := hL
      exact ⟨_root_.Knot.Link.ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩ (Equiv.refl (Fin 1)),
        _root_.Knot.Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩⟩
    exact fun S => _root_.Knot.isOfType_of_hasGenus S
  exact key K.1 K.2 F hg

end IsSurfaceExterior

end FurtherProofs.RationalSurgery.Canon.Sutured

end
