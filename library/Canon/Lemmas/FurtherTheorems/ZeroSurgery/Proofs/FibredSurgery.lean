/-
The zero surgery on a fibred knot.
-/
import Canon.Bridge.Proofs.Knot.SeifertPosition
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Surgery.CappedSurface
import Canon.Lemmas.Manifold3.SurgeryTransfer
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.CappedFibre
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibreUnique
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibredPage

/-!
# The zero surgery on a fibred knot

The zero surgery on a fibred knot is fibred over the circle.  A least Seifert surface capped off in
it is a fibre, and every fibre is homeomorphic to it.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isFiberBundle_of_isFibred`
* `FurtherTheorems.ZeroSurgery.isFibredOverCircle_of_isFibred`
* `FurtherTheorems.ZeroSurgery.exists_isCappedOff_and_forall_fibre`
-/

open Metric Set Topology
open scoped Manifold ContDiff

universe u

namespace FurtherTheorems.ZeroSurgery

open Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {W : Type u} [TopologicalSpace W] {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {S : Set W}

/-- A least Seifert surface of a fibred knot, capped off in the zero surgery, is a fibre. -/
theorem exists_isFiberBundle_of_isFibred (hK : IsFibred K) (hF : IsSeifertSurface K F)
    (hg : Surface.IsOfType F (genus K) 1 0) (hS : Manifold3.IsCappedOff T F S) :
    IsFibreSurface K F ∧
      ∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S := by
  obtain ⟨f, hf⟩ := exists_isPageFunction_of_isFibred hK hF hg
  exact ⟨hf.isFibreSurface hg, exists_isFiberBundle_of_isCappedOff hf hS⟩

/-- A capped-off Seifert surface of genus `g` is a closed surface of genus `g`. -/
theorem isSurfaceOfType_of_isCappedOff
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) (hS : Manifold3.IsCappedOff T F S) :
    Canon.IsSurfaceOfType g 0 S := by
  obtain ⟨-, N, _, _, _, -, -, ⟨e⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  exact ((hS.image_of_homeomorph e).isSurfaceOfType hg).of_homeomorph (e.image S).symm

/-- **The zero surgery on a fibred knot is fibred over the circle.** -/
theorem isFibredOverCircle_of_isFibred (hK : IsFibred K) (hT : T.IsZeroFramed)
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    Manifold3.IsFibredOverCircle W := by
  obtain ⟨F, S, hF, hg, hS⟩ := hW.exists_isCappedOff hT
  obtain ⟨-, p, z, hp, -⟩ := exists_isFiberBundle_of_isFibred hK hF hg hS
  have h := isSurfaceOfType_of_isCappedOff hW hg hS
  have := h.compactSpace
  have := h.connectedSpace
  exact isFibredOverCircle_of_isFiberBundle (.ofOther h.orientable.1) hp

/-- **The capped-off surfaces of a fibred knot.**  Some least Seifert surface of a fibred knot can
be capped off in the zero surgery.  Each least Seifert surface that is capped off there is a fibre
surface of the knot, its cap is a fibre of a bundle over the circle, and every compact connected
surface that is a fibre of such a bundle is homeomorphic to the cap. -/
theorem exists_isCappedOff_and_forall_fibre (hK : IsFibred K) (hT : T.IsZeroFramed)
    (hW : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) :
    (∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
      IsSeifertSurface K F ∧ Surface.IsOfType F (genus K) 1 0 ∧ Manifold3.IsCappedOff T F S) ∧
    ∀ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Set W),
      IsSeifertSurface K F → Surface.IsOfType F (genus K) 1 0 → Manifold3.IsCappedOff T F S →
        IsFibreSurface K F ∧
          (∃ (p : C(W, Circle)) (z : Circle), Bundle.IsFiberBundle S p ∧ p ⁻¹' {z} = S) ∧
            ∀ (p : C(W, Circle)) (Φ : Type u) [TopologicalSpace Φ] [CompactSpace Φ]
              [ConnectedSpace Φ], TopManifold.IsTopologicalManifold 2 Φ →
                Bundle.IsFiberBundle Φ p → Nonempty (Φ ≃ₜ S) := by
  refine ⟨hW.exists_isCappedOff hT, fun F S hF hg hS => ?_⟩
  obtain ⟨h1, p, z, hp, hz⟩ := exists_isFiberBundle_of_isFibred hK hF hg hS
  refine ⟨h1, ⟨p, z, hp, hz⟩, fun q Φ _ _ _ hΦ hq => ?_⟩
  have h := isSurfaceOfType_of_isCappedOff hW hg hS
  have := h.compactSpace
  have := h.connectedSpace
  exact nonempty_homeomorph_of_isFiberBundle hT hW hΦ (.ofOther h.orientable.1) hq hp

end FurtherTheorems.ZeroSurgery
