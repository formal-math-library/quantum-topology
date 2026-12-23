/-
A flat band along the core of the thickened annulus is isotopic to the vertical band over it.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Skein.FramedSkeinModule
import Canon.Surface.Annulus

/-!
# Turning a band around the core

In `(Circle × ℝ) × ℝ` the coordinate across the annulus and the height make a plane. A family of
invertible affine maps of this plane carries a band along the core from the annulus to the
vertical one.

## Main results

* `Homfly.TorusPlacement.mk_coreTurn_eq`: a family of bands and its image under the end of the
  turn have one isotopy class.
-/

noncomputable section

namespace Homfly.TorusPlacement

open scoped Manifold ContDiff
open Skein Set Function Real

/-- The affine map of the plane at the time `u` of the turn: the translation by `1`, the map
`(x, h) ↦ (cos θ x - sin θ h, 8 sin θ x + cos θ h)` at the angle `θ = π u / 2`, and the translation
by `u - 1`. -/
def coreTurn (u : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1, u - 1 + (cos (π / 2 * u) * (q.1.2 + 1) - sin (π / 2 * u) * q.2)),
    8 * sin (π / 2 * u) * (q.1.2 + 1) + cos (π / 2 * u) * q.2)

/-- The inverse of `coreTurn u`. -/
def coreTurnInv (u : ℝ) (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1,
      (cos (π / 2 * u) * (q.1.2 - (u - 1)) + sin (π / 2 * u) * q.2) /
          (cos (π / 2 * u) ^ 2 + 8 * sin (π / 2 * u) ^ 2) - 1),
    (cos (π / 2 * u) * q.2 - 8 * sin (π / 2 * u) * (q.1.2 - (u - 1))) /
      (cos (π / 2 * u) ^ 2 + 8 * sin (π / 2 * u) ^ 2))

/-- The determinant of the turn is positive. -/
theorem coreTurn_det_pos (u : ℝ) : 0 < cos (π / 2 * u) ^ 2 + 8 * sin (π / 2 * u) ^ 2 := by
  nlinarith [sin_sq_add_cos_sq (π / 2 * u), sq_nonneg (sin (π / 2 * u))]

/-- `coreTurnInv u` undoes `coreTurn u`. -/
theorem coreTurnInv_coreTurn (u : ℝ) (q : (Circle × ℝ) × ℝ) :
    coreTurnInv u (coreTurn u q) = q := by
  have hD := (coreTurn_det_pos u).ne'
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> simp only [coreTurn, coreTurnInv] <;>
    revert hD <;> generalize cos (π / 2 * u) = c <;> generalize sin (π / 2 * u) = d <;> intro hD
  · rw [sub_eq_iff_eq_add, div_eq_iff hD]
    ring
  · rw [div_eq_iff hD]
    ring

/-- The turn starts at the identity. -/
theorem coreTurn_zero (q : (Circle × ℝ) × ℝ) : coreTurn 0 q = q := by
  refine Prod.ext (Prod.ext rfl ?_) ?_ <;> simp [coreTurn]

/-- The turn ends with the quarter turn about the core at `x = -1`, moved to `x = 0`. -/
theorem coreTurn_one (q : (Circle × ℝ) × ℝ) :
    coreTurn 1 q = ((q.1.1, -q.2), 8 * (q.1.2 + 1)) := by
  simp [coreTurn]

/-- The turn is smooth, jointly in the time and the point. -/
theorem contMDiff_coreTurn :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => coreTurn x.1 x.2 := by
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => (x.1, x.2.1.2, x.2.2) :=
    contMDiff_fst.prodMk_space ((contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      (contMDiff_snd.comp contMDiff_snd))
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) (𝓡 1) ∞
      fun x : ℝ × ((Circle × ℝ) × ℝ) => x.2.1.1 :=
    contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      p.1 - 1 + (cos (π / 2 * p.1) * (p.2.1 + 1) - sin (π / 2 * p.1) * p.2.2) := by fun_prop
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      8 * sin (π / 2 * p.1) * (p.2.1 + 1) + cos (π / 2 * p.1) * p.2.2 := by fun_prop
  have hxy := hx.contMDiff.comp hv
  have hhy := hh.contMDiff.comp hv
  exact (hc.prodMk hxy).prodMk hhy

/-- The inverse of the turn is smooth. -/
theorem contMDiff_coreTurnInv (u : ℝ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (coreTurnInv u) := by
  have hv : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : (Circle × ℝ) × ℝ => (q.1.2, q.2) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (cos (π / 2 * u) * (p.1 - (u - 1)) + sin (π / 2 * u) * p.2) /
          (cos (π / 2 * u) ^ 2 + 8 * sin (π / 2 * u) ^ 2) - 1 := by fun_prop
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (cos (π / 2 * u) * p.2 - 8 * sin (π / 2 * u) * (p.1 - (u - 1))) /
        (cos (π / 2 * u) ^ 2 + 8 * sin (π / 2 * u) ^ 2) := by fun_prop
  exact ((contMDiff_fst.comp contMDiff_fst).prodMk (hx.contMDiff.comp hv)).prodMk
    (hh.contMDiff.comp hv)

/-- The turn carries a family of bands to a family of bands. -/
theorem isBandFamily_coreTurn (u : ℝ) {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => coreTurn u (b i p) := by
  have hs : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (coreTurn u) :=
    contMDiff_coreTurn.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : coreTurnInv u ∘ coreTurn u = id := funext (coreTurnInv_coreTurn u)
  refine hb.comp_of_injOn hs (LeftInverse.injective (coreTurnInv_coreTurn u)).injOn
    (fun x _ => ?_) fun x _ => BoundarylessManifold.isInteriorPoint
  have h := mfderiv_comp x ((contMDiff_coreTurnInv u).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (x := x) (by simp))
  rw [hinv, mfderiv_id] at h
  intro v w hvw
  exact (DFunLike.congr_fun h v).trans
    ((congrArg (mfderiv _ _ (coreTurnInv u) _) hvw).trans (DFunLike.congr_fun h w).symm)

/-- A family of bands and the family moved by the end of the turn have one isotopy class. -/
theorem mk_coreTurn_eq {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    OrientedLinkClass.mk b hb =
      OrientedLinkClass.mk (fun i p => coreTurn 1 (b i p)) (isBandFamily_coreTurn 1 hb) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => coreTurn u (b i p), Equiv.refl _, fun _ => 1,
      fun i => contMDiff_coreTurn.comp
        (contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff)),
      fun u _ => isBandFamily_coreTurn u hb, fun _ => abs_one,
      by funext i p; simp [coreTurn_zero], fun i s t => by simp⟩)

end Homfly.TorusPlacement
