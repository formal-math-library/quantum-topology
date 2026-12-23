import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Published2.AmbientIsotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A turn of the three-sphere that exchanges two solid tori

## Main definitions and results

* `Published2.Links.sphereIsotopy`: the ambient isotopy of the unit sphere of `ℝ⁴` given by a smooth
  family of maps of `ℝ⁴` that keep the norm.
* `Published2.Links.exists_sphereTurn`: an ambient isotopy of the sphere that turns the plane of the
  first two coordinates into the plane of the last two.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Published2.Links

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private theorem contMDiff_restrict {R : ℝ → E4 → E4} (hR : ContDiff ℝ ∞ fun p : ℝ × E4 => R p.1 p.2)
    (hn : ∀ t (x : sphere (0 : E4) 1), R t x ∈ sphere (0 : E4) 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : E4) 1 => (⟨R p.1 p.2, hn p.1 p.2⟩ : sphere (0 : E4) 1) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E4) ∞
      fun p : ℝ × sphere (0 : E4) 1 => (p.1, (p.2 : E4)) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  have h' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      fun p : ℝ × sphere (0 : E4) 1 => R p.1 (p.2 : E4) := hR.contMDiff.comp h
  exact h'.codRestrict_sphere fun p => hn p.1 p.2

/-- The ambient isotopy of the unit sphere of `ℝ⁴` given by a smooth family `R t` of maps of `ℝ⁴`
that keep the sphere, start at the identity and are inverted by changing the sign of `t`. -/
def sphereIsotopy (R : ℝ → E4 → E4) (hR : ContDiff ℝ ∞ fun p : ℝ × E4 => R p.1 p.2)
    (hn : ∀ t (x : sphere (0 : E4) 1), R t x ∈ sphere (0 : E4) 1) (h0 : ∀ x, R 0 x = x)
    (hinv : ∀ t x, R (-t) (R t x) = x) : AmbientIsotopy (𝓡 3) (sphere (0 : E4) 1) where
  track :=
    { toFun := fun p => (p.1, ⟨R p.1 p.2, hn p.1 p.2⟩)
      invFun := fun p => (p.1, ⟨R (-p.1) p.2, hn (-p.1) p.2⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (hinv _ _))
      right_inv := fun p => Prod.ext rfl (Subtype.ext (by simpa using hinv (-p.1) p.2))
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_restrict hR hn)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contMDiff_restrict hR hn).comp (contMDiff_fst.neg.prodMk contMDiff_snd)) }
  fst_track _ := rfl
  track_zero x := Prod.ext rfl (Subtype.ext (h0 x))

/-- There is an ambient isotopy of the unit sphere of `ℝ⁴` that exchanges the planes of the first
two and of the last two coordinates. -/
theorem exists_sphereTurn : ∃ F : AmbientIsotopy (𝓡 3) (sphere (0 : E4) 1),
    ∀ x, (F.stage 1 x : E4) = !₂[-(x : E4) 2, -(x : E4) 3, (x : E4) 0, (x : E4) 1] := by
  set R : ℝ → E4 → E4 := fun t x =>
    !₂[cos (t * (π / 2)) * x 0 - sin (t * (π / 2)) * x 2,
      cos (t * (π / 2)) * x 1 - sin (t * (π / 2)) * x 3,
      sin (t * (π / 2)) * x 0 + cos (t * (π / 2)) * x 2,
      sin (t * (π / 2)) * x 1 + cos (t * (π / 2)) * x 3] with hR
  have hx : ∀ i, ContDiff ℝ ∞ fun p : ℝ × E4 => p.2 i := fun i =>
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × E4 => cos (p.1 * (π / 2)) :=
    contDiff_cos.comp (contDiff_fst.mul contDiff_const)
  have hs : ContDiff ℝ ∞ fun p : ℝ × E4 => sin (p.1 * (π / 2)) :=
    contDiff_sin.comp (contDiff_fst.mul contDiff_const)
  have hsmooth : ContDiff ℝ ∞ fun p : ℝ × E4 => R p.1 p.2 := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact (hc.mul (hx 0)).sub (hs.mul (hx 2))
    · exact (hc.mul (hx 1)).sub (hs.mul (hx 3))
    · exact (hs.mul (hx 0)).add (hc.mul (hx 2))
    · exact (hs.mul (hx 1)).add (hc.mul (hx 3))
  have hnorm : ∀ t x, ‖R t x‖ = ‖x‖ := fun t x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [hR, norm_eq_abs, sq_abs, Fin.sum_univ_four]
    simp
    nlinarith [sin_sq_add_cos_sq (t * (π / 2))]
  have hinv : ∀ t x, R (-t) (R t x) = x := fun t x => by
    have h := sin_sq_add_cos_sq (t * (π / 2))
    ext i
    fin_cases i
    · simp [hR]
      linear_combination x 0 * h
    · simp [hR]
      linear_combination x 1 * h
    · simp [hR]
      linear_combination x 2 * h
    · simp [hR]
      linear_combination x 3 * h
  have h0 : ∀ x, R 0 x = x := fun x => by
    ext i
    fin_cases i <;> simp [hR]
  refine ⟨sphereIsotopy R hsmooth (fun t x => by simp [hnorm]) h0 hinv, fun x => ?_⟩
  change R 1 x = _
  simp [hR]

end Published2.Links
