/-
Gradings of a diagram from gradings of its image under a diffeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading

/-!
# Gradings along diffeomorphisms

A diffeomorphism of the surface which preserves orientation carries the classes of discs, their
Maslov indices and their domains.  So gradings of the image of a diagram are gradings of the
diagram.

## Main results

* `FurtherNotions.KnotFloer.IsBigraded.of_pushforward`.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FloerAnalysis

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ)

/-- A domain of a class is, read on the image surface, one of the image class. -/
theorem isDomain_pushClass {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {P : D.Surface → ℤ}
    (hP : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P) :
    IsDomain (range ∘ (D.pushforward h hh).lower) (range ∘ (D.pushforward h hh).upper)
      (D.pushClass h hh x y φ) (P ∘ h.symm) := fun q hq n => by
  have e : ∀ c : Fin D.d → Circle → D.Surface,
      (range ∘ fun i => h ∘ c i) = fun k => h.toHomeomorph '' (range ∘ c) k := fun c =>
    funext fun k => range_comp h (c k)
  have hq' : q ∈ offCurves (range ∘ fun i => h ∘ D.lower i) (range ∘ fun i => h ∘ D.upper i) := hq
  rw [e, e, FloerAnalysis.offCurves_image] at hq'
  obtain ⟨p, hp, rfl⟩ := hq'
  refine (D.isClassMultiplicity_pushClass_iff h hh x y φ p n).trans ((hP p hp n).trans ?_)
  rw [comp_apply, show h.symm (h.toHomeomorph p) = p from h.symm_apply_apply p]

/-- **Gradings of the image** of a diagram under a diffeomorphism are gradings of the diagram. -/
theorem IsBigraded.of_pushforward {z : Set D.Surface}
    {M A : (D.pushforward h hh).Generator → ℤ}
    (H : IsBigraded (D.pushforward h hh) (h '' z) M A) :
    IsBigraded D z (M ∘ D.pushGenerator h hh) (A ∘ D.pushGenerator h hh) where
  joined x y := (H.joined (D.pushGenerator h hh x) (D.pushGenerator h hh y)).map
    (D.pushClass h hh x.1 y.1).symm
  eq_sub x y φ μ P hμ hP := by
    have hz : ∑ᶠ q ∈ h '' z, P (h.symm q) = ∑ᶠ p ∈ z, P p := by
      rw [finsum_mem_image (show Injective h from h.injective).injOn]
      simp only [h.symm_apply_apply]
    simpa only [comp_apply, h.symm_apply_apply, hz] using
      H.eq_sub (D.pushGenerator h hh x) (D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ) μ
        (P ∘ h.symm) ((D.isMaslovIndex_pushClass_iff h hh x y φ μ).2 hμ)
        (isDomain_pushClass h hh hP)

end FurtherNotions.KnotFloer
