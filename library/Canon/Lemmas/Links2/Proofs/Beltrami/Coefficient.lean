/-
The Beltrami coefficient of a deformation and that of a map of the plane.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.AdaptedChart
import Canon.Published2.Beltrami.Coefficient

/-!
# The two definitions of the Beltrami coefficient

`FloerAnalysis.Beltrami.Deformation.coefficient` is attached to a map `e` between two Riemann
surfaces and a weight `τ t`; `Published2.Beltrami.coefficient` belongs to a map of the plane. The
first is `τ t` times the second, where `e` is read in the preferred charts at the point and at its
image. For maps of the plane no chart is needed, and the weight `1` gives back the second notion.

## Main results

* `Published2.Links.Beltrami.coefficient_eq`: the comparison on Riemann surfaces.
* `Published2.Links.Beltrami.coefficient_eq_of_plane`: the comparison in the plane.
* `Published2.Links.Beltrami.exists_deformation`: every smooth map of the plane with positive
  determinants has a deformation whose coefficient is the one of the map.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Beltrami

open FloerAnalysis.Beltrami

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- The coefficient of a deformation at the point `p` is the weight times the Beltrami coefficient
of the map read in the preferred charts at `p` and at the image of `p`. -/
theorem coefficient_eq (D : Deformation S S') (t : ℝ) (p : S) :
    D.coefficient t p = D.weight t * Published2.Beltrami.coefficient
      (chartAt ℂ (D.map p) ∘ D.map ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map p =
      fderiv ℝ (chartAt ℂ (D.map p) ∘ D.map ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
    rw [(D.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt]
    rfl
  rw [Deformation.coefficient, h]
  rfl

/-- For maps of the plane, the coefficient of a deformation is the weight times the Beltrami
coefficient of the map. -/
theorem coefficient_eq_of_plane (D : Deformation ℂ ℂ) (t : ℝ) (z : ℂ) :
    D.coefficient t z = D.weight t * Published2.Beltrami.coefficient D.map z :=
  coefficient_eq D t z

/-- A smooth map of the plane whose derivatives have positive determinants is the map of a
deformation whose coefficient is the Beltrami coefficient of the map at every parameter. -/
theorem exists_deformation {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hdet : ∀ z, 0 < (fderiv ℝ f z).det) :
    ∃ D : Deformation ℂ ℂ, D.map = f ∧
      ∀ t z, D.coefficient t z = Published2.Beltrami.coefficient f z := by
  refine ⟨⟨f, hf.contMDiff, fun p => by rw [mfderiv_eq_fderiv]; exact hdet p, fun _ => 1,
    contDiff_const, by simp⟩, rfl, fun t z => ?_⟩
  rw [coefficient_eq_of_plane]
  simp

end Published2.Links.Beltrami
