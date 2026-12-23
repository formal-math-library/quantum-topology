/-
Nearly symmetric almost complex structures as the almost complex structures that tame the induced
form off an open set and are the complex structure on it.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.Geometry.Manifold.SmoothConvergence.Endomorphism
import Canon.Lemmas.Links2.InducedArea.Form
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Structures

/-!
# Nearly symmetric structures tame the induced form

* `HeegaardFloer.isAlmostComplexPath_const_iff`: a path of almost complex structures that does not
  depend on its parameter is one almost complex structure.
* `HeegaardFloer.isNearlySymmetric_iff_isAlmostComplexStructure`: an almost complex structure of
  the symmetric product is nearly symmetric exactly when it is the complex structure on `V` and
  tames, off `V`, the form that the Kähler forms of the factors induce.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

/-- A path of almost complex structures that does not depend on its parameter is one almost complex
structure. -/
theorem isAlmostComplexPath_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} :
    IsAlmostComplexPath 𝓘(ℝ, E) (fun _ => J) ↔ IsAlmostComplexStructure J := by
  refine ⟨fun h => ?_, Symplectic.GromovCompactness.isAlmostComplexPath_const⟩
  obtain ⟨h1, h2⟩ := FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1 h
  refine ⟨fun x => ContinuousLinearMap.ext fun v => h1 0 ⟨le_rfl, zero_le_one⟩ x v,
    Manifold.contMDiff_endomorphism_iff.2 fun x => contMDiffOn_iff_contDiffOn.2 ?_⟩
  refine ((h2 x).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun y hy => ⟨⟨le_rfl, zero_le_one⟩, hy⟩).congr fun y hy => ?_
  exact (Symplectic.GromovCompactness.pathInChart_const_eq J x (p := (0, y)) hy).symm.trans
    (congrFun (FloerAnalysis.pathInChart_eq_coefficients (fun _ => J) x) (0, y))

/-- **Nearly symmetric structures.** Let `a`, `b` be the curves, `B` the marked points, `V` the
open set and `g` the Hermitian metric of a nearly symmetric structure. An almost complex structure
`J` of the symmetric product is nearly symmetric for them exactly when it is multiplication by `i`
on `V` and tames, off `V`, the form induced by the Kähler forms of the factors. -/
theorem isNearlySymmetric_iff_isAlmostComplexStructure {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    IsNearlySymmetric a b B V g J ↔
      IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g ∧ IsAlmostComplexStructure J ∧
        (∀ x ∈ V, ∀ v : Fin d → ℂ, J x v = Complex.I • v) ∧
          ∀ x ∉ V, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < Published2.InducedArea.form g x v (J x v) := by
  refine and_congr_right fun h =>
    (Published2.InducedArea.isNearlySymmetricPathFor_iff g h.2.2.2.1 _).trans ?_
  rw [isAlmostComplexPath_const_iff]
  exact and_congr_right fun _ => and_congr ⟨fun h' => h' 0 ⟨le_rfl, zero_le_one⟩, fun h' _ _ => h'⟩
    ⟨fun h' => h' 0 ⟨le_rfl, zero_le_one⟩, fun h' _ _ => h'⟩

end HeegaardFloer
