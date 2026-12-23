/-
Null-homologous closed curves and null-homologous knots.
-/
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Manifold3.KnotDiagram
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# Null-homologous curves and knots

`Canon.IsNullHomologousCurve` is a condition on a closed curve parametrised by the unit circle,
`Knot.Link.IsNullHomologous` one on a smooth knot, which is a periodic curve on the line.  A knot
`K` is the closed curve `exp (i t) ↦ K t`, and for that curve the two conditions agree.

## Main results

* `Published3.Links.isNullHomologousCurve_iff`: the two conditions agree for a knot read as a
  closed curve.
* `Published3.Links.exists_isNullHomologousCurve_iff`: every knot is such a closed curve.
-/

open scoped Manifold

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A closed curve `γ` and a path `p` that runs once along it, from the same point, are
null-homologous together. -/
theorem isNullHomologousCurve_iff_of_path {X : Type*} [TopologicalSpace X] (γ : C(Circle, X))
    {x : X} (p : Path x x) (h : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t) :
    Canon.IsNullHomologousCurve γ ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  obtain rfl : γ 1 = x := by simpa using h 0
  have hp : Canon.circlePath.map γ.continuous = p := Path.ext (funext h)
  rw [← hp]
  exact ofMul_eq_zero

/-- A smooth knot `K`, read as the closed curve `γ` with `γ (exp (i t)) = K t`, is null-homologous
in the sense of `Canon.IsNullHomologousCurve` exactly when it is so in the official sense. -/
theorem isNullHomologousCurve_iff (K : Knot.Link I M 1) (γ : C(Circle, M))
    (h : ∀ t, γ (Circle.exp t) = K 0 t) : Canon.IsNullHomologousCurve γ ↔ K.IsNullHomologous :=
  isNullHomologousCurve_iff_of_path γ K.loop fun _ => h _

/-- Every smooth knot `K` is a closed curve `γ`, with `γ (exp (i t)) = K t`, and it is
null-homologous in the official sense exactly when `γ` satisfies `Canon.IsNullHomologousCurve`. -/
theorem exists_isNullHomologousCurve_iff (K : Knot.Link I M 1) :
    ∃ γ : C(Circle, M), (∀ t, γ (Circle.exp t) = K 0 t) ∧
      (Canon.IsNullHomologousCurve γ ↔ K.IsNullHomologous) := by
  obtain ⟨γ, hγ⟩ := Circle.exists_continuousMap_comp_exp (K.contMDiff 0).continuous (K.periodic 0)
  exact ⟨γ, hγ, isNullHomologousCurve_iff K γ hγ⟩

end Published3.Links
