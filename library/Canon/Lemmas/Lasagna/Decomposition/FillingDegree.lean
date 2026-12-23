/-
The bidegree of a labelled filling.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lasagna.SkeinModule

/-!
# The bidegree of a labelled filling

## Main results

* `Lasagna.degree_ofFilling`: it does not depend on the numbering of the balls.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace Lasagna

universe w v

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {bd : OrientedFramedLink I W}

/-- The bidegree of a filling with labels does not depend on the numbering of its balls. -/
theorem degree_ofFilling {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}
    (F : Filling o bd L) (d : κ → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    (LabelledFilling.ofFilling F d v).degree = F.surface.degree N d :=
  congrArg (· + ((0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic F.surface.carrier) :
    ℤ × ℤ)) ((monoEquivOfFin κ rfl).toEquiv.sum_comp d)

end Lasagna
