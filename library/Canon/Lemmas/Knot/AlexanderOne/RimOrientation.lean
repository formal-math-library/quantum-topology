/-
The orientation of the exterior of thin tori.
-/
import Canon.Lemmas.Knot.AlexanderOne.Rim
import Canon.Lemmas.Manifold.IntersectionPullback
import Canon.Manifold.Orientation.Euclidean

/-!
# The orientation of the exterior of thin tori

The exterior of thin tori carries the orientation pulled back from four-space, and for it the
signs of intersection points are those in four-space.

## Main definitions

* `Knot.AlexanderOne.Rim.exteriorOrientation`

## Main results

* `Knot.AlexanderOne.Rim.intersectionSign_exteriorOrientation`
-/

open Set Module
open scoped Manifold ContDiff
open TopManifold.Compression (Coords)

noncomputable section

namespace Knot.AlexanderOne.Rim

variable {ι : Type*} [Finite ι] {U : Set (EuclideanSpace ℝ (Fin 4))}
  {ρ : ι → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}
  (hρ : ∀ i, IsRim (ρ i) U)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) (hU : IsOpen U)

/-- The charts of the exterior. -/
abbrev exteriorCharts : ChartedSpace (EuclideanHalfSpace 4) (exterior U ρ) :=
  Manifold.SubdomainChart.chartedSpace (exists_subdomainChart hρ hd hU)

/-- The charts of the exterior are of class `C¹`. -/
theorem isManifold_one_exterior :
    letI := exteriorCharts hρ hd hU
    IsManifold (𝓡∂ 4) 1 (exterior U ρ) :=
  letI := exteriorCharts hρ hd hU
  haveI := Manifold.SubdomainChart.isManifold (exists_subdomainChart hρ hd hU)
  IsManifold.of_le (m := 1) (n := ∞) (by simp)

/-- The orientation pulled back from four-space. -/
def exteriorOrientation :
    letI := exteriorCharts hρ hd hU
    haveI := isManifold_one_exterior hρ hd hU
    Manifold.Orientation (𝓡∂ 4) (exterior U ρ) :=
  letI := exteriorCharts hρ hd hU
  haveI := isManifold_one_exterior hρ hd hU
  (Manifold.Orientation.euclidean 4).comap Subtype.val
    ((Manifold.SubdomainChart.contMDiff_val (exists_subdomainChart hρ hd hU)).of_le (by simp))
    (Manifold.SubdomainChart.bijective_mfderiv_val (exists_subdomainChart hρ hd hU))

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}

/-- **Signs in the exterior are signs in four-space.** -/
theorem intersectionSign_exteriorOrientation {f : A → exterior U ρ} {g : B → exterior U ρ}
    {a : A} {b : B} :
    letI := exteriorCharts hρ hd hU
    haveI := isManifold_one_exterior hρ hd hU
    MDifferentiableAt IA (𝓡∂ 4) f a → MDifferentiableAt IB (𝓡∂ 4) g b →
      Manifold.intersectionSign oA oB (exteriorOrientation hρ hd hU) f g a b =
        Manifold.intersectionSign oA oB (Manifold.Orientation.euclidean 4)
          (Subtype.val ∘ f) (Subtype.val ∘ g) a b := by
  let _ := exteriorCharts hρ hd hU
  have := isManifold_one_exterior hρ hd hU
  intro hf hg
  exact Manifold.intersectionSign_comap _ _ _ Subtype.val_injective hf hg

end Knot.AlexanderOne.Rim
