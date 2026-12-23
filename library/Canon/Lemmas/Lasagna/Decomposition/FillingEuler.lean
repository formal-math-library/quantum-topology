/-
The Euler characteristic of a filling with an inserted diagram.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.Decomposition.Euler

/-!
# The Euler characteristic of a filling with an inserted diagram

## Main results

* `Lasagna.eulerCharacteristic_of_isInsertion`: it is the sum of those of the two surfaces.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink} {bd : OrientedFramedLink I W}

/-- **Additivity for fillings.**  The Euler characteristic of an inserted surface is the sum of
those of its two parts. -/
theorem eulerCharacteristic_of_isInsertion (D : Diagram L₁ K)
    (F₂ : Filling o bd fun i : Option ι₂ => i.elim K L₂) (F : Filling o bd (Sum.elim L₁ L₂))
    (hbd : IsClosed bd.carrier) (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface)
    (hdis : Disjoint bd.carrier ((F₂.ball none).image)) :
    eulerCharacteristic F.surface.carrier =
      eulerCharacteristic F₂.surface.carrier + eulerCharacteristic D.surface.carrier :=
  eulerCharacteristic_of_isUnionAlong D hbd hdis F₂.disjoint' (F₂.inter_image' none)
    F₂.boundary_eq' h.2.2

end Lasagna

end
