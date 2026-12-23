/-
The 0-trace of a knot with a smooth corner is unique up to oriented diffeomorphism.
-/
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Unique

/-!
# Uniqueness of the 0-trace

Any two 0-traces of a knot with their corners rounded smoothly are diffeomorphic by a map that
preserves the orientations, and so are those of isotopic knots: this is the uniqueness of the
2-handlebody of a framed link, for a knot with framing zero.

## Main results

* `Kirby.IsSmoothZeroTrace.of_diffeomorphic`: the relation passes to diffeomorphic manifolds.
* `Kirby.IsSmoothZeroTrace.of_isotopicB`, `Kirby.IsSmoothZeroTrace.reverse`: isotopic knots have the
  same 0-traces, and so have a knot and its reverse.
* `Kirby.IsSmoothZeroTrace.orientedDiffeomorphic`,
  `Kirby.IsSmoothZeroTrace.orientedDiffeomorphic_of_isotopicB`: uniqueness.
-/

open Metric
open scoped Manifold ContDiff

namespace Kirby

section Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W'] [IsManifold I' 1 W'] {o' : Manifold.Orientation I' W'}
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The relation passes to oriented diffeomorphic manifolds. -/
theorem IsSmoothZeroTrace.of_diffeomorphic [IsManifold I ∞ W] (h : IsSmoothZeroTrace K W o)
    (hd : o.Diffeomorphic o') : IsSmoothZeroTrace K W' o' :=
  isSmoothZeroTrace_iff.2 ((isSmoothZeroTrace_iff.1 h).of_diffeomorphic hd)

/-- **A 0-trace of a knot is a 0-trace of every isotopic knot**, with a smooth corner. -/
theorem IsSmoothZeroTrace.of_isotopicB (h : IsSmoothZeroTrace K W o) (hK : K.IsotopicB K') :
    IsSmoothZeroTrace K' W o :=
  isSmoothZeroTrace_iff.2 ((isSmoothZeroTrace_iff.1 h).of_isotopicB
    ⟨Equiv.refl _, fun _ => false, hK, fun _ => rfl⟩)

/-- **A 0-trace of a knot is a 0-trace of the knot reversed**, with a smooth corner. -/
theorem IsSmoothZeroTrace.reverse (h : IsSmoothZeroTrace K W o) :
    IsSmoothZeroTrace K.reverse W o :=
  isSmoothZeroTrace_iff.2 ((isSmoothZeroTrace_iff.1 h).of_isotopicB
    ⟨Equiv.refl _, fun _ => true, .refl K.reverse, fun _ => rfl⟩)

end Relation

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}

/-- **The 0-trace of a knot is unique**: any two, their corners rounded smoothly, are diffeomorphic
by a map that preserves the orientations. -/
theorem IsSmoothZeroTrace.orientedDiffeomorphic (h : IsSmoothZeroTrace K W o)
    (h' : IsSmoothZeroTrace K W' o') : o.Diffeomorphic o' :=
  (isSmoothZeroTrace_iff.1 h).orientedDiffeomorphic (isSmoothZeroTrace_iff.1 h')

/-- **The 0-trace of a knot is unique**: the 0-traces of isotopic knots, their corners rounded
smoothly, are diffeomorphic by a map that preserves the orientations. -/
theorem IsSmoothZeroTrace.orientedDiffeomorphic_of_isotopicB (h : IsSmoothZeroTrace K W o)
    (h' : IsSmoothZeroTrace K' W' o') (hK : K.IsotopicB K') : o.Diffeomorphic o' :=
  (h.of_isotopicB hK).orientedDiffeomorphic h'

end Kirby
