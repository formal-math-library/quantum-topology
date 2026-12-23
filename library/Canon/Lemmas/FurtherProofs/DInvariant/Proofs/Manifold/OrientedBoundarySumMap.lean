import Canon.Manifold.OrientedBoundary

/-!
# Oriented boundaries of disjoint unions

* `FurtherProofs.DInvariant.Manifold.Orientation.IsBoundary.neg`: reversing both orientations
  keeps an oriented boundary. -/

open scoped Manifold ContDiff

open Module Set

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

namespace Orientation

section Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H' W] [IsManifold J 1 W]

/-- Reversing the orientations of a manifold and of its oriented boundary keeps the oriented
boundary. -/
theorem IsBoundary.neg {oM : Manifold.Orientation I M} {j : M → W} {oW : Manifold.Orientation J W}
    (h : oM.IsBoundary j oW) : (-oM).IsBoundary j (-oW) := by
  obtain ⟨hj, hemb, hr, hinj, hd, hor⟩ := h
  refine ⟨hj, hemb, hr, hinj, hd, fun x b c hc0 hci => ?_⟩
  have h1 := hor x b c hc0 hci
  have hb := b.orientation_eq_or_eq_neg (oM.toFun x)
  have hc := c.orientation_eq_or_eq_neg (oW.toFun (j x))
  constructor
  · intro hbn
    have hbn' : b.orientation = -oM.toFun x := hbn
    rcases hc with hc | hc
    · exact absurd ((h1.2 hc.symm).symm.trans hbn') (Module.Ray.ne_neg_self _)
    · exact (neg_neg c.orientation).symm.trans (congrArg Neg.neg hc.symm)
  · intro hcn
    have hcn' : c.orientation = -oW.toFun (j x) := hcn
    rcases hb with hb | hb
    · exact absurd ((h1.1 hb.symm).symm.trans hcn') (Module.Ray.ne_neg_self _)
    · exact (neg_neg b.orientation).symm.trans (congrArg Neg.neg hb.symm)

end Homeomorph

end Orientation

end FurtherProofs.DInvariant.Manifold
