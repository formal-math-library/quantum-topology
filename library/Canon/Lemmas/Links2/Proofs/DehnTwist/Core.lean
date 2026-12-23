/-
The cores of bands: the notion of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Other.Proofs.Manifold.Surface.BoundingPair
import Canon.Topology.Knot.LinkingNumber

/-!
# Cores of bands

The core `Canon.Band.core e` of a band `e` of the proofs is the image of the axis of the plane.  For
an annular band in a surface it is the core of the official annular band, and for a band in space
it is the core of the official knotted band.

## Main results

* `Published2.Links.DehnTwist.core_eq_range_core`, `Published2.Links.DehnTwist.core_openBand`: bands
  in surfaces.
* `Published2.Links.DehnTwist.core_knottedBand`: bands in `ℝ³`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S]

/-- The core of a map of the plane that factors through the circle is the image of the circle. -/
private theorem range_comp_exp {X : Type*} (f : Circle → X) :
    (range fun x : ℝ => f (Circle.exp (2 * Real.pi * x))) = range f := by
  refine subset_antisymm (range_subset_iff.2 fun x => mem_range_self _)
    (range_subset_iff.2 fun z => ?_)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨t / (2 * Real.pi), by simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩

/-- The core of an official annular band is the core, in the sense of the proofs, of the open band
inside it. -/
theorem core_openBand [IsManifold I ∞ S] [T2Space S] (b : AnnularBand I S) :
    Canon.Band.core (openBand b) = range b.core := by
  rw [← range_comp_exp b.core]
  exact congrArg range (funext (openBand_zero b))

/-- The core of an open band in the sense of the proofs is the core of the official annular band
that is its closed part. -/
theorem core_eq_range_core [IsManifold I ∞ S] [T2Space S] {e : ℝ × ℝ → S}
    (he : Canon.IsAnnularBand I e) : Canon.Band.core e = range (middleBand he).core := by
  rw [← range_comp_exp (middleBand he).core]
  refine congrArg range (funext fun x => ?_)
  refine Eq.trans ?_ (middleBand_apply he x ⟨1 / 2, by norm_num, by norm_num⟩).symm
  exact congrArg e (Prod.ext rfl (by norm_num))

/-- The official core of a knotted band in `ℝ³`, which is half-way up the band, is its core in the
sense of the proofs when the heights are measured from there. -/
theorem core_knottedBand (b : KnottedBand) :
    Canon.Band.core (fun q : ℝ × ℝ => b.toFun (Circle.exp (2 * Real.pi * q.1), 1 / 2 + q.2)) =
      range b.core := by
  rw [← range_comp_exp b.core]
  refine congrArg range (funext fun x => ?_)
  simp only [add_zero]
  rfl

end Published2.Links.DehnTwist
