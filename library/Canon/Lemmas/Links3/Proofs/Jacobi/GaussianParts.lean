/-
The parts of a Gaussian integral of Jacobi diagrams used in its computation.
-/
import Canon.Lemmas.Jacobi.GaussianParts.GroupLike
import Canon.Lemmas.Jacobi.GaussianParts.StrutAction
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower
import Canon.Published2.JacobiDiagram.HomogeneousPart
import Canon.Published2.JacobiDiagram.Strut
import Canon.Published3.JacobiDiagram.ColouredCoproduct
import Canon.Published3.JacobiDiagram.WheelsSeries

/-!
# The parts of a Gaussian integral

The formal Gaussian integral of a series of coloured open diagrams is computed with numbered struts,
the series of wheels at a colour, the splitting of a diagram into two parts, and the terms of one
degree. They are the disjoint union of struts, the series whose exponential is the wheels element,
the coproduct and the projections onto the homogeneous parts.

## Main results

* `Published3.Links.strutsGraph_eq_struts`: the struts.
* `Published3.Links.wheelsLog_eq_wheelsSeries`: the series of wheels.
* `Published3.Links.splitHom_eq_colouredCoproduct`: the coproduct.
* `Published3.Links.degreeTerm_eq_homogeneousPart`: the terms of one degree.
-/

namespace Published3.Links

open _root_.Jacobi _root_.Jacobi.GaussianParts JacobiDiagram

/-- The graph of struts numbered by `U` is the disjoint union of struts, one for each element of
`U`, with the names `false` and `true` for the two ends of a strut. -/
theorem strutsGraph_eq_struts (U : Type) [Fintype U] :
    strutsGraph U = (Published2.JacobiDiagram.struts U).relabelLegs
      ((Equiv.refl U).prodCongr finTwoEquiv) :=
  Diagram.ext fun x => by
    rcases x with ⟨v, _⟩ | ⟨u, b⟩
    · exact v.elim
    · cases b <;> rfl

/-- The series of the wheels at a colour, weighted by the modified Bernoulli numbers, is the series
whose exponential is the wheels element at that colour. -/
theorem wheelsLog_eq_wheelsSeries (k : Type*) [Field k] [CharZero k] {p : ℕ} (x : Colour p) :
    wheelsLog k x = wheelsSeries k x := by
  refine GradedCompletion.ext fun m => ?_
  have hw : atColour k x (wheel k m) =
      TangleSpace.of k (colourKinds p) ((wheelDiagram m).colourLegs x) := by
    rw [wheel, atColour, AlgHom.ofLinearMap_apply, recolour_of, of_eq_openClass]
    refine congrArg (fun c => openClass k c ((wheelDiagram m).graph.cls k)) (funext fun l => ?_)
    refine (((wheelDiagram m).colourLegs x).site_eq_of_mem ?_).symm
    obtain ⟨u, h⟩ := (wheelDiagram m).legs_cover l
    exact (congrArg (l ∈ ·) (if_pos rfl)).mpr h
  rw [component_wheelsLog, hw]
  exact (PowerSeries.coeff_mk m fun m => algebraMap ℚ k (modifiedBernoulli m) •
    TangleSpace.of k (colourKinds p) ((wheelDiagram m).colourLegs x)).symm

/-- The splitting of a coloured open diagram into two parts is the coproduct. -/
theorem splitHom_eq_colouredCoproduct (k : Type*) [CommRing k] (p : ℕ) :
    (splitHom k p).toLinearMap = colouredCoproduct k p :=
  TangleSpace.hom_ext fun _ => rfl

/-- The part of degree `n` of a combination of coloured open diagrams is its homogeneous part of
degree `n`. -/
theorem degreeTerm_eq_homogeneousPart (k : Type*) [Field k] (p n : ℕ) :
    degreeTerm (k := k) (p := p) n =
      Published2.JacobiDiagram.homogeneousPart k (colourKinds p) n :=
  TangleSpace.hom_ext fun _ => rfl

end Published3.Links
