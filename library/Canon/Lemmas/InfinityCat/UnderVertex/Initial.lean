import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialTriples
import Canon.Lemmas.InfinityCat.UnderVertex.Basic

/-!
# The degenerate edge is initial among the arrows out of a vertex

The arrows out of a vertex of a quasicategory contract onto the degenerate edge, so it is a
strongly initial vertex among them.

## Main results

* `InfinityCat.underVertex.isStronglyInitial_idVertex`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.underVertex

variable {X : SSet.{u}} [Quasicategory X] (a : X _⦋0⦌)

/-- The degenerate edge is a strongly initial vertex among the arrows out of a vertex. -/
theorem isStronglyInitial_idVertex : IsStronglyInitial (idVertex a) := by
  have := (leftFibrations_forget a).innerFibration
  have : Quasicategory (underVertex a) := quasicategory_of_innerFibration (forget a)
  have hc : SSet.yonedaEquiv.symm (idVertex a) =
      (SSet.const (idVertex a) : (Δ[0] : SSet.{u}) ⟶ underVertex a) :=
    SSet.yonedaEquiv_symm_zero _
  have : Mono (SSet.yonedaEquiv.symm (idVertex a)) := by
    have : ∀ m, Mono ((SSet.yonedaEquiv.symm (idVertex a)).app m) := fun m =>
      (mono_iff_injective _).2 fun x y _ =>
        stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  refine isStronglyInitial_of_leftAnodyne (leftAnodyne_of_deformation _
    (stdSimplex.isTerminalObj₀.from _) (collapse a) (stdSimplex.isTerminalObj₀.from _)
    (by rw [ι₀_collapse, hc, comp_const]) (ι₁_collapse a) ?_)
  rw [hc, comp_const]
  exact (const_collapse a _).symm

end InfinityCat.underVertex
