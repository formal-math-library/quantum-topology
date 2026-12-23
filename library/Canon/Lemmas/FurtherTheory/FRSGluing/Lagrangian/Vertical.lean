/-
The classes of the cobordism back from a cut surface agree along its vertical lines.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCobordism
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Vanishing

/-!
# Restriction to the two ends of the cobordism back from a cut surface

Off the circles the cobordism back from a cut surface is a cylinder, so a class of cohomology of it
has the same restrictions from both ends to what is left of the old surface.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.IsCobordism.map_inEnd`.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}

/-- What is left of a surface off the circles, as a map to the surface. -/
def offCircles {X : Type} [TopologicalSpace X] (f : ι → S2 → X) : C(↥(equators f)ᶜ, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- **A class of the cobordism has the same restrictions from both ends to what is left of the old
surface.** -/
theorem CutPieces.IsCobordism.map_inEnd {K : CutPieces (M := E.surface) f ε Γ.surface}
    {N : DecoratedCobordism Γ E} {proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier}
    (h : K.IsCobordism N proj) (w : singularCohomologyB ℝ N.toBordismB.carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 K.restMap (singularCohomologyB.map ℝ ℝ 1 N.toBordismB.inEnd w) =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f)
        (singularCohomologyB.map ℝ ℝ 1 N.toBordismB.outEnd w) := by
  have H : (N.toBordismB.inEnd.comp K.restMap).Homotopic
      (N.toBordismB.outEnd.comp (offCircles f)) :=
    ⟨{  toFun := fun q => proj (q.1, K.restMap q.2)
        continuous_toFun := h.continuous.comp (by fun_prop)
        map_zero_left := fun x => by
          have e : cylinderInCollar Γ.surface.carrier (halfLineMk 0, K.rest x) =
              ((0 : unitInterval), K.rest x) := by
            refine Prod.ext (Subtype.ext ?_) rfl
            rw [cylinderInCollar_fst]
            simp [collarProfile]
          exact (congrArg proj e).symm.trans (h.bottom (halfLineMk 0, K.rest x))
        map_one_left := fun x => h.top x x.2 }⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp, singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 H]

end FurtherTheory.FRSGluing
