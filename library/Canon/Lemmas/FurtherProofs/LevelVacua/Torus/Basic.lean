/-
The closed torus and its cut along a circle.
-/
import Canon.Lemmas.Bordism.MarkedTorusComposite
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutTwist
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Shear

/-!
# The closed torus

The torus `ℝ² / ℤ²` without marked points, cut along the circle `x₀ = 0` into the sphere marked at
its two poles.  Its linear maps act on the space of a modular functor; among them are a quarter turn
and the twist along the circle, which satisfy the relation of the modular group.

## Main definitions

* `LevelVacua.torusCut`: the cut.
* `LevelVacua.poleTurn`: the twist of the sphere by a turn near a pole.
* `LevelVacua.torusHom`: linear maps of the torus as morphisms.
* `LevelVacua.quarterTurn`, `LevelVacua.seamTwist`: the matrices of the two maps.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks FarTopology.PlumbedTorus
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff Topology

namespace LevelVacua

/-- The sphere marked at its two poles. -/
def poleSphere : MarkedSurface :=
  markedPoleSphere 0 ∅ fun _ => planeRay 0

/-- The cut of the closed torus along the circle `x₀ = 0`. -/
def torusCut : SurfaceCut plainTorusOne where
  source := poleSphere
  target := plainTorusOne
  fst := northPoint 0 ∅ _
  snd := southPoint 0 ∅ _
  glueingMap := poleGlueingMap
  glueing := glueing (fun _ => planeRay 0)
    fun _ => rayOfNeZero ℝ _ Manifold.FlatTorus.single_zero_one_ne_zero
  diffeo := idDiffeo plainTorusOne

/-- The marked points have height one or minus one. -/
theorem lt_abs_height (p : poleSphere.points) :
    (9 / 10 : ℝ) < |(p.1 : FarTopology.PoleSphere.UnitSphere).1 2| := by
  obtain ⟨p, hp⟩ := p
  rcases mem_poles.1 (((mem_points_markedPoleSphere 0 ∅ _).1 hp).resolve_right
    (Finset.notMem_empty _)) with rfl | rfl <;> norm_num [north, south]

/-- The twist of the sphere marked at its two poles by a full turn near the south pole. -/
def poleTurn : Morphism.MarkedDiffeo poleSphere poleSphere :=
  ⟨(capShear FarTopology.RoundSphere.neg).diffeo,
    Morphism.isMarkedDiffeo_of_eventuallyEq_id poleSphere _ (fun p => Shear.preservesAt _ p)
      fun p hp => by
        have hopen : IsOpen {x : FarTopology.PoleSphere.UnitSphere | (9 / 10 : ℝ) < |x.1 2|} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [hopen.mem_nhds (lt_abs_height ⟨p, hp⟩)] with x hx
          using Shear.eq_self_of_polar _ hx.le⟩

/-- The twist fixes the poles. -/
theorem poleTurn_apply (p : poleSphere.points) : poleTurn.1 p = p :=
  Shear.eq_self_of_polar _ (lt_abs_height p).le

section Hom

variable (Λ : Type) [LabelSet Λ]

/-- The closed torus without marked points, as a labelled surface. -/
def torus : Labeled Λ :=
  Labeled.mk plainTorusOne fun _ => LabelSet.one

/-- The linear map of the torus with the matrix `A`, with the integer zero. -/
def torusHom (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : torus Λ ⟶ torus Λ :=
  ⟨⟨Quot.mk _ (plainTorusMatrix _ _ A), 0⟩, Morphism.preservesLabels_of_mk _ rfl fun _ => rfl⟩

end Hom

/-- The matrix of the quarter turn `(x₀, x₁) ↦ (-x₁, x₀)`. -/
def quarterTurn : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The matrix of the twist `(x₀, x₁) ↦ (x₀, x₁ - x₀)` along the circle `x₀ = 0`. -/
def seamTwist : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

/-- The relation of the modular group. -/
theorem seamTwist_mul_quarterTurn :
    seamTwist * quarterTurn * seamTwist * quarterTurn * seamTwist = quarterTurn :=
  Subtype.ext (by decide)

/-- The component of the label `μ` of a vector of the torus, along the circle `x₀ = 0`. -/
abbrev torusComponent {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ) (μ : Λ) :=
  cutComponent V torusCut (fun _ => LabelSet.one) μ

end LevelVacua

end
