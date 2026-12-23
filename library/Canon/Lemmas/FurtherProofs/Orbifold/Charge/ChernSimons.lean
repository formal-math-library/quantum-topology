/-
The Chern-Simons function over a closed three-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Transgression
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity

/-!
# The Chern-Simons function over an orbifold

The unit for the values of the Chern-Simons function is the charge of the smallest bubbles, which is
half the charge of an instanton on the four-sphere.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.chernSimonsDifference`: the difference of the values of
  the Chern-Simons function.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.chernSimonsDifference_onCover`: its relation to the one
  of the manifold, if the orbifold is a quotient by finitely many moves.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (F a b) in
/-- The difference of the values of the Chern-Simons function at the connections `b` and `a`. -/
def chernSimonsDifference : ℝ :=
  (Real.pi ^ 2)⁻¹ * ∫ x, F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => b)
    (0, x) 0 ∂T.volume

/-- **The Chern-Simons function on the manifold**, if the orbifold is a quotient of it. -/
theorem chernSimonsDifference_onCover [I.Boundaryless] (ha : F.IsConnection a)
    (hb : F.IsConnection b) {s : Finset (Move I X)}
    (hs : IsUniformized (univ : Set (Cover I X)) s) :
    2 * F.onCover.chernSimonsDifference (a ∘ proj) (b ∘ proj) =
      s.card * F.chernSimonsDifference a b := by
  have h := transgression_comp_proj ha.path.isConnection_pathForm hb.path.isConnection_pathForm
  have h1 : (fun y : Cover I X => F.cylinder.transgression (pathForm fun _ => a)
      (pathForm fun _ => b) (0, proj y) 0) = fun y => F.onCover.cylinder.transgression
        (pathForm fun _ => a ∘ proj) (pathForm fun _ => b ∘ proj) (0, y) 0 :=
    funext fun y => congrArg (fun v => v 0) (congrFun h (0, y))
  have h2 := (isSmooth_transgression ha.path.isConnection_pathForm
    hb.path.isConnection_pathForm).stronglyMeasurable
  have h3 := T.setIntegral_comp_proj hs (g := fun x => F.cylinder.transgression
    (pathForm fun _ => a) (pathForm fun _ => b) (0, x) 0) ?_
  · have h4 : proj '' (univ : Set (Cover I X)) = univ :=
      image_univ.trans (Function.Surjective.range_eq fun x => ⟨lift x, proj_lift x⟩)
    rw [h4, setIntegral_univ, setIntegral_univ, h1] at h3
    rw [InstantonKnot.QuaternionBundle.chernSimonsDifference, chernSimonsDifference, h3, smul_eq_mul]
    field_simp
  · exact ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp_stronglyMeasurable
      (h2.comp_measurable measurable_prodMk_left)).aestronglyMeasurable

end FurtherProofs.Orbifold.QuaternionBundle
