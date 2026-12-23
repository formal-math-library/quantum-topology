/-
The 1-simplices of the example and the cylinders of the metrics of its vertices.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Cube
import Canon.Lemmas.InstantonFloer.CubeExample.Forms

/-!
# The metrics of the example

The metric of a vertex is the cone form of the tube of its link.  A simplex that goes down at the
ball carries the metric of the completed surface in space-time, one that stays the cylinder of the
metric of its vertex.

## Main results

* `InstantonFloer.CubeExample.eq_add_one_of_lt`, `eq_of_ne_add_one`: the 1-simplices of the cube.
* `InstantonFloer.CubeExample.isConeAnglePiMetric_cylinderForm`: the metric of one that stays.
-/

open Set Metric WithLp
open scoped Manifold

noncomputable section

namespace InstantonFloer.CubeExample

open Manifold.ConeTube
open Manifold (IsConeAnglePiMetric)

/-- A form whose values are those of `dt²` plus the form of a link is the cylinder of that form. -/
theorem eq_cylinderForm {k : ZMod 3} {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    {f : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ}
    (h : ∀ v w, f v w = v.1 * w.1 + vertexForm k x.2 v.2 w.2) :
    f = cylinderForm (M := euclideanSpace) (vertexForm k) x :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h v w

/-- An edge of the cube goes down by one at the ball. -/
theorem eq_add_one_of_lt {v u : Fin 1 → ℤ} (h : u < v) (h' : ‖v - u‖ ≤ 1) : v 0 = u 0 + 1 := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  rw [Subsingleton.elim i 0] at hi
  have hn := (norm_le_pi_norm (v - u) 0).trans h'
  rw [Int.norm_eq_abs] at hn
  have hz : |v 0 - u 0| ≤ 1 := by exact_mod_cast hn
  linarith [(abs_le.1 hz).2, hi, Int.add_one_le_iff.2 hi]

/-- A simplex that does not go down at the ball stays. -/
theorem eq_of_ne_add_one {v u : Fin 1 → ℤ} (h : u ≤ v) (h' : ‖v - u‖ ≤ 1)
    (hne : ¬v 0 = u 0 + 1) : v = u :=
  (h.eq_or_lt.resolve_right fun hlt => hne (eq_add_one_of_lt hlt h')).symm

/-- The completion of a simplex that stays is the cylinder over its link. -/
theorem cylindricalCompletion_exampleSaddle_self (v : Fin 1 → ℤ) :
    cylindricalCompletion (exampleSaddle.edgeSurface v v) (exampleCube.linkAt v)
      (exampleCube.linkAt v) = univ ×ˢ exampleSet (v 0 : ZMod 3) := by
  rw [CubeSaddleData.edgeSurface, show exampleSaddle.piece = fun _ => examplePiece from rfl,
    pieceSurface_exampleCube_self]
  ext ⟨t, p⟩
  simp only [cylindricalCompletion, CubeOfResolutions.linkAt, exampleCube, mem_union, mem_prod,
    mem_preimage, Prod.swap_prod_mk, mem_Iic, mem_Ici, mem_Icc, mem_univ, true_and]
  refine ⟨by rintro ((⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩) <;> exact h, fun h => ?_⟩
  rcases le_total t 0 with h0 | h0
  · exact .inl (.inl ⟨h0, h⟩)
  rcases le_total t 1 with h1 | h1
  exacts [.inl (.inr ⟨h, h0, h1⟩), .inr ⟨h1, h⟩]

/-- The cylinder of the metric of a vertex has cone angle `π` along the cylinder of its link. -/
theorem isConeAnglePiMetric_cylinderForm (k : ZMod 3) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (univ ×ˢ exampleSet k)
      (cylinderForm (M := euclideanSpace) (vertexForm k)) := by
  set T := {q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) | q.snd ∈ exampleSet k}
  have hTc : IsClosed T := (isClosed_exampleSet k).preimage (by fun_prop)
  have hT : HasTube T exampleRadius :=
    (hasTube_exampleRadius k).1.prod (isClosed_exampleSet k) (nonempty_exampleSet k)
  have hTS : IsRegularZeroSet T := (isRegularZeroSet_exampleSet k).prod
  have h := isConeAnglePiMetric_toCylinderForm
    (isConeAnglePiMetric_coneForm finrank_spaceTime hTS hTc hT)
    (contDiffOn_coneForm finrank_spaceTime hTS hTc hT)
  rwa [show timeSpace ⁻¹' T = univ ×ˢ exampleSet k from Set.ext fun x =>
      ⟨fun hx => ⟨trivial, hx⟩, fun hx => hx.2⟩,
    show toCylinderForm (coneForm T exampleRadius) =
      cylinderForm (M := euclideanSpace) (vertexForm k) from
      funext fun x => eq_cylinderForm (toCylinderForm_coneForm_eq T k x fun y _ => Iff.rfl)] at h

end InstantonFloer.CubeExample
