/-
Examples of trisection diagrams made from given ones.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Trisection.SphereDiagram
import Canon.Lemmas.Trisection.TorusDiagram

/-!
# Examples of trisection diagrams

* `shifted T δ`: the diagram whose curves are those of `T` run from other base points.
* `movedTorus`: the torus diagram with the third curve pushed to another parallel geodesic.
* `sphereMirror`: the diagram of genus zero on the sphere with the opposite orientation.
-/

open Set Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.DiagramMoves

open Trisection

variable (T : Diagram)

section Shift

/-- The rotation of the circle by the angle `δ`, a diffeomorphism. -/
def circleShift (δ : ℝ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.mulRight (Circle.exp δ)
  contMDiff_toFun := contMDiff_id.mul contMDiff_const
  contMDiff_invFun := contMDiff_id.mul contMDiff_const

/-- The range of a curve run from another base point. -/
theorem range_comp_shift {M : Type*} (a : Circle → M) (δ : ℝ) :
    range (fun u => a (u * Circle.exp δ)) = range a :=
  (Equiv.mulRight (Circle.exp δ)).surjective.range_comp a

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A curve run from another base point has the velocities of the curve. -/
theorem velocity_comp_shift {a : Circle → S} (ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a) (δ s : ℝ) :
    velocity (fun u => a (u * Circle.exp δ)) s = velocity a (s + δ) := by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => a (Circle.exp θ)) (s + δ) :=
    (ha.comp contMDiff_circleExp).mdifferentiableAt (by simp)
  have hn : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun θ : ℝ => θ + δ) s (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) s).add_const δ).hasMFDerivAt
  have he : (fun θ : ℝ => a (Circle.exp θ * Circle.exp δ)) =
      (fun θ : ℝ => a (Circle.exp θ)) ∘ fun θ : ℝ => θ + δ := by
    funext θ
    simp [Circle.exp_add]
  unfold velocity
  rw [he, (hd.hasMFDerivAt.comp s hn).mfderiv]
  rfl

/-- A disc bounded by a curve is one bounded by the curve run from another base point. -/
theorem exists_disc_comp_shift {M : Type*} [TopologicalSpace M] {A B : Set M} {a : Circle → M}
    (δ : ℝ)
    (h : ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a u) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = a (u * Circle.exp δ) := by
  obtain ⟨F, hF, hr, hb, hc⟩ := h
  let κ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (Homeomorph.mulRight₀ (Circle.exp δ : ℂ) (Circle.coe_ne_zero _)).subtype fun z => by simp
  refine ⟨F ∘ κ, hF.comp κ.isEmbedding, (range_comp_subset_range _ _).trans hr, fun z => ?_,
    fun z u hu => hc _ _ ?_⟩
  · rw [Function.comp_apply, hb]
    simp [κ]
  · simp [κ, hu]

end Shift

/-- The curves of a diagram, each colour run from other base points, form a diagram. -/
theorem areDiagramCurves_shifted (δ : Fin 3 → ℝ) :
    AreDiagramCurves T.genus T.k fun c i u => T.curve c i (u * Circle.exp (δ c)) := by
  have hs := fun c i => T.isSmoothEmbedding c i
  have htr (c c') (hc : c ≠ c') (i j s t)
      (h : T.curve c i (Circle.exp s * Circle.exp (δ c)) =
        T.curve c' j (Circle.exp t * Circle.exp (δ c'))) :
      LinearIndependent ℝ ![velocity (fun u => T.curve c i (u * Circle.exp (δ c))) s,
        velocity (fun u => T.curve c' j (u * Circle.exp (δ c'))) t] := by
    rw [velocity_comp_shift (hs c i).contMDiff, velocity_comp_shift (hs c' j).contMDiff]
    exact T.transverse c c' hc i j _ _ (by simpa [Circle.exp_add] using h)
  refine ⟨fun c i => (hs c i).comp_diffeomorph (circleShift (δ c)), fun c => ?_, htr,
    fun i j l => by simpa only [range_comp_shift] using T.noTriple i j l⟩
  · obtain ⟨j, H₁, H₂, hj, hjr, hd⟩ := T.isTrisectionDiagram c
    refine ⟨j, H₁, H₂, hj, hjr, hd.isHeegaardSplitting, fun i => ?_, fun i => ?_, fun i => ?_,
      fun i => ?_, ?_, ?_, fun i => exists_disc_comp_shift _ (hd.lower_bounds i),
      fun i => exists_disc_comp_shift _ (hd.upper_bounds i), ?_, ?_⟩
    · exact (hd.lower_isEmbedding i).comp (circleShift _).toHomeomorph.isEmbedding
    · exact (hd.upper_isEmbedding i).comp (circleShift _).toHomeomorph.isEmbedding
    · simpa only [range_comp, range_comp_shift] using hd.lower_subset i
    · simpa only [range_comp, range_comp_shift] using hd.upper_subset i
    · simpa only [range_comp, range_comp_shift] using hd.lower_disjoint
    · simpa only [range_comp, range_comp_shift] using hd.upper_disjoint
    · simpa only [range_comp, range_comp_shift] using hd.lower_connected
    · simpa only [range_comp, range_comp_shift] using hd.upper_connected

/-- The diagram `T` with the curves of colour `c` run from the angle `δ c`. -/
def shifted (δ : Fin 3 → ℝ) : Diagram :=
  .ofCurves T.surface (areDiagramCurves_shifted T δ)

/-- The diagram of genus zero on the sphere with the opposite orientation. -/
def sphereMirror : Diagram :=
  .ofCurves
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := -Manifold.sphereOrientation 2 } SphereDiagram.areDiagramCurves_curves

/-- The geodesics of slopes `0`, `∞`, `1`, the third one through `(0, 1/4)`, form a diagram. -/
theorem areDiagramCurves_movedTorus :
    AreDiagramCurves 1 (fun _ => 0) (TorusCurves.curves TorusCurves.Shear.id (π / 2)) where
  isSmoothEmbedding c i := TorusCurves.isSmoothEmbedding_curves _ _ c i fun t => by
    rw [TorusCurves.vel_id]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    fin_cases c <;> simp [TorusCurves.dir, Real.pi_ne_zero] at h0 h1
  transverse c c' hc i j s t _ := by
    rw [show velocity _ s = _ from TorusCurves.mfderiv_curves _ _ c i s,
      show velocity _ t = _ from TorusCurves.mfderiv_curves _ _ c' j t,
      TorusCurves.vel_id, TorusCurves.vel_id]
    refine TorusCurves.linearIndependent_pair ?_
    fin_cases c <;> fin_cases c' <;>
      first
      | exact absurd rfl hc
      | simp [TorusCurves.dir, Real.pi_ne_zero]
  noTriple := TorusCurves.disjoint_curves _ (π / 2) fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ).re) h
    simp at h'
  heegaard c := isDiagramOfSums_of_eq TorusDiagram.frontier_model_zero
    (TorusCurves.exists_heegaard _ (π / 2) c)

/-- The torus diagram with the third geodesic moved. -/
def movedTorus : Diagram :=
  .ofCurves { carrier := Manifold.FlatTorus 2, orientation := Manifold.FlatTorus.orientation 2 }
    areDiagramCurves_movedTorus

end HandleCalculus.DiagramMoves
