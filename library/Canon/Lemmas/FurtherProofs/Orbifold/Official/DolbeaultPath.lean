/-
The operators along a trajectory over a bifold which are moved to `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SourceOrientations
import Canon.Lemmas.InstantonFloer.Webs.CylinderTranslation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BifoldOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTrajectories

/-!
# Trajectories over a bifold and `∂̄ + ∂̄*`

The linearised equation along a trajectory over a closed three-dimensional bifold is moved to the
operator `∂̄ + ∂̄*` of the trajectory at another time.  The operators are a family of operators on
slow paths over the orbifold whose terms depend on the two times.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldSlice.dolbeaultPath`: the operators.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldSlice.exists_isFamily_dolbeaultPath`: they are such a
  family.
* `FurtherProofs.Orbifold.Official.BifoldSlice.dolbeaultPath_translate`: moved paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module InstantonWeb FarTopology GaugeAnalysis
open FarTopology.Excision (OrbifoldField PairPaths dolbeaultHomotopy restrictToCharts)
open FarTopology.Excision.TwistedFloerData (slideTime)
open FurtherProofs.InstantonKnot (IsPathOperator switchTime withEnds)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldSlice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {S : SliceTerm N.quaternions}
  {w : Set N.Space} (π : InstantonWeb.Perturbation N.atlas univ w)
  (L : SpinLift N.bundle (univ \ (N.singular ∪ w)))

/-- The operators along the path `a` with the limits `Y` and `Z`, which are moved to `∂̄ + ∂̄*` at
another time. -/
def dolbeaultPath (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p q : EReal) :
    PairPaths N.atlas → PairPaths N.atlas :=
  dolbeaultHomotopy ξ π L
    (fun t => N.form + ofForm N.metric N.convex_domain N.bundle (withEnds Y Z a (t + q)))
    (fun t => switchTime (t + p)) fun _ => 1

private theorem isPathOperator_of_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {T H₀ : End ℝ V}
    {H C G : ℝ → End ℝ V} {r : ℝ → ℝ} {Φ : U →ₗ[ℝ] ℝ → V} {D : X → X}
    (h : IsPathOperator T (fun t => (1 - r t) • H t + r t • ((1 - (1 : ℝ)) • C t + (1 : ℝ) • G t) +
      -H₀) Φ D) : IsPathOperator T (fun t => (1 - r t) • H t + r t • G t - H₀) Φ D := by
  simpa [sub_eq_add_neg] using h

private theorem smul_add_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V] {r r' q q' : ℝ}
    {x x' y y' z z' : V} (hr : r = r') (hq : q = q') (hx : x = x') (hy : y = y') (hz : z = z') :
    (1 - r) • x + r • ((1 - q) • y + q • z) = (1 - r') • x' + r' • ((1 - q') • y' + q' • z') := by
  subst hr hq hx hy hz
  rfl

/-- The homotopy of operators commutes with a change of time. -/
theorem dolbeaultHomotopy_translate (B : ℝ → FrameOneForm N.atlas) (s χ : ℝ → ℝ) (c : ℝ)
    (u : PairPaths N.atlas) : dolbeaultHomotopy ξ π L B s χ (Excision.translate c u) =
      Excision.translate c (dolbeaultHomotopy ξ π L (fun t => B (t + c)) (fun t => s (t + c))
        (fun t => χ (t + c)) u) := by
  funext t
  have h (f : ℝ → ℝ) : f t = f (t - c + c) := congrArg f (sub_add_cancel t c).symm
  have h1 (r : ℝ) := congrFun (pathOperator_translate (π := π) (L := L) ξ B (fun _ => r) c u) t
  exact smul_add_smul_congr (V := FramePair N.atlas) (h s) (h χ) (h1 0) (h1 1)
    (congrArg restrictToCharts (Dolbeault.cylinderOperator_comp_sub N.metric ξ.toFun B u c t))

variable (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
  (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])

/-- The operators after a change of time. -/
theorem dolbeaultPath_translate (T r : ℝ) (u : PairPaths N.atlas) :
    dolbeaultPath ξ π L Y Z a (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (Excision.translate (-T) u) =
      Excision.translate (-T) (dolbeaultHomotopy ξ π L
        (fun t => N.form + ofForm N.metric N.convex_domain N.bundle (a (slideTime T r t)))
        (fun t => Real.smoothTransition (-slideTime (-T) r t)) (fun _ => 1) u) := by
  have h1 (t : ℝ) : withEnds Y Z a ((t + -T : ℝ) + (2 * T * r : ℝ)) = a (slideTime T r t) :=
    congrArg a (by rw [slideTime]; ring)
  have h2 (t : ℝ) : switchTime ((t + -T : ℝ) + (2 * T * (1 - r) : ℝ)) =
      Real.smoothTransition (-slideTime (-T) r t) :=
    congrArg (fun t => Real.smoothTransition (-t)) (by rw [slideTime]; ring)
  rw [dolbeaultPath, dolbeaultHomotopy_translate]
  simp only [h1, h2]

variable {π L Y Z a}
  (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)

private theorem isPathOperator_dolbeaultPath (h : (N.datum S).term.IsTrajectory Y Z a)
    (p q : EReal) : IsPathOperator
      (-(N.datum S).bundle.hessian (N.datum S).bundle.isConnection_zero.1)
      (fun t => (isSmooth_unitForm ξ S).dolbeaultTerm h (t + p) (t + q))
      (slowOperators ξ hS).path (dolbeaultPath ξ π L Y Z a p q) := by
  have h0 (t : ℝ) := h.isConnection_withEnds (t + q)
  have h1 := isPathOperator_dolbeaultHomotopy ξ hS (fun t => isConnection_add_ofForm N.metric
    N.isOriented N.convex_domain N.isConnection (h0 t)) (fun t => switchTime (t + p)) (fun _ => 1)
      (-N.quaternions.hessian N.quaternions.isConnection_zero.1)
  simp only [dolbeaultHessian, toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain
    N.isConnection (h0 _)] at h1
  exact isPathOperator_of_eq h1

/-- **The operators** are a family whose terms depend on two times. -/
theorem exists_isFamily_dolbeaultPath (h : (N.datum S).term.IsTrajectory Y Z a) : ∃ k K,
    (slowOperators ξ hS).IsFamily ((isSmooth_unitForm ξ S).dolbeaultTerm h) k K
      (dolbeaultPath ξ π L Y Z a) ∧ k ⊤ ⊤ = (isSmooth_unitForm ξ S).trajectoryTerm h ⊤ ⊤ :=
  ((isSmooth_unitForm ξ S).exists_isSlidingTerm_dolbeaultTerm h).elim fun K hK => hK.elim
    fun k hk => ⟨k, K, ⟨hk.1, hk.2.1, isPathOperator_dolbeaultPath ξ hS h⟩, hk.2.2⟩

end FurtherProofs.Orbifold.Official.BifoldSlice
