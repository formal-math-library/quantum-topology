/-
A vanishing theorem for the linearised instanton equation on the cylinder over the three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereSpectrum
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityBochner
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay

/-!
# An inequality of Weitzenböck type on the three-sphere

For a connection `A` of the three-sphere in its quaternion frame and a form `c` with `d_A^* c = 0`
the pairing of `c` with the bracket of `c` and `*F_A` is at most `2 ‖*d_A c‖²`.  In the frame the
brackets are `[X a, X (a + 1)] = 2 X (a + 2)`, so the commutator of two covariant derivatives
turns the cross terms of `‖*d_A c‖²` into curvature and first derivatives, and the Ricci term
dominates what remains.

* `GaugeAnalysis.integral_sum_lie_starCurvature_le`: the inequality.
-/

open Set MeasureTheory Manifold InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace GaugeAnalysis

/-- The pairing of a form with its brackets with the curvature: what the velocity of a trajectory
adds to the derivative of `*d_A c`. -/
def curvaturePairing (A c : Form RoundThree) (x : RoundThree) : ℝ :=
  ∑ a, ⟪c a x, ⁅starCurvature sphereModel A (a + 1) x, c (a + 2) x⁆ -
    ⁅starCurvature sphereModel A (a + 2) x, c (a + 1) x⁆⟫

/-- The structure functions of the quaternion frame: two along the third field, else zero. -/
theorem sum_structureFunction_sphereModel {V : Type*} [AddCommGroup V] [Module ℝ V] (a : Fin 3)
    (x : RoundThree) (v : Fin 3 → V) :
    ∑ k, Manifold.structureFunction sphereModel.isFrame a (a + 1) k x • v k =
      (2 : ℝ) • v (a + 2) := by
  have hs : ∀ k, Manifold.structureFunction sphereModel.isFrame a (a + 1) k x =
      2 * epsVec (a + 1) k a := fun k => structureFunction_quatFrame a (a + 1) k x
  simp only [Fin.sum_univ_three, hs]
  fin_cases a <;> simp [epsVec]

/-- `*d_A c` in the quaternion frame: the curl of the covariant derivatives less twice `c`. -/
theorem starCovCurl_sphereModel (A c : Form RoundThree) (a : Fin 3) (x : RoundThree) :
    starCovCurl sphereModel A c a x =
      covDeriv sphereModel A (c (a + 2)) (a + 1) x - covDeriv sphereModel A (c (a + 1)) (a + 2) x -
        (2 : ℝ) • c a x := by
  have h := sum_structureFunction_sphereModel (a + 1) x (fun k => c k x)
  rw [show a + 1 + 1 = a + 2 by rw [add_assoc]; rfl, show a + 1 + 2 = a by fin_cases a <;> rfl] at h
  simp only [starCovCurl, covDeriv, h]
  abel

/-- The commutator of covariant derivatives in the quaternion frame. -/
theorem covDeriv_comm_sphereModel {A c : Form RoundThree} (a b : Fin 3) (x : RoundThree)
    (hA : IsConnection A) (hc : IsConnection c) :
    covDeriv sphereModel A (covDeriv sphereModel A (c b) (a + 1)) a x -
        covDeriv sphereModel A (covDeriv sphereModel A (c b) a) (a + 1) x =
      (2 : ℝ) • covDeriv sphereModel A (c b) (a + 2) x +
        ⁅starCurvature sphereModel A (a + 2) x, c b x⁆ := by
  rw [covDeriv_covDeriv_sub sphereModel hA (hc b).1 a (a + 1) x,
    sum_structureFunction_sphereModel a x fun k => covDeriv sphereModel A (c b) k x]
  have e1 : a + 2 + 1 = a := by fin_cases a <;> rfl
  have e2 : a + 2 + 2 = a + 1 := by fin_cases a <;> rfl
  simp only [starCurvature, curvatureEntry, e1, e2]

/-- The four exact terms of a pair of directions. -/
def exactTerm (A c : Form RoundThree) (a : Fin 3) (x : RoundThree) : ℝ :=
  Manifold.frameDeriv sphereModel.toFun a
      (fun y => ⟪c (a + 1) y, covDeriv sphereModel A (c a) (a + 1) y⟫) x -
    Manifold.frameDeriv sphereModel.toFun (a + 1)
      (fun y => ⟪c (a + 1) y, covDeriv sphereModel A (c a) a y⟫) x -
    Manifold.frameDeriv sphereModel.toFun a
      (fun y => ⟪c a y, covDeriv sphereModel A (c (a + 1)) (a + 1) y⟫) x +
    Manifold.frameDeriv sphereModel.toFun (a + 1)
      (fun y => ⟪c a y, covDeriv sphereModel A (c (a + 1)) a y⟫) x

variable {A : Form RoundThree} {c : Form RoundThree} (hA : IsConnection A) (hc : IsConnection c)

include hA hc in
/-- The exact terms of a pair of directions, differentiated out. -/
theorem exactTerm_eq (a : Fin 3) (x : RoundThree) :
    exactTerm A c a x =
      2 * ⟪covDeriv sphereModel A (c (a + 1)) a x, covDeriv sphereModel A (c a) (a + 1) x⟫ -
        2 * ⟪covDeriv sphereModel A (c (a + 1)) (a + 1) x, covDeriv sphereModel A (c a) a x⟫ +
      ⟪c (a + 1) x, (2 : ℝ) • covDeriv sphereModel A (c a) (a + 2) x +
        ⁅starCurvature sphereModel A (a + 2) x, c a x⁆⟫ -
      ⟪c a x, (2 : ℝ) • covDeriv sphereModel A (c (a + 1)) (a + 2) x +
        ⁅starCurvature sphereModel A (a + 2) x, c (a + 1) x⁆⟫ := by
  have hcd : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (c b) x := fun b =>
    ((hc b).1 x).mdifferentiableAt (by simp)
  have hTd : ∀ b i, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (covDeriv sphereModel A (c b) i) x :=
    fun b i => ((contMDiff_covDeriv sphereModel hA (hc b).1 i) x).mdifferentiableAt (by simp)
  rw [exactTerm, frameDeriv_inner sphereModel a ((hA a).2 x) (hcd _) (hTd _ _),
    frameDeriv_inner sphereModel a ((hA a).2 x) (hcd _) (hTd _ _),
    frameDeriv_inner sphereModel (a + 1) ((hA _).2 x) (hcd _) (hTd _ _),
    frameDeriv_inner sphereModel (a + 1) ((hA _).2 x) (hcd _) (hTd _ _),
    ← covDeriv_comm_sphereModel a a x hA hc, ← covDeriv_comm_sphereModel a (a + 1) x hA hc,
    inner_sub_right, inner_sub_right,
    real_inner_comm (covDeriv sphereModel A (c (a + 1)) a x)
      (covDeriv sphereModel A (c a) (a + 1) x),
    real_inner_comm (covDeriv sphereModel A (c (a + 1)) (a + 1) x)
      (covDeriv sphereModel A (c a) a x)]
  ring

include hA hc in
/-- The inequality at a point, up to exact terms. -/
theorem curvaturePairing_le (hd : covAdjoint sphereModel A c = 0) (x : RoundThree) :
    curvaturePairing A c x - ∑ a, exactTerm A c a x ≤
      2 * ∑ a, ⟪starCovCurl sphereModel A c a x, starCovCurl sphereModel A c a x⟫ := by
  have hdiv : covDeriv sphereModel A (c 0) 0 x + covDeriv sphereModel A (c 1) 1 x +
      covDeriv sphereModel A (c 2) 2 x = 0 := by
    have h := congrFun hd x
    simp only [covAdjoint, frameDivergence_sphereModel, zero_smul, add_zero, Fin.sum_univ_three,
      Pi.zero_apply, neg_eq_zero] at h
    simpa only [covDeriv] using h
  simp only [curvaturePairing, exactTerm_eq hA hc, starCovCurl_sphereModel,
    Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  generalize covDeriv sphereModel A (c 0) 0 x = t00 at *
  generalize covDeriv sphereModel A (c 0) 1 x = t10 at *
  generalize covDeriv sphereModel A (c 0) 2 x = t20 at *
  generalize covDeriv sphereModel A (c 1) 0 x = t01 at *
  generalize covDeriv sphereModel A (c 1) 1 x = t11 at *
  generalize covDeriv sphereModel A (c 1) 2 x = t21 at *
  generalize covDeriv sphereModel A (c 2) 0 x = t02 at *
  generalize covDeriv sphereModel A (c 2) 1 x = t12 at *
  generalize covDeriv sphereModel A (c 2) 2 x = t22 at *
  generalize starCurvature sphereModel A 0 x = F0
  generalize starCurvature sphereModel A 1 x = F1
  generalize starCurvature sphereModel A 2 x = F2
  generalize c 0 x = c0
  generalize c 1 x = c1
  generalize c 2 x = c2
  have hsum : ⟪t00 + t11 + t22, t00 + t11 + t22⟫ = 0 := by rw [hdiv]; exact inner_zero_left _
  have hn : ∀ u : ℍ[ℝ], 0 ≤ ⟪u, u⟫ := fun _ => real_inner_self_nonneg
  have k0 := add_nonneg (hn (t12 - c0)) (hn (t21 + c0))
  have k1 := add_nonneg (hn (t20 - c1)) (hn (t02 + c1))
  have k2 := add_nonneg (hn (t01 - c2)) (hn (t10 + c2))
  have l0 := hn (t12 - t21 - (2 : ℝ) • c0)
  have l1 := hn (t20 - t02 - (2 : ℝ) • c1)
  have l2 := hn (t01 - t10 - (2 : ℝ) • c2)
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at *
  linarith [hn c0, hn c1, hn c2, hn t00, hn t11, hn t22, real_inner_comm t12 t21,
    real_inner_comm t20 t02, real_inner_comm t01 t10, real_inner_comm t12 c0,
    real_inner_comm t21 c0, real_inner_comm t20 c1, real_inner_comm t02 c1,
    real_inner_comm t01 c2, real_inner_comm t10 c2, real_inner_comm t00 t11,
    real_inner_comm t00 t22, real_inner_comm t11 t22]

include hA hc in
/-- `*d_A c` is continuous. -/
theorem continuous_starCovCurl_sphereModel (a : Fin 3) :
    Continuous (starCovCurl sphereModel A c a) := by
  have hT := fun a b => (contMDiff_covDeriv sphereModel hA (hc b).1 a).continuous
  rw [show starCovCurl sphereModel A c a = _ from funext (starCovCurl_sphereModel A c a)]
  exact ((hT _ _).sub (hT _ _)).sub ((hc a).1.continuous.fun_const_smul (2 : ℝ))

include hA hc in
/-- The pairing with the curvature is integrable. -/
theorem integrable_curvaturePairing :
    Integrable (curvaturePairing A c) (Manifold.frameVolume sphereModel.toFun) := by
  refine integrable_sphereModel ?_
  have hF : ∀ a, Continuous (starCurvature sphereModel A a) := fun a => by
    unfold starCurvature
    simp only [Ring.lie_def]
    have := fun i j => (sphereModel.contMDiff_deriv i (hA j).1).continuous
    have := fun j => (hA j).1.continuous
    have := fun i j k =>
      (Manifold.contMDiff_structureFunction sphereModel.isFrame i j k).continuous
    fun_prop
  have := fun a => (hc a).1.continuous
  unfold curvaturePairing
  simp only [Ring.lie_def]
  fun_prop

include hA hc in
/-- **The inequality of Weitzenböck type.** -/
theorem integral_sum_lie_starCurvature_le (hd : covAdjoint sphereModel A c = 0) :
    ∫ x, curvaturePairing A c x ∂Manifold.frameVolume sphereModel.toFun ≤
      2 * l2Inner sphereModel (starCovCurl sphereModel A c) (starCovCurl sphereModel A c) := by
  have hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (covDeriv sphereModel A (c b) a) := fun a b =>
    contMDiff_covDeriv sphereModel hA (hc b).1 a
  have hp : ∀ a b j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun y => ⟪c b y, covDeriv sphereModel A (c j) a y⟫ := fun a b j =>
    contDiff_inner.comp_contMDiff ((hc b).1.prodMk_space (hT a j))
  have hexact : ∀ a b j d, ∫ x, Manifold.frameDeriv sphereModel.toFun d
      (fun y => ⟪c b y, covDeriv sphereModel A (c j) a y⟫) x
      ∂Manifold.frameVolume sphereModel.toFun = 0 := fun a b j d => by
    have h := Manifold.integral_frameDeriv_add_frameDivergence_smul sphereModel.isFrame d
      ((hp a b j).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
    simpa only [frameDivergence_sphereModel, zero_smul, add_zero] using h
  have hint : ∀ a b j d, Integrable (Manifold.frameDeriv sphereModel.toFun d
      (fun y => ⟪c b y, covDeriv sphereModel A (c j) a y⟫))
      (Manifold.frameVolume sphereModel.toFun) := fun a b j d =>
    integrable_sphereModel (contMDiff_frameDeriv_sphereModel d (hp a b j)).continuous
  have hE : ∀ a, Integrable (exactTerm A c a) (Manifold.frameVolume sphereModel.toFun) := fun a =>
    (((hint _ _ _ _).sub (hint _ _ _ _)).sub (hint _ _ _ _)).add (hint _ _ _ _)
  have hE0 : ∀ a, ∫ x, exactTerm A c a x ∂Manifold.frameVolume sphereModel.toFun = 0 := fun a => by
    simp only [exactTerm]
    rw [integral_add, integral_sub, integral_sub, hexact, hexact, hexact, hexact]
    · simp
    exacts [hint _ _ _ _, hint _ _ _ _, (hint _ _ _ _).sub (hint _ _ _ _), hint _ _ _ _,
      ((hint _ _ _ _).sub (hint _ _ _ _)).sub (hint _ _ _ _), hint _ _ _ _]
  have hs := continuous_starCovCurl_sphereModel hA hc
  have hB := integrable_curvaturePairing hA hc
  have h := integral_mono (hB.sub (integrable_finsetSum _ fun a _ => hE a))
    ((integrable_sphereModel (continuous_finsetSum _ fun a _ => (hs a).inner (hs a))).const_mul 2)
    fun x => curvaturePairing_le hA hc hd x
  simp only [Pi.sub_apply] at h
  rw [integral_sub hB (integrable_finsetSum _ fun a _ => hE a),
    integral_finsetSum _ (fun a _ => hE a), integral_const_mul] at h
  simp only [hE0, Finset.sum_const_zero, sub_zero] at h
  exact h

end GaugeAnalysis

end
