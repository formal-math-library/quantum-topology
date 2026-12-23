/-
Connections on a cylinder over a closed three-manifold as paths of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.Solution
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# The temporal gauge on a cylinder

A connection on the cylinder `ℝ × M` consists of a path of connections on `M` and a function, its
component in the direction of time.  A gauge transformation which is one at the time zero removes
this component, and the velocity of the new path is the transform of the mixed part of the
curvature.  So the solutions of the perturbed equation of anti-self-duality on a part of the
cylinder are, with the time reversed, gradient lines of the perturbed Chern-Simons function, where
the perturbation may depend on the time.

## Main results

* `FurtherProofs.PropertyP.exists_temporalPath`: the temporal gauge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : InstantonFloer.Closed.OrientedFrame o} {B : ℝ → InstantonFloer.Closed.Form M}
  {γ u : ℝ → M → ℍ[ℝ]}

/-- The velocity of a path transformed by gauge transformations with `u' = -γ u`. -/
theorem hasDerivAt_gaugeTransform_of_equation (hB : IsSmoothPath B) (hγ : IsSmoothFamily γ)
    (hγre : ∀ t x, (γ t x).re = 0) (hu : IsSmoothFamily u) (hu1 : ∀ t x, ‖u t x‖ = 1)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => gaugeTransform e.toFun (u s) (B s) a x)
      ((u t x)⁻¹ * (deriv (fun s => B s a x) t - covDeriv e.toFun (B t) (γ t) a x) * u t x) t := by
  have hinv : ∀ t x, (u t x)⁻¹ = star (u t x) := fun t x =>
    InstantonFloer.Closed.inv_eq_star_of_mem_gaugeGroup
      (g := u t) ⟨contMDiff_slice hu t, hu1 t⟩ x
  obtain ⟨L, hL⟩ := InstantonFloer.Closed.exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (u s x)) (star (-γ t x * u t x)) t := by
    simpa [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t (hud t x)
  have hdB : HasDerivAt (fun s => B s a x) (deriv (fun s => B s a x) t) t :=
    ((contDiff_time (hB a) x).differentiable (by simp) t).hasDerivAt
  have hdu : HasDerivAt (fun s => e.deriv a (u s) x)
      (-(e.deriv a (γ t) x * u t x + γ t x * e.deriv a (u t) x)) t := by
    refine (hasDerivAt_deriv_family (e := e) hu a t x).congr_deriv ?_
    rw [show (fun y => deriv (fun s => u s y) t) = fun y => -(γ t y * u t y) from
      funext fun y => (hud t y).deriv.trans (neg_mul _ _)]
    rw [show Manifold.frameDeriv e.toFun a (fun y => -(γ t y * u t y)) x =
        -e.deriv a (fun y => γ t y * u t y) x from
      frameDeriv_clm_apply e.toFun a (-ContinuousLinearMap.id ℝ ℍ[ℝ])
        ((contMDiff_slice (isSmoothFamily_mul hγ hu) t x).mdifferentiableAt (by simp)),
      e.deriv_fun_mul a ((contMDiff_slice hγ t x).mdifferentiableAt (by simp))
      ((contMDiff_slice hu t x).mdifferentiableAt (by simp)), add_comm]
  simp only [gaugeTransform, hinv]
  refine (((hs.mul hdB).mul (hud t x)).add (hs.mul hdu)).congr_deriv ?_
  rw [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hγre t x), neg_neg]
  simp only [covDeriv, Ring.lie_def, Pi.mul_apply, InstantonFloer.Closed.OrientedFrame.deriv]
  noncomm_ring

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The solution of `u' = -γ u` which is one at the time zero is twisted if `γ` is. -/
theorem mul_eq_mul_of_equation (hq : ∀ g, ‖q g‖ = 1)
    (hγre : ∀ t x, (γ t x).re = 0) (hγt : ∀ t, IsTwisted q (γ t)) (hu0 : ∀ x, u 0 x = 1)
    (hud : ∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) (g : G) (t : ℝ) (x : M) :
    u t (g • x) * q g = q g * u t x := by
  have hq0 : q g ≠ 0 := norm_ne_zero_iff.1 (by simp [hq g])
  have h1 : ∀ t, HasDerivAt (fun s => q g * u s x * (q g)⁻¹)
      (-γ t (g • x) * (q g * u t x * (q g)⁻¹)) t := fun t => by
    refine (((hud t x).const_mul (q g)).mul_const (q g)⁻¹).congr_deriv ?_
    rw [hγt t g x]
    simp only [neg_mul, mul_neg, mul_assoc, inv_mul_cancel_left₀ hq0]
  have h2 := star_mul_eq_zero_time (c := fun t => -γ t (g • x)) (fun t => by simp [hγre])
    (hud · (g • x)) h1 t
  have h3 : ‖u t (g • x)‖ = 1 :=
    norm_eq_one_of_solution (c := fun t => -γ t (g • x)) (fun t => by simp [hγre]) (hu0 _)
      (hud · (g • x)) t
  rw [hu0, hu0, star_one, one_mul, mul_one, mul_inv_cancel₀ hq0] at h2
  have h4 : star (u t (g • x)) ≠ 0 := norm_ne_zero_iff.1 (by simp [h3])
  have h5 : star (u t (g • x)) * u t (g • x) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h3]
    simp
  rw [← mul_left_cancel₀ h4 (h2.trans h5.symm), inv_mul_cancel_right₀ hq0]

/-- **The temporal gauge**: twisted gauge transformations which remove the component `γ` in the
direction of time. -/
theorem exists_temporalGauge (hq : ∀ g, ‖q g‖ = 1) (hB : IsSmoothPath B) (hγ : IsSmoothFamily γ)
    (hγre : ∀ t x, (γ t x).re = 0) (hγt : ∀ t, IsTwisted q (γ t)) :
    ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-γ t x * u t x) t) ∧
      IsSmoothPath (fun t => gaugeTransform e.toFun (u t) (B t)) ∧ ∀ t a x,
        HasDerivAt (fun s => gaugeTransform e.toFun (u s) (B s) a x) ((u t x)⁻¹ *
          (deriv (fun s => B s a x) t - covDeriv e.toFun (B t) (γ t) a x) * u t x) t := by
  obtain ⟨u, hu, hu0, hu1, hud⟩ := exists_unitSolution (c := fun t x => -γ t x) hγ.neg
    fun t x => by simp [hγre]
  have hug : ∀ t, u t ∈ gaugeGroup (𝓡 3) q := fun t =>
    ⟨contMDiff_slice hu t, hu1 t, fun g x => mul_eq_mul_of_equation hq hγre hγt hu0 hud g t x⟩
  refine ⟨u, hu, hug, hud, fun a => ?_,
    hasDerivAt_gaugeTransform_of_equation hB hγ hγre hu hu1 hud⟩
  have hinv : ∀ t x, (u t x)⁻¹ = star (u t x) := fun t x =>
    InstantonFloer.Closed.inv_eq_star_of_mem_gaugeGroup (g := u t) ⟨contMDiff_slice hu t, hu1 t⟩ x
  show IsSmoothFamily fun t x => (u t x)⁻¹ * B t a x * u t x + (u t x)⁻¹ * e.deriv a (u t) x
  simp only [hinv]
  exact (isSmoothFamily_mul (isSmoothFamily_mul (isSmoothFamily_star hu) (hB a)) hu).add
    (isSmoothFamily_mul (isSmoothFamily_star hu) (isSmoothFamily_familyFrameDeriv hu a))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth family with the time reversed. -/
theorem isSmoothFamily_neg_time (hu : IsSmoothFamily u) : IsSmoothFamily fun t => u (-t) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => (-p.1, p.2) := contMDiff_fst.neg.prodMk contMDiff_snd
  exact hu.comp h

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : InstantonFloer.Closed.PerturbationFamily e} {π : ℝ → P.Element} {A : Fin 4 → ℝ × M → ℍ[ℝ]}

/-- **Solutions on a cylinder are gradient lines**: with the time reversed and in the temporal
gauge, a solution of the perturbed equation of anti-self-duality on a part of the cylinder is a
gradient line of the perturbed Chern-Simons function. -/
theorem exists_temporalPath (ht : IsTwist e.toFun q)
    (hA : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hre : ∀ i p, (A i p).re = 0)
    (htw : ∀ i g t x, A i (t, g • x) = q g * A i (t, x) * (q g)⁻¹) {J : Set ℝ}
    (h : ∀ t ∈ J, ∀ i x, curvature (isLocalFrameOn_cylinderFrame e.isFrame) A 0 i.succ (t, x) +
      curvature (isLocalFrameOn_cylinderFrame e.isFrame) A (i + 1).succ (i + 2).succ (t, x) +
        P.gradient (π t) (timeSlice A t) i x = 0) :
    ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-A 0 (t, x) * u t x) t) ∧
      ∃ C : ℝ → Fin 3 → M → ℍ[ℝ],
        (∀ t, C t = gaugeTransform e.toFun (u (-t)) (timeSlice A (-t))) ∧ IsSmoothPath C ∧
        (∀ t, IsConnection (𝓡 3) q (C t)) ∧ (∀ t i x, formVelocity C t i x = -((u (-t) x)⁻¹ *
          curvature (isLocalFrameOn_cylinderFrame e.isFrame) A 0 i.succ (-t, x) * u (-t) x)) ∧
        ∀ t, -t ∈ J → formVelocity C t = InstantonFloer.Closed.vectorField P (π (-t)) (C t) := by
  have hB : IsSmoothPath (timeSlice A) := fun i => hA i.succ
  have hBc : ∀ t, IsConnection (𝓡 3) q (timeSlice A t) := fun t i =>
    ⟨contMDiff_slice (hB i) t, fun x => hre _ _, fun g x => htw _ g t x⟩
  obtain ⟨u, hu, hug, hud, hs, hd⟩ := exists_temporalGauge (e := e) (γ := fun t x => A 0 (t, x))
    ht.norm_eq_one hB (hA 0) (fun t x => hre _ _) fun t g x => htw _ g t x
  set D : ℝ → Fin 3 → M → ℍ[ℝ] := fun t => gaugeTransform e.toFun (u t) (timeSlice A t) with hD
  have hv : ∀ t i x, formVelocity (fun t => D (-t)) t i x = -((u (-t) x)⁻¹ *
      curvature (isLocalFrameOn_cylinderFrame e.isFrame) A 0 i.succ (-t, x) * u (-t) x) :=
    fun t i x => by
      rw [curvature_cylinderFrame_zero_succ e.isFrame hA, ← neg_one_smul ℝ]
      exact ((hd (-t) i x).scomp t (hasDerivAt_neg t)).deriv
  refine ⟨u, hu, hug, hud, fun t => D (-t), fun t => rfl,
    fun i => isSmoothFamily_neg_time (u := fun t => D t i) (hs i),
    fun t => (hBc (-t)).gaugeTransform ht e.isFrame (hug (-t)), hv, fun t htJ => ?_⟩
  funext i x
  have hg : u (-t) ∈ InstantonFloer.Closed.gaugeGroup M := ⟨(hug _).1, (hug _).2.1⟩
  have hc : InstantonFloer.Closed.IsConnection (timeSlice A (-t)) := fun i =>
    ⟨(hBc (-t) i).1, (hBc (-t) i).2.1⟩
  have h2 := h (-t) htJ i x
  rw [curvature_cylinderFrame_succ_succ e.isFrame hA] at h2
  have h3 : InstantonFloer.Closed.vectorField P (π (-t)) (D (-t)) i x = star (u (-t) x) *
      (InstantonFloer.Closed.starCurvature e (timeSlice A (-t)) i x +
        P.gradient (π (-t)) (timeSlice A (-t)) i x) * u (-t) x := by
    rw [mul_add, add_mul]
    exact congrArg₂ (· + ·) (InstantonFloer.Closed.starCurvature_gaugeTransform e hg hc i x)
      (congrFun (congrFun (P.gradient_gaugeTransform (π (-t)) hg hc) i) x)
  rw [h3, ← InstantonFloer.Closed.inv_eq_star_of_mem_gaugeGroup hg]
  have h4 : InstantonFloer.Closed.starCurvature e (timeSlice A (-t)) i x +
      P.gradient (π (-t)) (timeSlice A (-t)) i x =
        -curvature (isLocalFrameOn_cylinderFrame e.isFrame) A 0 i.succ (-t, x) :=
    eq_neg_of_add_eq_zero_right ((add_assoc _ _ _).symm.trans h2)
  rw [hv, h4, mul_neg, neg_mul]

end FurtherProofs.PropertyP
