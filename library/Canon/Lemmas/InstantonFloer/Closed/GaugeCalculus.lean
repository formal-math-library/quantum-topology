/-
Calculus of gauge transformations in a frame: Leibniz rules, covariance of the curvature.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Calculus of gauge transformations in a frame

The inverse of a gauge transformation is its quaternion conjugate, the forms `g⁻¹ dg` have
imaginary values, and the curvature of `g · A` is `g⁻¹ F_A g`; in particular `g · 0` is flat.

* `InstantonFloer.Closed.mul_mem_gaugeGroup`, `InstantonFloer.Closed.star_mem_gaugeGroup`: the
  gauge transformations form a group.
* `InstantonFloer.Closed.isConnection_gaugeTransform`: they act on the connections.
* `InstantonFloer.Closed.gaugeTransform_mul`: the action is on the right.
* `InstantonFloer.Closed.starCurvature_gaugeTransform`: the curvature is covariant.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- Quaternion conjugation is a continuous linear map. -/
theorem exists_clm_eq_star : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, L q = star q :=
  ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' (star : ℍ[ℝ] → ℍ[ℝ])
    ⟨star_add, fun r x => Quaternion.star_smul r x⟩), fun _ => rfl⟩

/-- The fields of an oriented frame are smooth. -/
theorem OrientedFrame.contMDiff_toFun (a : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, e.toFun a x⟩ : TangentBundle (𝓡 3) M) :=
  contMDiffOn_univ.1 (e.isFrame.contMDiffOn a)

/-- The derivative along a field of a frame of a smooth function is smooth. -/
theorem OrientedFrame.contMDiff_deriv (a : Fin 3) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (e.deriv a f) :=
  Manifold.contMDiff_frameDeriv (e.contMDiff_toFun a) hf

/-- The Leibniz rule along a field of a frame. -/
theorem OrientedFrame.deriv_fun_mul (a : Fin 3) {p q : M → ℍ[ℝ]} {x : M}
    (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x)
    (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x) :
    e.deriv a (fun y => p y * q y) x = p x * e.deriv a q x + e.deriv a p x * q x :=
  Manifold.frameDeriv_fun_mul e.toFun a hp hq

/-- The derivative of a sum along a field of a frame. -/
theorem OrientedFrame.deriv_fun_add (a : Fin 3) {p q : M → ℍ[ℝ]} {x : M}
    (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x)
    (hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) q x) :
    e.deriv a (fun y => p y + q y) x = e.deriv a p x + e.deriv a q x :=
  Manifold.frameDeriv_fun_add e.toFun a hp hq

/-- The derivative commutes with conjugation. -/
theorem OrientedFrame.deriv_star (a : Fin 3) {p : M → ℍ[ℝ]} {x : M}
    (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x) :
    e.deriv a (fun y => star (p y)) x = star (e.deriv a p x) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  simp only [← hL]
  exact Manifold.frameDeriv_clm_apply e.toFun a L hp

section Group

variable {g h : M → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A gauge transformation times its conjugate is one. -/
theorem mul_star_of_mem_gaugeGroup (hg : g ∈ gaugeGroup M) (x : M) : g x * star (g x) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg.2 x]
  simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The conjugate of a gauge transformation times it is one. -/
theorem star_mul_of_mem_gaugeGroup (hg : g ∈ gaugeGroup M) (x : M) : star (g x) * g x = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg.2 x]
  simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of a gauge transformation is its conjugate. -/
theorem inv_eq_star_of_mem_gaugeGroup (hg : g ∈ gaugeGroup M) (x : M) :
    (g x)⁻¹ = star (g x) :=
  inv_eq_of_mul_eq_one_right (mul_star_of_mem_gaugeGroup hg x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The conjugate of a gauge transformation is one. -/
theorem star_mem_gaugeGroup (hg : g ∈ gaugeGroup M) : (fun x => star (g x)) ∈ gaugeGroup M :=
  ⟨by
    obtain ⟨L, hL⟩ := exists_clm_eq_star
    simp only [← hL]
    exact L.contMDiff.comp hg.1, fun x => by rw [norm_star, hg.2 x]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of two gauge transformations is one. -/
theorem mul_mem_gaugeGroup (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M) :
    (fun x => g x * h x) ∈ gaugeGroup M :=
  ⟨(ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
    (hg.1.prodMk_space hh.1), fun x => by rw [norm_mul, hg.2 x, hh.2 x, one_mul]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The constant one is a gauge transformation. -/
theorem one_mem_gaugeGroup : (fun _ : M => (1 : ℍ[ℝ])) ∈ gaugeGroup M :=
  ⟨contMDiff_const, fun _ => norm_one⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A gauge transformation is differentiable at every point. -/
theorem mdifferentiableAt_of_mem_gaugeGroup (hg : g ∈ gaugeGroup M) (x : M) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x :=
  (hg.1 x).mdifferentiableAt (by simp)

/-- The derivative of the conjugate is `-g⁻¹ (dg) g⁻¹`. -/
theorem deriv_star_of_mem_gaugeGroup (hg : g ∈ gaugeGroup M) (a : Fin 3) (x : M) :
    e.deriv a (fun y => star (g y)) x = -(star (g x) * e.deriv a g x * star (g x)) := by
  have hd := mdifferentiableAt_of_mem_gaugeGroup hg x
  have hs := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hg) x
  have h1 : e.deriv a (fun y => g y * star (g y)) x = 0 := by
    rw [funext fun y => mul_star_of_mem_gaugeGroup hg y]
    exact Manifold.frameDeriv_fun_const e.toFun a (1 : ℍ[ℝ]) x
  rw [e.deriv_fun_mul a hd hs] at h1
  have h2 := congrArg (star (g x) * ·) h1
  simp only [mul_add, mul_zero, ← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- The form `g⁻¹ dg` has imaginary values. -/
theorem re_star_mul_deriv (hg : g ∈ gaugeGroup M) (a : Fin 3) (x : M) :
    (star (g x) * e.deriv a g x).re = 0 := by
  have h := e.deriv_star a (mdifferentiableAt_of_mem_gaugeGroup hg x)
  rw [deriv_star_of_mem_gaugeGroup e hg] at h
  have h2 : star (star (g x) * e.deriv a g x) = -(star (g x) * e.deriv a g x) := by
    rw [star_mul, star_star, ← h, neg_mul, mul_assoc, star_mul_of_mem_gaugeGroup hg, mul_one]
  have h3 := congrArg QuaternionAlgebra.re h2
  simp only [Quaternion.re_star, Quaternion.re_neg] at h3
  linarith

/-- Conjugation by a unit keeps the real part. -/
theorem re_star_mul_mul {p : ℍ[ℝ]} (hp : star p * p = 1) (v : ℍ[ℝ]) :
    (star p * v * p).re = v.re := by
  have hp' : p * star p = 1 := by
    rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, hp]
  have hcomm : ∀ u w : ℍ[ℝ], (u * w).re = (w * u).re := fun u w => by simp; ring
  rw [hcomm, ← mul_assoc, hp', one_mul]

/-- The transform `g · A` of a connection is a connection. -/
theorem isConnection_gaugeTransform (hg : g ∈ gaugeGroup M) {A : Form M} (hA : IsConnection A) :
    IsConnection (gaugeTransform e g A) := by
  have hmul : ∀ {p q : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => p y * q y :=
    fun hp hq => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
      (hp.prodMk_space hq)
  intro a
  have he : gaugeTransform e g A a =
      fun x => star (g x) * A a x * g x + star (g x) * e.deriv a g x := by
    funext x
    simp [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg]
  rw [he]
  refine ⟨(hmul (hmul (star_mem_gaugeGroup hg).1 (hA a).1) hg.1).add
    (hmul (star_mem_gaugeGroup hg).1 (e.contMDiff_deriv a hg.1)), fun x => ?_⟩
  rw [Quaternion.re_add, re_star_mul_mul (star_mul_of_mem_gaugeGroup hg x), (hA a).2 x,
    re_star_mul_deriv e hg, add_zero]

/-- The action is on the right: `(g h) · A = h · (g · A)`. -/
theorem gaugeTransform_mul (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M) (A : Form M) :
    gaugeTransform e (fun x => g x * h x) A = gaugeTransform e h (gaugeTransform e g A) := by
  funext a x
  simp only [gaugeTransform]
  rw [e.deriv_fun_mul a (mdifferentiableAt_of_mem_gaugeGroup hg x)
    (mdifferentiableAt_of_mem_gaugeGroup hh x), mul_inv_rev, inv_eq_star_of_mem_gaugeGroup hg,
    inv_eq_star_of_mem_gaugeGroup hh]
  have h1 := star_mul_of_mem_gaugeGroup hg x
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (star (g x)) (g x), h1, one_mul]
  abel

end Group

/-- **The curvature is covariant**: `*F (g · A) = g⁻¹ (*F A) g`. -/
theorem starCurvature_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) (a : Fin 3) (x : M) :
    starCurvature e (gaugeTransform e g A) a x = star (g x) * starCurvature e A a x * g x := by
  set s : M → ℍ[ℝ] := fun y => star (g y) with hs
  have hgd := mdifferentiableAt_of_mem_gaugeGroup hg x
  have hsd := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hg) x
  have hAd : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (A b) x := fun b =>
    ((hA b).1 x).mdifferentiableAt (by simp)
  have hDd : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (e.deriv b g) x := fun b =>
    (e.contMDiff_deriv b hg.1 x).mdifferentiableAt (by simp)
  have he : ∀ b, gaugeTransform e g A b = fun y => s y * A b y * g y + s y * e.deriv b g y :=
    fun b => funext fun y => by simp [hs, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg]
  have hsA : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => s y * A b y) x := fun b =>
    hsd.mul (hAd b)
  have hsAg : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => s y * A b y * g y) x := fun b =>
    (hsA b).mul hgd
  have hsD : ∀ b, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => s y * e.deriv b g y) x :=
    fun b => hsd.mul (hDd b)
  have hD : ∀ c b, e.deriv c (gaugeTransform e g A b) x =
      s x * A b x * e.deriv c g x +
        (s x * e.deriv c (A b) x + -(s x * e.deriv c g x * s x) * A b x) * g x +
        (s x * e.deriv c (e.deriv b g) x + -(s x * e.deriv c g x * s x) * e.deriv b g x) := by
    intro c b
    rw [he b, e.deriv_fun_add c (hsAg b) (hsD b),
      e.deriv_fun_mul c (hsA b) hgd, e.deriv_fun_mul c hsd (hAd b),
      e.deriv_fun_mul c hsd (hDd b), deriv_star_of_mem_gaugeGroup e hg]
  have hcomm : e.deriv (a + 1) (e.deriv (a + 2) g) x - e.deriv (a + 2) (e.deriv (a + 1) g) x =
      ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • e.deriv k g x :=
    Manifold.frameDeriv_frameDeriv_sub e.isFrame (a + 1) (a + 2) hg.1 x
  have hgs : ∀ w : ℍ[ℝ], g x * (s x * w) = w := fun w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  simp only [starCurvature, Ring.lie_def]
  rw [hD, hD]
  simp only [he]
  have hsum : ∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x •
      (s x * A k x * g x + s x * e.deriv k g x) =
      s x * (∑ k, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • A k x) * g x +
        s x * (e.deriv (a + 1) (e.deriv (a + 2) g) x -
          e.deriv (a + 2) (e.deriv (a + 1) g) x) := by
    rw [hcomm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [smul_add, mul_smul_comm, smul_mul_assoc]
  rw [hsum]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc, hgs]
  rw [show star (g x) = s x from rfl]
  abel

omit [IsManifold (𝓡 3) ∞ M] in
/-- The trivial connection is a connection. -/
theorem isConnection_trivial : IsConnection (0 : Form M) :=
  fun _ => ⟨contMDiff_const, fun _ => by simp⟩

/-- The pure gauge connection `g · 0` is flat. -/
theorem starCurvature_gaugeTransform_zero {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    starCurvature e (gaugeTransform e g 0) = 0 := by
  have h0 : starCurvature e (0 : Form M) = 0 := by
    funext a x
    have hd : ∀ b, e.deriv b (0 : M → ℍ[ℝ]) x = 0 := fun b =>
      Manifold.frameDeriv_fun_const e.toFun b (0 : ℍ[ℝ]) x
    simp [starCurvature, Ring.lie_def, hd]
  funext a x
  rw [starCurvature_gaugeTransform e hg isConnection_trivial, h0]
  simp

end InstantonFloer.Closed
