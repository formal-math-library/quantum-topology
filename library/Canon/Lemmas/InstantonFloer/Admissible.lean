/-
Lemmas on the auxiliary data of the Floer complex: the complement of a link with an arc is open in
the sphere, the curvature along a line of connections, and the Hessian on the two kinds of
directions.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Mathlib.Analysis.Matrix.PosDef

/-!
# Lemmas on the auxiliary data

* The union of a link and its arc is compact, so the complement is open in the sphere, and a
  function that is smooth on the complement is differentiable along the frame there.
* Along a line `B + s b` of connections the curvature is
  `F_B + s d_B b + s² [b ∧ b] / 2`.
* The extended Hessian of a perturbed functional carries a pair `(γ, 0)` to `(0, -d_B γ)`.
* For the zero model connection, the extended Hessian at the zero connection annihilates the
  constant function `i`, so the zero connection is degenerate for every perturbation.
* For a positive definite metric the 3-form `⟨* b ∧ b⟩` is non-negative, and it vanishes only
  where `b` does.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace SingularInstanton

variable {n : ℕ}

/-! ### The complement of a link with an arc -/

/-- The union of a link and its arc in the 3-sphere is a closed set of quaternions. -/
theorem ArcLink.isClosed_singularSet (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsClosed Γ.singularSet := by
  have hlink : ∀ i, Continuous fun t => toQuaternion (Γ.link i t) := fun i =>
    continuous_toQuaternion.comp (continuous_subtype_val.comp (Γ.link.contMDiff i).continuous)
  have harc : Continuous fun s => toQuaternion (Γ.arcCoe s) :=
    continuous_toQuaternion.comp Γ.contDiff_arcCoe.continuous
  have he : Γ.singularSet =
      (⋃ i, (fun t => toQuaternion (Γ.link i t)) '' Set.Icc 0 (2 * Real.pi)) ∪
        (fun s => toQuaternion (Γ.arcCoe s)) '' Set.Icc 0 1 := by
    ext q
    constructor
    · rintro (⟨i, t, rfl⟩ | ⟨s, hs, rfl⟩)
      · obtain ⟨t', ht', e⟩ := (Γ.link.periodic i).exists_mem_Ico₀ (by positivity) t
        exact Or.inl (Set.mem_iUnion.2 ⟨i, t', Set.Ico_subset_Icc_self ht', by rw [e]⟩)
      · exact Or.inr ⟨s, hs, rfl⟩
    · rintro (h | ⟨s, hs, rfl⟩)
      · obtain ⟨i, t, -, rfl⟩ := Set.mem_iUnion.1 h
        exact Or.inl ⟨i, t, rfl⟩
      · exact Or.inr ⟨s, hs, rfl⟩
  rw [he]
  exact ((isCompact_iUnion fun i => isCompact_Icc.image (hlink i)).union
    (isCompact_Icc.image harc)).isClosed

/-- The complement of a link and its arc is the part of the sphere in an open set of
quaternions. -/
theorem ArcLink.complement_eq_inter (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Γ.complement = Γ.singularSetᶜ ∩ sphere 0 1 := by
  ext q
  simp only [ArcLink.complement, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
    mem_sphere_zero_iff_norm]
  exact and_comm

/-! ### Smooth functions on an open subset of the sphere -/

/-- The derivative along the frame is linear on the functions that are smooth on an open subset
of the sphere. -/
theorem frameDeriv_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f h : ℍ[ℝ] → F}
    (hf : SmoothOn f V) (hh : SmoothOn h V) (a : Fin 3) (s : ℝ) {x : ℍ[ℝ]} (hx : x ∈ V) :
    frameDeriv a (fun y => f y + s • h y) x = frameDeriv a f x + s • frameDeriv a h x := by
  have hx1 : ‖x‖ = 1 := by
    rw [hV] at hx
    exact mem_sphere_zero_iff_norm.1 hx.2
  have hf' := ((hf.contDiffAt_radial hU hV hx).differentiableAt (by simp)).hasFDerivAt
  have hh' := ((hh.contDiffAt_radial hU hV hx).differentiableAt (by simp)).hasFDerivAt
  have h1 := frameDeriv_eq_of_hasFDerivAt a (hf'.add (hh'.const_smul s))
  rw [← frameDeriv_radial a f hx1, ← frameDeriv_radial a h hx1,
    ← frameDeriv_radial a (fun y => f y + s • h y) hx1, frameDeriv_eq_of_hasFDerivAt a hf',
    frameDeriv_eq_of_hasFDerivAt a hh']
  exact h1

/-! ### The curvature along a line of connections -/

/-- Along the line `B + s b` of connections that are smooth on an open subset of the sphere, the
curvature is `F_B + s d_B b + s² [b ∧ b] / 2`. -/
theorem curvatureForm_add_smul {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {B b : Form} (hB : ∀ a, SmoothOn (B a) V) (hb : ∀ a, SmoothOn (b a) V) (s : ℝ) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : x ∈ V) :
    curvatureForm (B + s • b) a x =
      curvatureForm B a x + s • covCurl B b a x + (s * s) • ⁅b (a + 1) x, b (a + 2) x⁆ := by
  have h1 : ∀ c d : Fin 3, frameDeriv c ((B + s • b) d) x =
      frameDeriv c (B d) x + s • frameDeriv c (b d) x := fun c d =>
    frameDeriv_add_smul hU hV (hB d) (hb d) c s hx
  have h2 : ∀ d : Fin 3, (B + s • b) d x = B d x + s • b d x := fun d => rfl
  simp only [curvatureForm, covCurl, h1, h2, Ring.lie_def, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_sub, smul_add, smul_smul]
  module

/-- The derivative at `s = 0` of the curvature of the line `B + s b` is `d_B b`. -/
theorem hasDerivAt_curvatureForm_add_smul {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {B b : Form} (hB : ∀ a, SmoothOn (B a) V)
    (hb : ∀ a, SmoothOn (b a) V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    HasDerivAt (fun s : ℝ => curvatureForm (B + s • b) a x) (covCurl B b a x) 0 := by
  have h1 : (fun s : ℝ => curvatureForm (B + s • b) a x) = fun s : ℝ =>
      curvatureForm B a x + s • covCurl B b a x + (s * s) • ⁅b (a + 1) x, b (a + 2) x⁆ :=
    funext fun s => curvatureForm_add_smul hU hV hB hb s a hx
  rw [h1]
  have h2 : HasDerivAt (fun s : ℝ => s • covCurl B b a x) ((1 : ℝ) • covCurl B b a x) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const _
  have h3 : HasDerivAt (fun s : ℝ => (s * s) • ⁅b (a + 1) x, b (a + 2) x⁆)
      ((1 * 0 + 0 * 1 : ℝ) • ⁅b (a + 1) x, b (a + 2) x⁆) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const _
  have h4 : HasDerivAt (fun s : ℝ =>
      curvatureForm B a x + s • covCurl B b a x + (s * s) • ⁅b (a + 1) x, b (a + 2) x⁆)
      ((1 : ℝ) • covCurl B b a x + (1 * 0 + 0 * 1 : ℝ) • ⁅b (a + 1) x, b (a + 2) x⁆) 0 :=
    (h2.const_add (curvatureForm B a x)).add h3
  simpa using h4

/-! ### The Hessian on the two kinds of directions -/

/-- The extended Hessian of a perturbed functional carries a pair `(γ, 0)`, an infinitesimal
gauge transformation, to `(0, -d_B γ)`. -/
theorem perturbedHessian_pair_zero (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (B : Form)
    (γ : ℍ[ℝ] → ℍ[ℝ]) :
    perturbedHessian V G f B (γ, 0) = (0, fun a x => -covDeriv B γ a x) := by
  have h0 : ∀ (a : Fin 3) (x : ℍ[ℝ]), frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := fun a x =>
    frameDeriv_const a (0 : ℍ[ℝ]) x
  have hc : covCurl B 0 = 0 := by
    funext b y
    simp [covCurl, h0, Ring.lie_def]
  have hv : (fun (a : Fin 3) (x : ℍ[ℝ]) =>
      deriv (fun s : ℝ => variation V f (B + s • ((γ, 0) : Pair).2) a x) 0) = (0 : Form) := by
    funext a x
    simp
  rw [perturbedHessian, hv, starTwo_zero]
  refine Prod.ext ?_ ?_
  · funext x
    simp [extendedHessian, starOne_zero, covDiv, h0, Ring.lie_def]
  · funext a x
    simp [extendedHessian, hc, starTwo_zero]

/-- At a connection `B` through which the line `B + s b` consists of critical points of the
perturbed functional, the extended Hessian carries the pair `(0, b)` to `(-d_B^* b, 0)`: the
derivative of the equation `F + ν = 0` along the line is `d_B b + (Dν)_B(b) = 0`. -/
theorem perturbedHessian_zero_pair_of_isCriticalPoint {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) (G : Gram) {f : Form → ℝ} {B b : Form}
    (hB : ∀ a, SmoothOn (B a) V) (hb : ∀ a, SmoothOn (b a) V)
    (hcrit : ∀ s : ℝ, IsCriticalPoint V f (B + s • b)) {x : ℍ[ℝ]} (hx : x ∈ V) :
    (perturbedHessian V G f B (0, b)).1 x =
        (Real.sqrt (G x).det)⁻¹ • covDiv B (starOne G b) x ∧
      ∀ a, (perturbedHessian V G f B (0, b)).2 a x = 0 := by
  have h0 : ∀ (a : Fin 3) (x : ℍ[ℝ]), frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := fun a x =>
    frameDeriv_const a (0 : ℍ[ℝ]) x
  have hd : ∀ d : Fin 3, deriv (fun s : ℝ => variation V f (B + s • b) d x) 0 =
      -covCurl B b d x := by
    intro d
    have h1 : (fun s : ℝ => variation V f (B + s • b) d x) =
        fun s : ℝ => -curvatureForm (B + s • b) d x :=
      funext fun s => eq_neg_of_add_eq_zero_right (hcrit s d x hx)
    rw [h1]
    exact (hasDerivAt_curvatureForm_add_smul hU hV hB hb d hx).neg.deriv
  refine ⟨?_, fun a => ?_⟩
  · simp [perturbedHessian, extendedHessian]
  · show starTwo G (covCurl B b) a x - covDeriv B 0 a x + starTwo G (fun d y =>
      deriv (fun s : ℝ => variation V f (B + s • b) d y) 0) a x = 0
    simp only [starTwo, covDeriv, hd, h0, Pi.zero_apply, smul_neg, Finset.sum_neg_distrib,
      Ring.lie_def, mul_zero, zero_mul, sub_self, add_zero, sub_zero, add_neg_cancel]

/-! ### The zero connection is degenerate -/

/-- The zero connection is reducible: the constant function `i` is parallel.  So, for the zero
model connection, it is a degenerate critical point of every perturbation, on every non-empty
set and for every metric. -/
theorem not_hasInjectiveHessian_zero {V : Set ℍ[ℝ]} (hV : V.Nonempty) (G : Gram) (f : Form → ℝ) :
    ¬ HasInjectiveHessian V G 0 f 0 := by
  intro h
  obtain ⟨x₁, hx₁⟩ := hV
  have hH0 : ∀ A : Form, extendedHessian G A 0 = 0 := by
    intro A
    have hd : ∀ a : Fin 3, ∀ x : ℍ[ℝ], frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 :=
      fun a x => frameDeriv_const a (0 : ℍ[ℝ]) x
    have h1 : starOne G (0 : Form) = fun _ _ => 0 := by
      funext a x
      simp [starOne]
    have h2 : covCurl A (0 : Form) = fun _ _ => 0 := by
      funext a x
      simp [covCurl, Ring.lie_def, hd]
    refine Prod.ext ?_ ?_
    · funext x
      show (Real.sqrt (G x).det)⁻¹ • covDiv A (starOne G (0 : Form)) x = 0
      rw [h1]
      have hd' : ∀ a : Fin 3, frameDeriv a (fun _ : ℍ[ℝ] => (0 : ℍ[ℝ])) x = 0 := fun a => hd a x
      simp [covDiv, hd', Ring.lie_def]
    · funext a x
      show starTwo G (covCurl A (0 : Form)) a x - covDeriv A (0 : ℍ[ℝ] → ℍ[ℝ]) a x = 0
      rw [h2]
      simp [starTwo, covDeriv, Ring.lie_def, hd]
  have hH : extendedHessian G 0 ((fun _ => imUnit 0, 0) : Pair) = 0 := by
    have hd : ∀ a : Fin 3, ∀ x : ℍ[ℝ], frameDeriv a (fun _ : ℍ[ℝ] => imUnit 0) x = 0 :=
      fun a x => frameDeriv_const a (imUnit 0) x
    have h' := hH0 0
    refine Prod.ext ?_ ?_
    · show (extendedHessian G 0 (0 : Pair)).1 = (0 : Pair).1
      rw [h']
    · funext a x
      have h2 : covCurl 0 (0 : Form) = fun _ _ => 0 := by
        funext a x
        have hd0 : ∀ a : Fin 3, ∀ x : ℍ[ℝ], frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 :=
          fun a x => frameDeriv_const a (0 : ℍ[ℝ]) x
        simp [covCurl, Ring.lie_def, hd0]
      show starTwo G (covCurl 0 (0 : Form)) a x - covDeriv 0 (fun _ => imUnit 0) a x = 0
      rw [h2]
      simp [starTwo, covDeriv, Ring.lie_def, hd]
  have hsm : IsOrbifoldSmooth V G 0 ((fun _ => imUnit 0, 0) : Pair) := by
    refine ⟨contDiffOn_const, fun a => contDiffOn_const, fun x _ => ⟨re_imUnit 0, fun a => rfl⟩,
      fun l => ?_⟩
    cases l with
    | zero =>
      refine ⟨1, fun x _ => ?_⟩
      simp [pairNorm, norm_imUnit]
    | succ l =>
      refine ⟨0, fun x _ => ?_⟩
      have hit : ∀ m : ℕ, (extendedHessian G 0)^[m] (0 : Pair) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply, hH0, ih]
      rw [Function.iterate_succ_apply, hH, hit]
      simp [pairNorm]
  have hker : ∀ x ∈ V, (perturbedHessian V G f 0 ((fun _ => imUnit 0, 0) : Pair)).1 x = 0 ∧
      ∀ a, (perturbedHessian V G f 0 ((fun _ => imUnit 0, 0) : Pair)).2 a x = 0 := by
    have hp : perturbedHessian V G f 0 ((fun _ => imUnit 0, 0) : Pair) = 0 := by
      rw [perturbedHessian, hH]
      refine Prod.ext ?_ ?_
      · simp
      · funext a x
        simp [starTwo]
    intro x _
    rw [hp]
    exact ⟨rfl, fun a => rfl⟩
  exact imUnit_ne_zero 0 (h _ hsm hker x₁ hx₁).1

/-! ### The Hodge star of a positive definite metric -/

/-- The coefficient `∑ₐ ⟨(* b)_a, b_a⟩` of the 3-form `⟨* b ∧ b⟩` is `√(det G)` times the sum,
over the four components of the quaternions, of the inverse metric on the component of `b`. -/
theorem sum_inner_starOne (G : Gram) (b : Form) (x : ℍ[ℝ]) :
    ∑ c, ⟪starOne G b c x, b c x⟫ = Real.sqrt (G x).det *
      ((fun c => (b c x).re) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (b c x).re) +
        (fun c => (b c x).imI) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (b c x).imI) +
        (fun c => (b c x).imJ) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (b c x).imJ) +
        (fun c => (b c x).imK) ⬝ᵥ (G x)⁻¹.mulVec fun c => (b c x).imK) := by
  simp only [starOne, inner_smul_left, inner_eq_components, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, RCLike.conj_to_real, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  ring

/-- For a positive definite metric the coefficient of `⟨* b ∧ b⟩` is non-negative at every
point. -/
theorem sum_inner_starOne_nonneg {G : Gram} {x : ℍ[ℝ]} (hG : (G x).PosDef) (b : Form) :
    0 ≤ ∑ c, ⟪starOne G b c x, b c x⟫ := by
  have h := hG.inv.posSemidef.dotProduct_mulVec_nonneg
  simp only [star_trivial] at h
  rw [sum_inner_starOne]
  exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _))
    (h _))

/-- For a positive definite metric the coefficient of `⟨* b ∧ b⟩` vanishes only at the points
where `b` vanishes. -/
theorem eq_zero_of_sum_inner_starOne_eq_zero {G : Gram} {x : ℍ[ℝ]} (hG : (G x).PosDef)
    {b : Form} (h0 : ∑ c, ⟪starOne G b c x, b c x⟫ = 0) (c : Fin 3) : b c x = 0 := by
  have h := hG.inv.posSemidef.dotProduct_mulVec_nonneg
  simp only [star_trivial] at h
  have hpos : ∀ w : Fin 3 → ℝ, w ⬝ᵥ (G x)⁻¹.mulVec w = 0 → w = 0 := by
    intro w hw
    by_contra hne
    have h1 := hG.inv.dotProduct_mulVec_pos hne
    rw [star_trivial, hw] at h1
    exact lt_irrefl _ h1
  rw [sum_inner_starOne] at h0
  have hs : 0 < Real.sqrt (G x).det := Real.sqrt_pos.2 hG.det_pos
  have h1 := (mul_eq_zero.1 h0).resolve_left hs.ne'
  have n1 := h fun c => (b c x).re
  have n2 := h fun c => (b c x).imI
  have n3 := h fun c => (b c x).imJ
  have n4 := h fun c => (b c x).imK
  have e1 := hpos (fun c => (b c x).re) (by linarith)
  have e2 := hpos (fun c => (b c x).imI) (by linarith)
  have e3 := hpos (fun c => (b c x).imJ) (by linarith)
  have e4 := hpos (fun c => (b c x).imK) (by linarith)
  ext
  · exact congrFun e1 c
  · exact congrFun e2 c
  · exact congrFun e3 c
  · exact congrFun e4 c

/-! ### Gauge invariance of the holonomy perturbations -/

/-- If every parallel transport of `A` along `c` over `[0, T]` has the same value at `T` as the
parallel transport `u`, that value is the parallel transport of `A` to the time `T`. -/
theorem transport_eq_of_forall_eq {A : Form} {c u : ℝ → ℍ[ℝ]} {T : ℝ} (hu : IsTransport A c T u)
    (huniq : ∀ v, IsTransport A c T v → v T = u T) : transport A c T = u T := by
  have hex : ∃! w, ∃ v, IsTransport A c T v ∧ v T = w :=
    ⟨u T, ⟨u, hu, rfl⟩, by
      rintro w ⟨v, hv, rfl⟩
      exact huniq v hv⟩
  rw [transport, dif_pos hex]
  obtain ⟨v, hv, hvw⟩ := hex.choose_spec.1
  rw [← hvw]
  exact huniq v hv

/-- Undoing a gauge transformation: on the velocity of a curve on the unit sphere, the transform
by `g⁻¹` of the transform by `g` of a connection form takes the values of the form. -/
theorem alongCurve_gaugeTransform_inv {A : Form} {g : ℍ[ℝ] → ℍ[ℝ]} {c : ℝ → ℍ[ℝ]} {τ : ℝ}
    (hg : DifferentiableAt ℝ g (c τ)) (hg0 : g (c τ) ≠ 0) :
    alongCurve (gaugeTransform (fun y => (g y)⁻¹) (gaugeTransform g A)) c τ =
      alongCurve A c τ := by
  refine alongCurve_congr fun a => ?_
  have h1 : g (c τ) * (g (c τ))⁻¹ = 1 := mul_inv_cancel₀ hg0
  simp only [gaugeTransform, frameDeriv_inv a hg hg0, inv_inv]
  calc g (c τ) * ((g (c τ))⁻¹ * A a (c τ) * g (c τ) + (g (c τ))⁻¹ * frameDeriv a g (c τ)) *
        (g (c τ))⁻¹ + g (c τ) * -((g (c τ))⁻¹ * frameDeriv a g (c τ) * (g (c τ))⁻¹) =
      g (c τ) * (g (c τ))⁻¹ * A a (c τ) * (g (c τ) * (g (c τ))⁻¹) +
        (g (c τ) * (g (c τ))⁻¹ * frameDeriv a g (c τ) * (g (c τ))⁻¹ -
          g (c τ) * (g (c τ))⁻¹ * frameDeriv a g (c τ) * (g (c τ))⁻¹) := by noncomm_ring
    _ = A a (c τ) := by rw [h1, one_mul, mul_one, sub_self, add_zero]

/-- The parallel transport of the transform `A^g = g⁻¹ A g + g⁻¹ dg` around a closed curve `c`
on the unit sphere is `g(c 0)⁻¹ p g(c 0)`, where `p` is the parallel transport of `A`, for every
connection form `A`: the parallel transports of `A` and of `A^g` correspond, so that one of the
two is `1` for want of a solution exactly when the other is. -/
theorem transport_gaugeTransform_of_closed (A : Form) {g : ℍ[ℝ] → ℍ[ℝ]} {c : ℝ → ℍ[ℝ]} {T : ℝ}
    (hT : 0 ≤ T) (hc : ∀ τ, ‖c τ‖ = 1) (hcd : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ c τ)
    (hg : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ g (c τ)) (hg0 : ∀ τ ∈ Set.Icc 0 T, g (c τ) ≠ 0)
    (hc0 : c T = c 0) :
    transport (gaugeTransform g A) c T = (g (c 0))⁻¹ * transport A c T * g (c 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, hT⟩
  have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_refl _⟩
  have hgT : g (c T) ≠ 0 := hg0 T hTm
  have hg00 : g (c 0) ≠ 0 := hg0 0 h0
  have hfwd : ∀ u, IsTransport A c T u →
      IsTransport (gaugeTransform g A) c T fun τ => (g (c τ))⁻¹ * u τ * g (c 0) := fun u hu =>
    hu.gaugeTransform hT hc hcd hg hg0
  have hbwd : ∀ u, IsTransport (gaugeTransform g A) c T u →
      IsTransport A c T fun τ => g (c τ) * u τ * (g (c 0))⁻¹ := by
    intro u hu
    have h1 := hu.gaugeTransform (g := fun y => (g y)⁻¹) hT hc hcd
      (fun τ hτ => (differentiableAt_inv (𝕜 := ℝ) (hg0 τ hτ)).comp (c τ) (hg τ hτ))
      (fun τ hτ => inv_ne_zero (hg0 τ hτ))
    simp only [inv_inv] at h1
    refine ⟨h1.1, fun τ hτ => ?_⟩
    have h2 := h1.2 τ hτ
    rwa [alongCurve_gaugeTransform_inv (hg τ hτ) (hg0 τ hτ)] at h2
  have hcancel : ∀ w : ℍ[ℝ], (g (c T))⁻¹ * (g (c T) * w * (g (c 0))⁻¹) * g (c 0) = w := by
    intro w
    calc (g (c T))⁻¹ * (g (c T) * w * (g (c 0))⁻¹) * g (c 0) =
        (g (c T))⁻¹ * g (c T) * w * ((g (c 0))⁻¹ * g (c 0)) := by noncomm_ring
      _ = w := by rw [inv_mul_cancel₀ hgT, inv_mul_cancel₀ hg00, one_mul, mul_one]
  have hcancel' : ∀ w : ℍ[ℝ], g (c T) * ((g (c T))⁻¹ * w * g (c 0)) * (g (c 0))⁻¹ = w := by
    intro w
    calc g (c T) * ((g (c T))⁻¹ * w * g (c 0)) * (g (c 0))⁻¹ =
        g (c T) * (g (c T))⁻¹ * w * (g (c 0) * (g (c 0))⁻¹) := by noncomm_ring
      _ = w := by rw [mul_inv_cancel₀ hgT, mul_inv_cancel₀ hg00, one_mul, mul_one]
  by_cases hex : ∃! w, ∃ u, IsTransport A c T u ∧ u T = w
  · obtain ⟨w, ⟨u, hu, rfl⟩, huniq⟩ := hex
    have hA : transport A c T = u T :=
      transport_eq_of_forall_eq hu fun v hv => huniq _ ⟨v, hv, rfl⟩
    have hAg : transport (gaugeTransform g A) c T = (g (c T))⁻¹ * u T * g (c 0) := by
      refine transport_eq_of_forall_eq (hfwd u hu) fun v hv => ?_
      have h1 : g (c T) * v T * (g (c 0))⁻¹ = u T := huniq _ ⟨_, hbwd v hv, rfl⟩
      show v T = (g (c T))⁻¹ * u T * g (c 0)
      rw [← h1, hcancel]
    rw [hAg, hA, hc0]
  · have hex' : ¬∃! w, ∃ u, IsTransport (gaugeTransform g A) c T u ∧ u T = w := by
      rintro ⟨w, ⟨v, hv, rfl⟩, huniq⟩
      refine hex ⟨_, ⟨_, hbwd v hv, rfl⟩, ?_⟩
      rintro w ⟨u, hu, rfl⟩
      have h1 : (g (c T))⁻¹ * u T * g (c 0) = v T := huniq _ ⟨_, hfwd u hu, rfl⟩
      show u T = g (c T) * v T * (g (c 0))⁻¹
      rw [← h1, hcancel']
    rw [transport, dif_neg hex', transport, dif_neg hex, mul_one, inv_mul_cancel₀ hg00]

/-- The holonomy of the transform `A^g` of any connection form `A` by a gauge transformation `g`
over an open subset `V` of the sphere, around a closed differentiable curve `c` in `V`, is
`g(c 0)⁻¹ h g(c 0)`, where `h` is the holonomy of `A`. -/
theorem holonomyAround_gaugeTransform_of_mem_gaugeGroup {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) (A : Form)
    {c : ℝ → ℍ[ℝ]} (hcV : ∀ τ, c τ ∈ V) (hcd : ∀ τ, DifferentiableAt ℝ c τ)
    (hc0 : c (2 * Real.pi) = c 0) :
    holonomyAround (gaugeTransform g A) c = (g (c 0))⁻¹ * holonomyAround A c * g (c 0) := by
  have hc : ∀ τ, ‖c τ‖ = 1 := fun τ => by
    have h := hcV τ
    rw [hV] at h
    exact mem_sphere_zero_iff_norm.1 h.2
  have hfix : ∀ τ, ‖c τ‖⁻¹ • c τ = c τ := fun τ => by rw [hc τ, inv_one, one_smul]
  have hne : ∀ τ, g (c τ) ≠ 0 := fun τ h0 => by
    have h1 := hg.2 (c τ) (hcV τ)
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have h1 : holonomyAround (gaugeTransform g A) c =
      holonomyAround (gaugeTransform (fun y => g (‖y‖⁻¹ • y)) A) c := by
    refine holonomyAround_congr fun τ => alongCurve_congr fun a => ?_
    simp only [gaugeTransform, hfix, frameDeriv_radial a g (hc τ)]
  have h2 := transport_gaugeTransform_of_closed A (g := fun y => g (‖y‖⁻¹ • y))
    (c := c) (T := 2 * Real.pi) (by positivity) hc (fun τ _ => hcd τ)
    (fun τ _ => (hg.1.contDiffAt_radial hU hV (hcV τ)).differentiableAt (by simp))
    (fun τ _ => by
      show g (‖c τ‖⁻¹ • c τ) ≠ 0
      rw [hfix]
      exact hne τ) hc0
  simp only [hfix] at h2
  rw [h1]
  exact h2

/-- A cylinder function on `V` only depends on the connection form over `V`. -/
theorem cylinderFunctional_congr {V : Set ℍ[ℝ]} {l : ℕ}
    {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {h : (Fin l → ℍ[ℝ]) → ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hcyl : IsCylinder V q h μ) {B B' : Form}
    (hB : ∀ a, ∀ x ∈ V, B a x = B' a x) :
    cylinderFunctional q h μ B = cylinderFunctional q h μ B' := by
  obtain ⟨-, -, hqV, -, -, -, -, -, ⟨r, hr, hμ⟩, -⟩ := hcyl
  simp only [cylinderFunctional]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show h (fun j => holonomyAround B fun τ => q j τ y) * μ y =
    h (fun j => holonomyAround B' fun τ => q j τ y) * μ y
  by_cases hy : ‖y‖ ≤ 1
  · have hh : (fun j => holonomyAround B fun τ => q j τ y) =
        fun j => holonomyAround B' fun τ => q j τ y :=
      funext fun j => holonomyAround_congr fun τ =>
        alongCurve_congr fun a => hB a _ (hqV j τ y hy).1
    rw [hh]
  · rw [hμ y (by linarith), mul_zero, mul_zero]

/-- A holonomy perturbation on `V` only depends on the connection form over `V`. -/
theorem IsHolonomyPerturbation.congr {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    (hf : IsHolonomyPerturbation V G A₀ f) {B B' : Form} (hB : ∀ a, ∀ x ∈ V, B a x = B' a x) :
    f B = f B' := by
  obtain ⟨F, C, hF, π, -, rfl⟩ := hf
  refine tsum_congr fun i => ?_
  obtain ⟨l, q, h, μ, hcyl, e⟩ := hF.2.1 i
  rw [e, cylinderFunctional_congr hcyl hB]

/-- A cylinder function on the connections over an open subset of the sphere is invariant under
the gauge group: the holonomies around the closed curves of a family start at one point, so that
a gauge transformation conjugates them by one unit quaternion. -/
theorem cylinderFunctional_gaugeTransform {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {l : ℕ} {q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    {h : (Fin l → ℍ[ℝ]) → ℝ} {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hcyl : IsCylinder V q h μ)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) (B : Form) :
    cylinderFunctional q h μ (gaugeTransform g B) = cylinderFunctional q h μ B := by
  obtain ⟨hq, hper, hqV, hbase, -, hinv, -, -, ⟨r, hr, hμ⟩, -⟩ := hcyl
  simp only [cylinderFunctional]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show h (fun j => holonomyAround (gaugeTransform g B) fun τ => q j τ y) * μ y =
    h (fun j => holonomyAround B fun τ => q j τ y) * μ y
  by_cases hy : ‖y‖ ≤ 1
  · have hhol : ∀ j, holonomyAround (gaugeTransform g B) (fun τ => q j τ y) =
        (g (q j 0 y))⁻¹ * holonomyAround B (fun τ => q j τ y) * g (q j 0 y) := fun j =>
      holonomyAround_gaugeTransform_of_mem_gaugeGroup hU hV hg B (c := fun τ => q j τ y)
        (fun τ => (hqV j τ y hy).1)
        (fun τ => (((hq j).differentiable (by simp)).comp
          (differentiable_id.prodMk (differentiable_const y))) τ)
        (by
          have h1 := hper j y 0
          simpa using h1)
    rcases isEmpty_or_nonempty (Fin l) with hl | ⟨⟨j₀⟩⟩
    · have e : (fun j => holonomyAround (gaugeTransform g B) fun τ => q j τ y) =
          fun j => holonomyAround B fun τ => q j τ y := funext fun j => (hl.false j).elim
      rw [e]
    · have hn : ‖g (q j₀ 0 y)‖ = 1 := hg.2 _ (hqV j₀ 0 y hy).1
      have hstar : star ((g (q j₀ 0 y))⁻¹) = g (q j₀ 0 y) := by
        rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hn]
        simp
      have e : (fun j => holonomyAround (gaugeTransform g B) fun τ => q j τ y) =
          fun j => (g (q j₀ 0 y))⁻¹ * holonomyAround B (fun τ => q j τ y) *
            star ((g (q j₀ 0 y))⁻¹) := funext fun j => by
        rw [hhol j, hstar, hbase j j₀ y hy]
      rw [e, hinv _ _ (by rw [norm_inv, hn, inv_one])]
  · rw [hμ y (by linarith), mul_zero, mul_zero]

/-- A holonomy perturbation on the connections over an open subset of the sphere is invariant
under the gauge group. -/
theorem IsHolonomyPerturbation.gaugeTransform_eq {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {G : Gram} {A₀ : Form} {f : Form → ℝ}
    (hf : IsHolonomyPerturbation V G A₀ f) {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) (B : Form) :
    f (gaugeTransform g B) = f B := by
  obtain ⟨F, C, hF, π, -, rfl⟩ := hf
  refine tsum_congr fun i => ?_
  obtain ⟨l, q, h, μ, hcyl, e⟩ := hF.2.1 i
  rw [e, cylinderFunctional_gaugeTransform hU hV hcyl hg B]

/-! ### Convergence of the trajectories for a positive definite metric -/

/-- The Cauchy-Schwarz inequality for a positive definite matrix `G`, at a coordinate: the
square of a coordinate of a vector is at most the diagonal entry of `G` times the value of the
inverse matrix on the vector. -/
theorem sq_apply_le_of_posDef {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) (w : Fin 3 → ℝ)
    (a : Fin 3) : w a ^ 2 ≤ G a a * (w ⬝ᵥ G⁻¹.mulVec w) := by
  have hGz : G.mulVec (G⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG.det_pos.ne'),
      Matrix.one_mulVec]
  have hT : G.transpose = G :=
    (Matrix.conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian
  have hsymm : ∀ p q : Fin 3 → ℝ, p ⬝ᵥ G.mulVec q = q ⬝ᵥ G.mulVec p := by
    intro p q
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hT, Matrix.vecMul_transpose]
    exact dotProduct_comm _ _
  have hnn : ∀ p : Fin 3 → ℝ, 0 ≤ p ⬝ᵥ G.mulVec p := fun p => by
    have h := hG.posSemidef.dotProduct_mulVec_nonneg p
    rwa [star_trivial] at h
  have hquad : ∀ r : ℝ, 0 ≤ (G⁻¹.mulVec w ⬝ᵥ G.mulVec (G⁻¹.mulVec w)) * (r * r) +
      (2 * w a) * r + G a a := by
    intro r
    have h1 := hnn (Pi.single a 1 + r • G⁻¹.mulVec w)
    have e : (Pi.single a 1 + r • G⁻¹.mulVec w) ⬝ᵥ G.mulVec (Pi.single a 1 + r • G⁻¹.mulVec w) =
        (G⁻¹.mulVec w ⬝ᵥ G.mulVec (G⁻¹.mulVec w)) * (r * r) + (2 * w a) * r + G a a := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hsymm (G⁻¹.mulVec w) (Pi.single a 1), hGz]
      simp only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]
      ring
    rwa [e] at h1
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hQ : w ⬝ᵥ G⁻¹.mulVec w = G⁻¹.mulVec w ⬝ᵥ G.mulVec (G⁻¹.mulVec w) := by
    rw [hGz, dotProduct_comm]
  rw [hQ]
  nlinarith

/-- For a metric that is positive definite at `x`, the components at `x` of the 1-form of a pair
are bounded by a multiple of the pointwise norm of the pair. -/
theorem norm_snd_le_pairNorm {G : Gram} {x : ℍ[ℝ]} (hG : (G x).PosDef) (u : Pair) (a : Fin 3) :
    ‖u.2 a x‖ ≤ Real.sqrt (G x a a) * pairNorm G u x := by
  have hsum : ∑ c, ∑ d, (G x)⁻¹ c d * ⟪u.2 c x, u.2 d x⟫ =
      (fun c => (u.2 c x).re) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (u.2 c x).re) +
        (fun c => (u.2 c x).imI) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (u.2 c x).imI) +
        (fun c => (u.2 c x).imJ) ⬝ᵥ (G x)⁻¹.mulVec (fun c => (u.2 c x).imJ) +
        (fun c => (u.2 c x).imK) ⬝ᵥ (G x)⁻¹.mulVec fun c => (u.2 c x).imK := by
    simp only [inner_eq_components, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have h1 := sq_apply_le_of_posDef hG (fun c => (u.2 c x).re) a
  have h2 := sq_apply_le_of_posDef hG (fun c => (u.2 c x).imI) a
  have h3 := sq_apply_le_of_posDef hG (fun c => (u.2 c x).imJ) a
  have h4 := sq_apply_le_of_posDef hG (fun c => (u.2 c x).imK) a
  have hn : ‖u.2 a x‖ ^ 2 = (u.2 a x).re ^ 2 + (u.2 a x).imI ^ 2 + (u.2 a x).imJ ^ 2 +
      (u.2 a x).imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hdiag : 0 ≤ G x a a := hG.posSemidef.diag_nonneg
  rw [pairNorm, hsum, ← Real.sqrt_mul hdiag]
  refine Real.le_sqrt_of_sq_le ?_
  rw [hn]
  nlinarith [mul_nonneg hdiag (sq_nonneg ‖u.1 x‖)]

/-- A trajectory converges to its end for `t → +∞` at every point of `V` where the metric is
positive definite. -/
theorem IsFlowLine.tendsto_atTop_of_posDef {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    {α β : Form} {A : ℝ → Form} (h : IsFlowLine V G A₀ f α β A) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ V) (hG : (G x).PosDef) :
    Filter.Tendsto (fun t => A t a x) Filter.atTop (nhds (β a x)) := by
  obtain ⟨δ, hδ, hC⟩ := h.2.2.2.2
  obtain ⟨C, hC⟩ := hC 0 0
  have h1 : Filter.Tendsto (fun t : ℝ => Real.sqrt (G x a a) * (C * Real.exp (-δ * t)))
      Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun t : ℝ => -δ * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul C).const_mul (Real.sqrt (G x a a))
  have h3 : Filter.Tendsto (fun t => A t a x - β a x) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have h4 : pairNorm G (0, A t - β) x ≤ C * Real.exp (-δ * |t|) := hC t ht x hx
    rw [abs_of_nonneg ht] at h4
    exact (norm_snd_le_pairNorm hG (0, A t - β) a).trans
      (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
  simpa using h3.add_const (β a x)

/-- A trajectory converges to its starting point for `t → -∞` at every point of `V` where the
metric is positive definite. -/
theorem IsFlowLine.tendsto_atBot_of_posDef {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    {α β : Form} {A : ℝ → Form} (h : IsFlowLine V G A₀ f α β A) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ V) (hG : (G x).PosDef) :
    Filter.Tendsto (fun t => A t a x) Filter.atBot (nhds (α a x)) := by
  obtain ⟨δ, hδ, hC⟩ := h.2.2.2.1
  obtain ⟨C, hC⟩ := hC 0 0
  have h1 : Filter.Tendsto (fun t : ℝ => Real.sqrt (G x a a) * (C * Real.exp (δ * t)))
      Filter.atBot (nhds 0) := by
    have h2 : Filter.Tendsto (fun t : ℝ => δ * t) Filter.atBot Filter.atBot :=
      Filter.tendsto_id.const_mul_atBot hδ
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul C).const_mul (Real.sqrt (G x a a))
  have h3 : Filter.Tendsto (fun t => A t a x - α a x) Filter.atBot (nhds 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
    have h4 : pairNorm G (0, A t - α) x ≤ C * Real.exp (-δ * |t|) := hC t ht x hx
    rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg] at h4
    exact (norm_snd_le_pairNorm hG (0, A t - α) a).trans
      (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _))
  simpa using h3.add_const (α a x)

/-! ### The gauge group acts on the connections over an open subset of the sphere -/

/-- The derivative along the frame at a point of an open subset `V = U ∩ S³` of the sphere only
depends on the values of the function on `V`. -/
theorem frameDeriv_congr_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) (a : Fin 3) {f f' : ℍ[ℝ] → F}
    (h : ∀ y ∈ V, f y = f' y) {x : ℍ[ℝ]} (hx : x ∈ V) : frameDeriv a f x = frameDeriv a f' x := by
  subst hV
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx.2
  have hc : Filter.Tendsto (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
      (nhds 0) (nhds x) := by
    have h1 := (hasDerivAt_frameCurve x (imUnit a)).continuousAt
    have h2 : x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit a) = x := frameCurve_zero x _
    rw [ContinuousAt, h2] at h1
    exact h1
  have hev : (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) =ᶠ[nhds 0]
      fun s : ℝ => f' (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) := by
    filter_upwards [hc.eventually (hU.mem_nhds hx.1)] with s hs
    exact h _ ⟨hs, mem_sphere_zero_iff_norm.2 ((norm_frameCurve a x s).trans hx1)⟩
  exact hev.deriv_eq

/-- The product of two gauge transformations is a gauge transformation. -/
theorem mul_mem_gaugeGroup {V : Set ℍ[ℝ]} {g h : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V)
    (hh : h ∈ gaugeGroup V) : (fun y => g y * h y) ∈ gaugeGroup V :=
  ⟨ContDiffOn.mul hg.1 hh.1, fun x hx => by rw [norm_mul, hg.2 x hx, hh.2 x hx, mul_one]⟩

/-- The conjugate of a gauge transformation, its inverse, is a gauge transformation. -/
theorem star_mem_gaugeGroup {V : Set ℍ[ℝ]} {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) :
    (fun y => star (g y)) ∈ gaugeGroup V := by
  refine ⟨?_, fun x hx => by rw [norm_star, hg.2 x hx]⟩
  have h1 : ContDiffOn ℝ ∞ (fun y : ℍ[ℝ] => innerSL ℝ (1 : ℍ[ℝ]) (g (‖y‖⁻¹ • y)))
      {y | ‖y‖⁻¹ • y ∈ V} := (innerSL ℝ (1 : ℍ[ℝ])).contDiff.comp_contDiffOn hg.1
  have h2 : ContDiffOn ℝ ∞ (fun y : ℍ[ℝ] =>
      (2 * innerSL ℝ (1 : ℍ[ℝ]) (g (‖y‖⁻¹ • y))) • (1 : ℍ[ℝ]) - g (‖y‖⁻¹ • y))
      {y | ‖y‖⁻¹ • y ∈ V} := ((contDiffOn_const.mul h1).smul contDiffOn_const).sub hg.1
  have e : ∀ q : ℍ[ℝ], star q = (2 * innerSL ℝ (1 : ℍ[ℝ]) q) • (1 : ℍ[ℝ]) - q := by
    intro q
    have h3 : innerSL ℝ (1 : ℍ[ℝ]) q = q.re := by simp [Quaternion.inner_def]
    rw [h3, Quaternion.star_eq_two_re_sub]
    congr 1
    ext <;> simp
  exact h2.congr fun y _ => e _

/-- The transform of a connection form by a product of gauge transformations over an open
subset of the sphere: `A^{gh} = (A^g)^h`. -/
theorem gaugeTransform_mul {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {g h : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) (hh : h ∈ gaugeGroup V) (A : Form) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : x ∈ V) :
    gaugeTransform (fun y => g y * h y) A a x = gaugeTransform h (gaugeTransform g A) a x := by
  have hx1 : ‖x‖ = 1 := by
    rw [hV] at hx
    exact mem_sphere_zero_iff_norm.1 hx.2
  have hfix : ‖x‖⁻¹ • x = x := by rw [hx1, inv_one, one_smul]
  have hg' := (hg.1.contDiffAt_radial hU hV hx).differentiableAt (by simp)
  have hh' := (hh.1.contDiffAt_radial hU hV hx).differentiableAt (by simp)
  have hgx : g x ≠ 0 := fun h0 => by
    have h1 := hg.2 x hx
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hhx : h x ≠ 0 := fun h0 => by
    have h1 := hh.2 x hx
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hd : frameDeriv a (fun y => g y * h y) x =
      frameDeriv a g x * h x + g x * frameDeriv a h x := by
    have h1 := frameDeriv_mul a hg' hh'
    rw [hfix, frameDeriv_radial a g hx1, frameDeriv_radial a h hx1] at h1
    rw [← h1]
    exact (frameDeriv_radial a (fun y => g y * h y) hx1).symm
  simp only [gaugeTransform, hd, mul_inv_rev]
  have hG : ∀ X : ℍ[ℝ], (g x)⁻¹ * (g x * X) = X := fun X => by
    rw [← mul_assoc, inv_mul_cancel₀ hgx, one_mul]
  calc (h x)⁻¹ * (g x)⁻¹ * A a x * (g x * h x) +
        (h x)⁻¹ * (g x)⁻¹ * (frameDeriv a g x * h x + g x * frameDeriv a h x) =
      (h x)⁻¹ * ((g x)⁻¹ * A a x * g x + (g x)⁻¹ * frameDeriv a g x) * h x +
        (h x)⁻¹ * ((g x)⁻¹ * (g x * frameDeriv a h x)) := by noncomm_ring
    _ = (h x)⁻¹ * ((g x)⁻¹ * A a x * g x + (g x)⁻¹ * frameDeriv a g x) * h x +
        (h x)⁻¹ * frameDeriv a h x := by rw [hG]

/-- A gauge transformation that is `1` on an open subset of the sphere fixes every connection
form there. -/
theorem gaugeTransform_of_eq_one {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : ∀ y ∈ V, g y = 1) (A : Form) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    gaugeTransform g A a x = A a x := by
  have hd : frameDeriv a g x = 0 := by
    rw [frameDeriv_congr_of_eqOn hU hV a (f' := fun _ => 1) hg hx]
    exact frameDeriv_const a (1 : ℍ[ℝ]) x
  simp [gaugeTransform, hd, hg x hx]

/-- Undoing a gauge transformation over an open subset of the sphere: `(A^g)^{g⁻¹} = A`. -/
theorem gaugeTransform_star_gaugeTransform {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) (A : Form) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : x ∈ V) :
    gaugeTransform (fun y => star (g y)) (gaugeTransform g A) a x = A a x := by
  rw [← gaugeTransform_mul hU hV hg (star_mem_gaugeGroup hg) A a hx]
  exact gaugeTransform_of_eq_one hU hV (fun y hy => mul_star_of_norm_eq_one (hg.2 y hy)) A a hx

/-- The transform of a connection form at a point only depends on the value of the form at that
point. -/
theorem gaugeTransform_congr {g : ℍ[ℝ] → ℍ[ℝ]} {A A' : Form} {a : Fin 3} {x : ℍ[ℝ]}
    (h : A a x = A' a x) : gaugeTransform g A a x = gaugeTransform g A' a x := by
  simp only [gaugeTransform, h]

/-! ### The critical point equation under the gauge group -/

/-- The curvature at a point of an open subset `V = U ∩ S³` of the sphere only depends on the
connection form over `V`. -/
theorem curvatureForm_congr_of_eqOn {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {A A' : Form} (h : ∀ c, ∀ y ∈ V, A c y = A' c y) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    curvatureForm A a x = curvatureForm A' a x := by
  rw [curvatureForm, curvatureForm, frameDeriv_congr_of_eqOn hU hV (a + 1) (h (a + 2)) hx,
    frameDeriv_congr_of_eqOn hU hV (a + 2) (h (a + 1)) hx, h a x hx, h (a + 1) x hx,
    h (a + 2) x hx]

/-- Over an open subset `V` of the sphere, the curvature of a connection `B` that is the image
`A^g` of a smooth connection `A` under a gauge transformation `g` is `g⁻¹ F_A g`. -/
theorem curvatureForm_eq_of_mem_gaugeGroup {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {A B : Form}
    (hA : ∀ c, SmoothOn (A c) V) (h : ∀ c, ∀ x ∈ V, B c x = gaugeTransform g A c x) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : x ∈ V) : curvatureForm B a x = star (g x) * curvatureForm A a x * g x := by
  have hsph : ∀ y ∈ V, ‖y‖ = 1 := fun y hy => by
    rw [hV] at hy
    exact mem_sphere_zero_iff_norm.1 hy.2
  have hfix : ∀ y ∈ V, ‖y‖⁻¹ • y = y := fun y hy => by rw [hsph y hy, inv_one, one_smul]
  have hgx : g x ≠ 0 := fun h0 => by
    have h1 := hg.2 x hx
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hinv : (g x)⁻¹ = star (g x) := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hg.2 x hx]
    simp
  have h1 := curvatureForm_gaugeTransform (A := fun c y => A c (‖y‖⁻¹ • y))
    (g := fun y => g (‖y‖⁻¹ • y)) (x := x)
    (fun c => ((hA c).contDiffAt_radial hU hV hx).differentiableAt (by simp))
    ((hg.1.contDiffAt_radial hU hV hx).of_le (WithTop.coe_le_coe.2 le_top))
    (by
      show g (‖x‖⁻¹ • x) ≠ 0
      rw [hfix x hx]
      exact hgx) a
  have h2 : curvatureForm (gaugeTransform (fun y => g (‖y‖⁻¹ • y)) fun c y => A c (‖y‖⁻¹ • y)) a x =
      curvatureForm B a x := by
    refine curvatureForm_congr_of_eqOn hU hV (fun c y hy => ?_) a hx
    rw [h c y hy]
    simp only [gaugeTransform, hfix y hy, frameDeriv_radial c g (hsph y hy)]
  have h3 : curvatureForm (fun c y => A c (‖y‖⁻¹ • y)) a x = curvatureForm A a x :=
    curvatureForm_congr_of_eqOn hU hV (fun c y hy => by rw [hfix y hy]) a hx
  rw [h2, h3] at h1
  rw [h1]
  show (g (‖x‖⁻¹ • x))⁻¹ * curvatureForm A a x * g (‖x‖⁻¹ • x) = _
  rw [hfix x hx, hinv]

/-- The real part of a conjugate: `Re(w* p w) = |w|² Re(p)`. -/
theorem re_star_mul_mul (w p : ℍ[ℝ]) : (star w * p * w).re = Quaternion.normSq w * p.re := by
  rw [Quaternion.normSq_def']
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- Conjugation moves across the inner product: `⟨p, w q w*⟩ = ⟨w* p w, q⟩`. -/
theorem inner_mul_mul_star (w p q : ℍ[ℝ]) : ⟪p, w * q * star w⟫ = ⟪star w * p * w, q⟫ := by
  rw [inner_eq_components, inner_eq_components]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- A function that is smooth on an open subset `V = U ∩ S³` of the sphere and vanishes outside
a closed subset of `V` is smooth on the sphere. -/
theorem SmoothOn.of_support_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) {K : Set ℍ[ℝ]} (hK : IsClosed K) (hKV : K ⊆ V)
    (h0 : ∀ x, x ∉ K → f x = 0) : SmoothOn f (sphere 0 1) := by
  subst hV
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h1 : ‖(0 : ℍ[ℝ])‖⁻¹ • (0 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 := hx
    rw [smul_zero, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hN := contDiffAt_inv_norm_smul hx0
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hxK : ‖x‖⁻¹ • x ∈ K
  · have hW : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ U ∩ sphere 0 1} ∈ nhds x := by
      filter_upwards [hN.continuousAt.preimage_mem_nhds (hU.mem_nhds (hKV hxK).1),
        isOpen_ne.mem_nhds hx0] with y hy hy0
      exact ⟨hy, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0)⟩
    exact (hf x (mem_of_mem_nhds hW)).contDiffAt hW
  · have hev : (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) =ᶠ[nhds x] fun _ => (0 : F) := by
      filter_upwards [hN.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hxK)] with y hy
      exact h0 _ hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A function that is smooth on the sphere is smooth on every subset of the sphere. -/
theorem SmoothOn.mono_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℍ[ℝ] → F}
    (hf : SmoothOn f (sphere 0 1)) {V : Set ℍ[ℝ]} (hV : V ⊆ sphere 0 1) : SmoothOn f V :=
  ContDiffOn.mono hf fun _ hy => hV hy

/-- The derivative of a gauge invariant function of connections transforms with the
connection: if the 2-form `ν` represents the derivative of a holonomy perturbation at `A`, and
`B` is the image `A^g` of `A` under a gauge transformation `g` over the open subset `V` of the
sphere, then `g⁻¹ ν g` represents the derivative at `B`. -/
theorem IsVariation.gaugeTransform {U V : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {G : Gram} {A₀ : Form} {f : Form → ℝ} (hf : IsHolonomyPerturbation V G A₀ f)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V)
    {A B ν : Form} (h : ∀ c, ∀ x ∈ V, B c x = SingularInstanton.gaugeTransform g A c x)
    (hν : IsVariation V f A ν) : IsVariation V f B fun c x => star (g x) * ν c x * g x := by
  have hVs : V ⊆ sphere 0 1 := by
    rw [hV]
    exact Set.inter_subset_right
  obtain ⟨hν1, hν2, hν3, hν4⟩ := hν
  refine ⟨fun c => ?_, fun c x => ?_, fun c x hx => ?_, fun b hb1 hb2 hb3 => ?_⟩
  · exact ContDiffOn.mul (ContDiffOn.mul (star_mem_gaugeGroup hg).1 (hν1 c)) hg.1
  · show (star (g x) * ν c x * g x).re = 0
    rw [re_star_mul_mul, hν2 c x, mul_zero]
  · show star (g x) * ν c x * g x = 0
    rw [hν3 c x hx, mul_zero, zero_mul]
  · obtain ⟨K, hKV, hK, hb0⟩ := hb3
    have hb' : ∀ c, SmoothOn (fun x => g x * b c x * star (g x)) (sphere 0 1) := fun c =>
      SmoothOn.of_support_subset hU hV
        (ContDiffOn.mul (ContDiffOn.mul hg.1 ((hb1 c).mono_sphere hVs)) (star_mem_gaugeGroup hg).1)
        hK.isClosed hKV fun x hx => by rw [hb0 c x hx, mul_zero, zero_mul]
    have h1 := hν4 (fun c x => g x * b c x * star (g x)) hb'
      (fun c x => by
        have h2 := re_star_mul_mul (star (g x)) (b c x)
        rw [star_star] at h2
        rw [h2, hb2 c x, mul_zero])
      ⟨K, hKV, hK, fun c x hx => by rw [hb0 c x hx, mul_zero, zero_mul]⟩
    have hint : (sphereIntegral fun x => ∑ c, ⟪ν c x, g x * b c x * star (g x)⟫) =
        sphereIntegral fun x => ∑ c, ⟪star (g x) * ν c x * g x, b c x⟫ :=
      congrArg sphereIntegral (funext fun x => Finset.sum_congr rfl fun c _ =>
        inner_mul_mul_star (g x) (ν c x) (b c x))
    rw [hint] at h1
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show f (B + s • b) = f (A + s • fun c x => g x * b c x * star (g x))
    rw [← hf.gaugeTransform_eq hU hV hg (A + s • fun c x => g x * b c x * star (g x))]
    refine IsHolonomyPerturbation.congr hf fun c x hx => ?_
    have hn := hg.2 x hx
    have hgx : g x ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hsg : star (g x) * g x = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]
      simp
    show B c x + s • b c x = (g x)⁻¹ * (A c x + s • (g x * b c x * star (g x))) * g x +
      (g x)⁻¹ * frameDeriv c g x
    rw [h c x hx]
    show (g x)⁻¹ * A c x * g x + (g x)⁻¹ * frameDeriv c g x + s • b c x = _
    have e : (g x)⁻¹ * (s • (g x * b c x * star (g x))) * g x = s • b c x := by
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      calc (g x)⁻¹ * (g x * b c x * star (g x)) * g x =
          (g x)⁻¹ * g x * b c x * (star (g x) * g x) := by noncomm_ring
        _ = b c x := by rw [inv_mul_cancel₀ hgx, hsg, one_mul, mul_one]
    rw [mul_add, add_mul, e]
    abel

end SingularInstanton
