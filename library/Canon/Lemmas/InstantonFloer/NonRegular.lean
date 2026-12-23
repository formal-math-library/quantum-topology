/-
A path of connections over the round 3-sphere that is not regular: the standard instanton run
backwards.
-/
import Canon.Lemmas.InstantonFloer.Divergence
import Canon.Lemmas.InstantonFloer.FlowLine

/-!
# A path that is not regular

On the round 3-sphere without perturbation, the linearised operator `d/dt + K_{A(t)}` of the
standard instanton `A(t) = φ(t) θ` annihilates the generator `m(t) θ` of the translations,
`m = φ'`.  For the instanton run backwards, `t ↦ A(-t)`, the same section spans the kernel of
the formal adjoint `-d/dt + K_{A(-t)}`, so it is orthogonal to the image of the linearised
operator: if `∂u/∂t + K_{A(-t)} u = m θ` then the function
`g(t) = m(t) ∫ ∑ₐ ⟨u_a(t), u_a⟩` over the sphere has the derivative `3 vol(S³) m(t)²`, which is
positive, while `g` tends to zero at both ends.  So the instanton run backwards is not a regular
path.

The pairing with `θ` is computed with the divergence theorem: for the connection `c θ` and a
smooth pair `u`, the integral of `∑ₐ ⟨(K_{cθ} u)_a, u_a⟩` is `4c - 2` times that of
`∑ₐ ⟨u_a, u_a⟩`.

## Main results

* `SingularInstanton.sphereIntegral_sum_inner_extendedHessian`: the pairing of the extended
  Hessian of `c θ` with `θ`.
* `SingularInstanton.hasDerivAt_sphereIntegral_sum_inner`: the derivative in the time of the
  pairing of a smooth decaying section with `θ`.
* `SingularInstanton.not_isRegularPath_standardInstanton_neg`: the standard instanton run
  backwards is not a regular path.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric MeasureTheory Polynomial Filter

noncomputable section

namespace SingularInstanton

/-! ### Integrals over the sphere -/

/-- The integral over the sphere only depends on the values of the function on the sphere. -/
theorem sphereIntegral_congr {F F' : ℍ[ℝ] → ℝ} (h : ∀ x : ℍ[ℝ], ‖x‖ = 1 → F x = F' x) :
    sphereIntegral F = sphereIntegral F' :=
  integral_congr_ae (Eventually.of_forall fun p =>
    h _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)))

/-- The volume of the 3-sphere is positive. -/
theorem sphereIntegral_one_pos : 0 < sphereIntegral fun _ => (1 : ℝ) := by
  obtain ⟨p, -⟩ := exists_toQuaternion_eq (x := 1) norm_one
  exact (continuous_const (y := (1 : ℝ))).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => zero_le_one) (x := p) one_ne_zero

/-- The integral over the sphere of a constant is the constant times the volume of the sphere. -/
theorem sphereIntegral_const (c : ℝ) :
    sphereIntegral (fun _ => c) = c * sphereIntegral fun _ => (1 : ℝ) := by
  simp [sphereIntegral, mul_comm]

/-- The integral over the sphere of a function that is bounded by `C` on the sphere is bounded by
`C` times the volume of the sphere. -/
theorem abs_sphereIntegral_le {F : ℍ[ℝ] → ℝ} {C : ℝ} (h : ∀ x : ℍ[ℝ], ‖x‖ = 1 → |F x| ≤ C) :
    |sphereIntegral F| ≤ C * sphereIntegral fun _ => (1 : ℝ) := by
  have h1 := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (f := fun p => F (toQuaternion p)) (C := C)
    (Eventually.of_forall fun p =>
      h _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)))
  have h2 : sphereIntegral (fun _ => (1 : ℝ)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere).real Set.univ := by
    simp [sphereIntegral]
  rw [h2]
  exact h1

/-! ### The pairing with the Maurer-Cartan form -/

/-- The pairing `∑ₐ ⟨b_a, u_a⟩` of three quaternions with the imaginary units, in components. -/
theorem sum_inner_imUnit (b : Fin 3 → ℍ[ℝ]) :
    ∑ a, ⟪b a, imUnit a⟫ = (b 0).imI + (b 1).imJ + (b 2).imK := by
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_three]
  simp only [inner_eq_components, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1,
    e1.2.2.2, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2]
  ring

/-- The pairing of three quaternions with the imaginary units is bounded by the sum of their
norms. -/
theorem abs_sum_inner_imUnit_le (b : Fin 3 → ℍ[ℝ]) : |∑ a, ⟪b a, imUnit a⟫| ≤ ∑ a, ‖b a‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h := abs_real_inner_le_norm (b a) (imUnit a)
  rwa [norm_imUnit, mul_one] at h

/-- The derivative along the frame of the inner product of a smooth function with a fixed
quaternion, at a point of the sphere. -/
theorem frameDeriv_inner_const {f : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f (sphere 0 1)) (v : ℍ[ℝ])
    (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a (fun y => ⟪f y, v⟫) x = ⟪frameDeriv a f x, v⟫ := by
  have h := hasDerivAt_comp_frameCurve_of_smoothOn hf a hx 0
  rw [frameCurve_zero] at h
  have h1 := (h.inner ℝ (hasDerivAt_const (0 : ℝ) v)).deriv
  rw [inner_zero_right, zero_add] at h1
  exact h1

/-- The inner product of a smooth function with a fixed quaternion is smooth. -/
theorem SmoothOn.inner_const {f : ℍ[ℝ] → ℍ[ℝ]} {V : Set ℍ[ℝ]} (hf : SmoothOn f V) (v : ℍ[ℝ]) :
    SmoothOn (fun y => ⟪f y, v⟫) V :=
  ContDiffOn.inner ℝ hf contDiffOn_const

/-- The pairing with `θ` of the 1-form of the extended Hessian of the connection `c θ` on a
pair `(γ, b)`, in terms of the derivatives `p`, `q` of `b` and `r` of `γ` along the frame. -/
theorem sum_inner_hessian_aux (c : ℝ) (p q r b : Fin 3 → ℍ[ℝ]) (γ : ℍ[ℝ]) :
    ∑ a, ⟪p a - q a - (2 : ℝ) • b a + ⁅c • imUnit (a + 1), b (a + 2)⁆ -
        ⁅c • imUnit (a + 2), b (a + 1)⁆ - (r a + ⁅c • imUnit a, γ⁆), imUnit a⟫ =
      ∑ a, (⟪p a, imUnit a⟫ - ⟪q a, imUnit a⟫ - ⟪r a, imUnit a⟫) +
        (4 * c - 2) * ∑ a, ⟪b a, imUnit a⟫ := by
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have i01 : (0 : Fin 3) + 1 = 1 := rfl
  have i02 : (0 : Fin 3) + 2 = 2 := rfl
  have i11 : (1 : Fin 3) + 1 = 2 := rfl
  have i12 : (1 : Fin 3) + 2 = 0 := rfl
  have i21 : (2 : Fin 3) + 1 = 0 := rfl
  have i22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, i01, i02, i11, i12, i21, i22, inner_eq_components,
    Ring.lie_def, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2, e2.1, e2.2.1, e2.2.2.1,
    e2.2.2.2, smul_eq_mul]
  ring

/-- The divergence terms of the pairing with `θ` of the extended Hessian on a pair. -/
def hessianDivergence (u : Pair) (x : ℍ[ℝ]) : ℝ :=
  ∑ a : Fin 3, (frameDeriv (a + 1) (fun y => ⟪u.2 (a + 2) y, imUnit a⟫) x -
    frameDeriv (a + 2) (fun y => ⟪u.2 (a + 1) y, imUnit a⟫) x -
    frameDeriv a (fun y => ⟪u.1 y, imUnit a⟫) x)

/-- At a point of the sphere, the pairing with `θ` of the 1-form of the extended Hessian of the
connection `c θ` on a smooth pair `(γ, b)` is `4c - 2` times the pairing of `b` with `θ`, up to
derivatives along the frame. -/
theorem sum_inner_extendedHessian (c : ℝ) {u : Pair} (h1 : SmoothOn u.1 (sphere 0 1))
    (h2 : ∀ a, SmoothOn (u.2 a) (sphere 0 1)) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∑ a, ⟪(extendedHessian 1 (fun a _ => c • imUnit a) u).2 a x, imUnit a⟫ =
      hessianDivergence u x + (4 * c - 2) * ∑ a, ⟪u.2 a x, imUnit a⟫ := by
  have h := sum_inner_hessian_aux c (fun a => frameDeriv (a + 1) (u.2 (a + 2)) x)
    (fun a => frameDeriv (a + 2) (u.2 (a + 1)) x) (fun a => frameDeriv a u.1 x)
    (fun a => u.2 a x) (u.1 x)
  simp only [hessianDivergence, frameDeriv_inner_const (h2 _) _ _ hx,
    frameDeriv_inner_const h1 _ _ hx]
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [extendedHessian, starTwo_one, covCurl, covDeriv]

/-- The divergence terms are continuous on the sphere and their integral vanishes. -/
theorem sphereIntegral_hessianDivergence {u : Pair} (h1 : SmoothOn u.1 (sphere 0 1))
    (h2 : ∀ a, SmoothOn (u.2 a) (sphere 0 1)) :
    ContinuousOn (hessianDivergence u) (sphere 0 1) ∧ sphereIntegral (hessianDivergence u) = 0 := by
  have hc1 : ∀ a b d : Fin 3, ContinuousOn (frameDeriv a fun y => ⟪u.2 b y, imUnit d⟫)
      (sphere 0 1) := fun a b d => continuousOn_frameDeriv ((h2 b).inner_const _) a
  have hc2 : ∀ a d : Fin 3, ContinuousOn (frameDeriv a fun y => ⟪u.1 y, imUnit d⟫)
      (sphere 0 1) := fun a d => continuousOn_frameDeriv (h1.inner_const _) a
  have hi1 := fun a b d => integrable_comp_toQuaternion (hc1 a b d)
  have hi2 := fun a d => integrable_comp_toQuaternion (hc2 a d)
  have hz1 : ∀ a b d : Fin 3, sphereIntegral (frameDeriv a fun y => ⟪u.2 b y, imUnit d⟫) = 0 :=
    fun a b d => sphereIntegral_frameDeriv ((h2 b).inner_const _) a
  have hz2 : ∀ a d : Fin 3, sphereIntegral (frameDeriv a fun y => ⟪u.1 y, imUnit d⟫) = 0 :=
    fun a d => sphereIntegral_frameDeriv (h1.inner_const _) a
  refine ⟨continuousOn_finsetSum _ fun a _ => ((hc1 _ _ _).sub (hc1 _ _ _)).sub (hc2 _ _), ?_⟩
  simp only [sphereIntegral] at hz1 hz2 ⊢
  simp only [hessianDivergence]
  have hi12 : ∀ a : Fin 3, Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      frameDeriv (a + 1) (fun y => ⟪u.2 (a + 2) y, imUnit a⟫) (toQuaternion p) -
        frameDeriv (a + 2) (fun y => ⟪u.2 (a + 1) y, imUnit a⟫) (toQuaternion p))
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := fun a =>
    (hi1 _ _ _).sub (hi1 _ _ _)
  have hi123 : ∀ a : Fin 3, Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      frameDeriv (a + 1) (fun y => ⟪u.2 (a + 2) y, imUnit a⟫) (toQuaternion p) -
        frameDeriv (a + 2) (fun y => ⟪u.2 (a + 1) y, imUnit a⟫) (toQuaternion p) -
        frameDeriv a (fun y => ⟪u.1 y, imUnit a⟫) (toQuaternion p))
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := fun a =>
    (hi12 a).sub (hi2 _ _)
  rw [integral_finsetSum _ fun a _ => hi123 a]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_sub (hi12 a) (hi2 _ _), integral_sub (hi1 _ _ _) (hi1 _ _ _), hz1, hz1, hz2]
  norm_num

/-- The pairing of a smooth 1-form with `θ` is continuous on the sphere. -/
theorem continuousOn_sum_inner {b : Form} (h2 : ∀ a, SmoothOn (b a) (sphere 0 1)) :
    ContinuousOn (fun x => ∑ a, ⟪b a x, imUnit a⟫) (sphere 0 1) :=
  continuousOn_finsetSum _ fun a _ => ((h2 a).inner_const _).continuousOn subset_rfl

/-- The integral over the sphere of the pairing with `θ` of the 1-form of the extended Hessian
of the connection `c θ` on a smooth pair `(γ, b)` is `4c - 2` times the integral of the pairing
of `b` with `θ`; the pairing is integrable. -/
theorem sphereIntegral_sum_inner_extendedHessian (c : ℝ) {u : Pair}
    (h1 : SmoothOn u.1 (sphere 0 1)) (h2 : ∀ a, SmoothOn (u.2 a) (sphere 0 1)) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ∑ a, ⟪(extendedHessian 1 (fun a _ => c • imUnit a) u).2 a (toQuaternion p), imUnit a⟫)
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere ∧
      sphereIntegral (fun x =>
          ∑ a, ⟪(extendedHessian 1 (fun a _ => c • imUnit a) u).2 a x, imUnit a⟫) =
        (4 * c - 2) * sphereIntegral fun x => ∑ a, ⟪u.2 a x, imUnit a⟫ := by
  obtain ⟨hD, hD0⟩ := sphereIntegral_hessianDivergence h1 h2
  have hS := continuousOn_sum_inner h2
  have hiD := integrable_comp_toQuaternion hD
  have hiS := integrable_comp_toQuaternion hS
  have hpt : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∑ a, ⟪(extendedHessian 1 (fun a _ => c • imUnit a) u).2 a (toQuaternion p), imUnit a⟫ =
        hessianDivergence u (toQuaternion p) +
          (4 * c - 2) * ∑ a, ⟪u.2 a (toQuaternion p), imUnit a⟫ := fun p =>
    sum_inner_extendedHessian c h1 h2 (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p))
  refine ⟨(hiD.add (hiS.const_mul (4 * c - 2))).congr (Eventually.of_forall fun p => (hpt p).symm),
    ?_⟩
  simp only [sphereIntegral] at hD0 ⊢
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hiD (hiS.const_mul _), hD0,
    zero_add, integral_const_mul]

/-! ### Smooth decaying sections over the sphere -/

section Sections

variable {G : Gram} {A₀ : Form} {u : PairPath}

/-- The set of the pairs of a time and a non-zero quaternion is open. -/
theorem isOpen_cylinder_cone :
    IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} := by
  have h : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} = {p | p.2 ≠ 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    constructor
    · intro h h0
      rw [h0, smul_zero, norm_zero] at h
      exact zero_ne_one h
    · exact norm_inv_norm_smul
  rw [h]
  exact isOpen_ne_fun continuous_snd continuous_const

/-- The 1-form of a smooth decaying section over the sphere is smooth on the sphere at every
time. -/
theorem smoothOn_snd_of_mem_sections (hu : u ∈ sections (sphere 0 1) G A₀) (t : ℝ) (a : Fin 3) :
    SmoothOn ((u t).2 a) (sphere 0 1) :=
  (hu.2.1 a).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx

/-- The function of a smooth decaying section over the sphere is smooth on the sphere at every
time. -/
theorem smoothOn_fst_of_mem_sections (hu : u ∈ sections (sphere 0 1) G A₀) (t : ℝ) :
    SmoothOn (u t).1 (sphere 0 1) :=
  hu.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx

/-- At a point of the sphere, the 1-form of a smooth decaying section is differentiable in the
time. -/
theorem hasDerivAt_snd_of_mem_sections (hu : u ∈ sections (sphere 0 1) G A₀) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (t : ℝ) :
    HasDerivAt (fun s => (u s).2 a x) ((timeDeriv u t).2 a x) t := by
  have hmem : (t, x) ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} := by
    show ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1
    rw [hx, inv_one, one_smul]
    exact mem_sphere_zero_iff_norm.2 hx
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2)) (t, x) :=
    ((hu.2.1 a).contDiffAt (isOpen_cylinder_cone.mem_nhds hmem)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, x)) t :=
    (differentiableAt_id.prodMk (differentiableAt_const x))
  have h3 := (h1.comp t h2).hasDerivAt
  have h4 : ((fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2)) ∘ fun s : ℝ => (s, x)) =
      fun s => (u s).2 a x := by
    funext s
    simp only [Function.comp_apply, hx, inv_one, one_smul]
  rw [h4] at h3
  exact h3

/-- The time derivative of the 1-form of a smooth decaying section is continuous on the
sphere. -/
theorem continuousOn_timeDeriv_snd_of_mem_sections (hu : u ∈ sections (sphere 0 1) G A₀) (t : ℝ)
    (a : Fin 3) : ContinuousOn ((timeDeriv u t).2 a) (sphere 0 1) := by
  have hd : ContinuousOn (fderiv ℝ fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2))
      {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} :=
    (hu.2.1 a).continuousOn_fderiv_of_isOpen isOpen_cylinder_cone (by simp)
  have hmaps : Set.MapsTo (fun x : ℍ[ℝ] => (t, x)) (sphere (0 : ℍ[ℝ]) 1)
      {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} := fun x hx => by
    show ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1
    rwa [mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]
  have hc : ContinuousOn (fun x : ℍ[ℝ] =>
      fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2)) (t, x) ((1 : ℝ), (0 : ℍ[ℝ])))
      (sphere 0 1) :=
    (hd.comp (continuous_const.prodMk continuous_id).continuousOn hmaps).clm_apply
      continuousOn_const
  refine hc.congr fun x hx => ?_
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2)) (t, x) :=
    ((hu.2.1 a).contDiffAt (isOpen_cylinder_cone.mem_nhds (hmaps hx))).differentiableAt (by simp)
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℍ[ℝ])) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h3 := h1.hasFDerivAt.comp_hasDerivAt t h2
  have h4 : ((fun p : ℝ × ℍ[ℝ] => (u p.1).2 a (‖p.2‖⁻¹ • p.2)) ∘ fun s : ℝ => (s, x)) =
      fun s => (u s).2 a x := by
    funext s
    simp only [Function.comp_apply, hx1, inv_one, one_smul]
  rw [h4] at h3
  exact h3.deriv

/-- The pairing with `θ` of a smooth decaying section over the round sphere has an integral
that is differentiable in the time, with derivative the integral of the pairing of the time
derivative; that pairing is integrable. -/
theorem hasDerivAt_sphereIntegral_sum_inner (hu : u ∈ sections (sphere 0 1) 1 A₀) (t : ℝ) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ∑ a, ⟪(timeDeriv u t).2 a (toQuaternion p), imUnit a⟫)
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere ∧
      HasDerivAt (fun s => sphereIntegral fun x => ∑ a, ⟪(u s).2 a x, imUnit a⟫)
        (sphereIntegral fun x => ∑ a, ⟪(timeDeriv u t).2 a x, imUnit a⟫) t := by
  obtain ⟨δ, hδ, hexp⟩ := hu.2.2.2
  obtain ⟨C, hC⟩ := hexp 1 0
  have hbound : ∀ (s : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 →
      |∑ a, ⟪(timeDeriv u s).2 a x, imUnit a⟫| ≤ 3 * |C| := fun s x hx => by
    have h1 := hC s trivial x (mem_sphere_zero_iff_norm.2 hx)
    simp only [Function.iterate_zero, Function.iterate_one, id_eq] at h1
    have h2 : C * Real.exp (-δ * |s|) ≤ |C| := by
      have h3 : Real.exp (-δ * |s|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
      calc C * Real.exp (-δ * |s|) ≤ |C| * Real.exp (-δ * |s|) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
        _ = |C| := mul_one _
    refine (abs_sum_inner_imUnit_le _).trans ?_
    have h4 : ∀ a : Fin 3, ‖(timeDeriv u s).2 a x‖ ≤ |C| := fun a =>
      (norm_snd_le_pairNorm_one (timeDeriv u s) a x).trans (h1.trans h2)
    calc ∑ a : Fin 3, ‖(timeDeriv u s).2 a x‖ ≤ ∑ _a : Fin 3, |C| :=
          Finset.sum_le_sum fun a _ => h4 a
      _ = 3 * |C| := by simp
  have hcs : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion p :=
    continuous_toQuaternion.comp continuous_subtype_val
  have hcont : ∀ s : ℝ, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ∑ a, ⟪(u s).2 a (toQuaternion p), imUnit a⟫ := fun s =>
    (continuousOn_sum_inner fun a => smoothOn_snd_of_mem_sections hu s a).comp_continuous hcs
      toQuaternion_mem_sphere
  have hcont' : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ∑ a, ⟪(timeDeriv u t).2 a (toQuaternion p), imUnit a⟫ :=
    (continuousOn_finsetSum _ fun a _ =>
      (continuousOn_timeDeriv_snd_of_mem_sections hu t a).inner continuousOn_const).comp_continuous
        hcs toQuaternion_mem_sphere
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (F := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ∑ a, ⟪(u s).2 a (toQuaternion p), imUnit a⟫)
    (F' := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ∑ a, ⟪(timeDeriv u s).2 a (toQuaternion p), imUnit a⟫)
    (x₀ := t) (bound := fun _ => 3 * |C|) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    ((hcont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcont'.aestronglyMeasurable
    (Eventually.of_forall fun p s _ =>
      hbound s _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)))
    (integrable_const _)
    (Eventually.of_forall fun p s _ => HasDerivAt.fun_sum fun a _ =>
      by
        have h := (hasDerivAt_snd_of_mem_sections hu a
          (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)) s).inner ℝ
          (hasDerivAt_const s (imUnit a))
        simpa using h)

/-- The integral over the sphere of the pairing with `θ` of a smooth decaying section over the
round sphere is bounded. -/
theorem exists_abs_sphereIntegral_sum_inner_le (hu : u ∈ sections (sphere 0 1) 1 A₀) :
    ∃ K : ℝ, ∀ t, |sphereIntegral fun x => ∑ a, ⟪(u t).2 a x, imUnit a⟫| ≤ K := by
  obtain ⟨δ, hδ, hexp⟩ := hu.2.2.2
  obtain ⟨C, hC⟩ := hexp 0 0
  refine ⟨3 * |C| * sphereIntegral fun _ => (1 : ℝ), fun t => abs_sphereIntegral_le fun x hx => ?_⟩
  have h1 := hC t trivial x (mem_sphere_zero_iff_norm.2 hx)
  simp only [Function.iterate_zero, id_eq] at h1
  have h2 : C * Real.exp (-δ * |t|) ≤ |C| := by
    have h3 : Real.exp (-δ * |t|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    calc C * Real.exp (-δ * |t|) ≤ |C| * Real.exp (-δ * |t|) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
      _ = |C| := mul_one _
  refine (abs_sum_inner_imUnit_le _).trans ?_
  calc ∑ a : Fin 3, ‖(u t).2 a x‖ ≤ ∑ _a : Fin 3, |C| :=
        Finset.sum_le_sum fun a _ => (norm_snd_le_pairNorm_one (u t) a x).trans (h1.trans h2)
    _ = 3 * |C| := by simp

end Sections

/-! ### The instanton run backwards -/

/-- The standard instanton run backwards is not a regular path over the round sphere without
perturbation: the generator `m θ` of the translations of the instanton is not in the image of
the linearised operator `d/dt + K_{A(-t)}`.  If `u` were a smooth decaying section with that
image, the function `m(t) ∫ ∑ₐ ⟨u_a(t), u_a⟩` would have the positive derivative
`3 vol(S³) m(t)²` and tend to zero at both ends. -/
theorem not_isRegularPath_standardInstanton_neg :
    ¬ IsRegularPath (sphere 0 1) 1 0 (fun _ => 0) fun t => standardInstanton (-t) := by
  intro hreg
  obtain ⟨u, hu, hDu⟩ := hreg translationMode translationMode_mem_sections
  set m : ℝ → ℝ := fun t => (sigmoidStep X).eval (Real.sigmoid (2 * t)) with hm
  set M : ℝ → ℝ := fun t => sphereIntegral fun x => ∑ a, ⟪(u t).2 a x, imUnit a⟫ with hM
  have hvol : 0 < sphereIntegral fun _ => (1 : ℝ) := sphereIntegral_one_pos
  -- the values of `m` and of its derivative
  have hmval : ∀ t, m t = 2 * Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) := fun t => by
    simp [hm, sigmoidStep]
  have hmpos : ∀ t, 0 < m t := fun t => by
    rw [hmval]
    have h1 := Real.sigmoid_pos (2 * t)
    have h2 := Real.sigmoid_lt_one (2 * t)
    have h3 : 0 < 1 - Real.sigmoid (2 * t) := by linarith
    positivity
  have hmderiv : ∀ t, HasDerivAt m ((2 - 4 * Real.sigmoid (2 * t)) * m t) t := fun t => by
    have h1 := hasDerivAt_eval_sigmoid (sigmoidStep X) t
    have h2 : (sigmoidStep (sigmoidStep X)).eval (Real.sigmoid (2 * t)) =
        (2 - 4 * Real.sigmoid (2 * t)) * m t := by
      simp [hm, sigmoidStep]
      ring
    rw [h2] at h1
    exact h1
  -- the equation on the sphere
  have heq : ∀ (t : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 → ∀ a,
      (timeDeriv u t).2 a x +
        (extendedHessian 1 (fun a _ => Real.sigmoid (2 * -t) • imUnit a) (u t)).2 a x =
          m t • imUnit a := by
    intro t x hx a
    have h1 := congrFun hDu t
    rw [translationMode_eq, linearizedOperator, perturbedHessian_zero_sphere] at h1
    have h2 := (restrict_sphere_apply
      (timeDeriv u t + extendedHessian 1 (standardInstanton (-t)) (u t)) x hx).2 a
    have h3 := (restrict_sphere_apply (thetaPair (m t)) x hx).2 a
    rw [h1] at h2
    exact h2.symm.trans h3
  -- the derivative of the pairing of `u` with `θ`
  have hMderiv : ∀ t, HasDerivAt M
      (3 * m t * (sphereIntegral fun _ => (1 : ℝ)) - (2 - 4 * Real.sigmoid (2 * t)) * M t) t := by
    intro t
    obtain ⟨hi1, hd⟩ := hasDerivAt_sphereIntegral_sum_inner hu t
    obtain ⟨hi2, hK⟩ := sphereIntegral_sum_inner_extendedHessian (Real.sigmoid (2 * -t))
      (smoothOn_fst_of_mem_sections hu t) (fun a => smoothOn_snd_of_mem_sections hu t a)
    have hsum : (sphereIntegral fun x => ∑ a, ⟪(timeDeriv u t).2 a x, imUnit a⟫) +
        (sphereIntegral fun x => ∑ a,
          ⟪(extendedHessian 1 (fun a _ => Real.sigmoid (2 * -t) • imUnit a) (u t)).2 a x,
            imUnit a⟫) = 3 * m t * sphereIntegral fun _ => (1 : ℝ) := by
      rw [← sphereIntegral_const]
      simp only [sphereIntegral]
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hx := mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
      show (∑ a, ⟪(timeDeriv u t).2 a (toQuaternion p), imUnit a⟫) +
        (∑ a, ⟪(extendedHessian 1 (fun a _ => Real.sigmoid (2 * -t) • imUnit a) (u t)).2 a
          (toQuaternion p), imUnit a⟫) = 3 * m t
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ a : Fin 3, ⟪(timeDeriv u t).2 a (toQuaternion p), imUnit a⟫ +
          ⟪(extendedHessian 1 (fun a _ => Real.sigmoid (2 * -t) • imUnit a) (u t)).2 a
            (toQuaternion p), imUnit a⟫ = m t := fun a => by
        rw [← inner_add_left, heq t _ hx a, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_imUnit]
        norm_num
      simp only [h1]
      simp
    have hσ : Real.sigmoid (2 * -t) = 1 - Real.sigmoid (2 * t) := by
      rw [mul_neg, Real.sigmoid_neg]
    have hval : (sphereIntegral fun x => ∑ a, ⟪(timeDeriv u t).2 a x, imUnit a⟫) =
        3 * m t * (sphereIntegral fun _ => (1 : ℝ)) - (2 - 4 * Real.sigmoid (2 * t)) * M t := by
      have h2 : (4 * Real.sigmoid (2 * -t) - 2) = 2 - 4 * Real.sigmoid (2 * t) := by
        rw [hσ]
        ring
      rw [h2] at hK
      linarith
    rw [← hval]
    exact hd
  -- the function `m M` is strictly increasing
  have hgderiv : ∀ t, HasDerivAt (fun s => m s * M s)
      (3 * (sphereIntegral fun _ => (1 : ℝ)) * m t ^ 2) t := fun t => by
    have h := (hmderiv t).mul (hMderiv t)
    have h2 : (2 - 4 * Real.sigmoid (2 * t)) * m t * M t +
        m t * (3 * m t * (sphereIntegral fun _ => (1 : ℝ)) -
          (2 - 4 * Real.sigmoid (2 * t)) * M t) =
        3 * (sphereIntegral fun _ => (1 : ℝ)) * m t ^ 2 := by ring
    rw [h2] at h
    exact h
  have hmono : StrictMono fun s => m s * M s := strictMono_of_deriv_pos fun t => by
    rw [(hgderiv t).deriv]
    have := hmpos t
    positivity
  -- but it tends to zero at both ends
  obtain ⟨K, hK⟩ := exists_abs_sphereIntegral_sum_inner_le hu
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hbd : ∀ t, ‖m t * M t‖ ≤ |m t| * K := fun t => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK t) (abs_nonneg _)
  have hcont : Continuous fun s : ℝ => (sigmoidStep X).eval s := (sigmoidStep X).continuous
  have htop : Tendsto (fun s => m s * M s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.sigmoid (2 * t)) atTop (𝓝 1) :=
      Real.tendsto_sigmoid_atTop.comp (tendsto_id.const_mul_atTop two_pos)
    have h2 : Tendsto m atTop (𝓝 ((sigmoidStep X).eval 1)) := (hcont.tendsto 1).comp h1
    have h3 : (sigmoidStep X).eval (1 : ℝ) = 0 := by simp [sigmoidStep]
    rw [h3] at h2
    have h4 := h2.abs.mul_const K
    rw [abs_zero, zero_mul] at h4
    exact squeeze_zero_norm hbd h4
  have hbot : Tendsto (fun s => m s * M s) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.sigmoid (2 * t)) atBot (𝓝 0) :=
      Real.tendsto_sigmoid_atBot.comp (tendsto_id.const_mul_atBot two_pos)
    have h2 : Tendsto m atBot (𝓝 ((sigmoidStep X).eval 0)) := (hcont.tendsto 0).comp h1
    have h3 : (sigmoidStep X).eval (0 : ℝ) = 0 := by simp [sigmoidStep]
    rw [h3] at h2
    have h4 := h2.abs.mul_const K
    rw [abs_zero, zero_mul] at h4
    exact squeeze_zero_norm hbd h4
  have h1 : m 0 * M 0 < m 1 * M 1 := hmono zero_lt_one
  have h2 : m 1 * M 1 ≤ 0 := hmono.monotone.ge_of_tendsto htop 1
  have h3 : 0 ≤ m 0 * M 0 := hmono.monotone.le_of_tendsto hbot 0
  linarith

/-! ### The constant path at the trivial connection -/

/-- The pair `(r i, 0)` of the constant function `r i` and the zero 1-form: a parallel section
of the adjoint bundle for the trivial connection. -/
def constPair (r : ℝ) : Pair := (fun _ => r • imUnit 0, 0)

/-- The time derivative of the path `(g(t) i, 0)` is `(g'(t) i, 0)`. -/
theorem timeDeriv_constPair {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) :
    timeDeriv (fun s => constPair (g s)) t = constPair g' := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact (h.smul_const (imUnit 0)).deriv
  · show deriv (fun _ : ℝ => (0 : ℍ[ℝ])) t = 0
    exact deriv_const _ _

/-- The iterated time derivatives of the path `(P(φ(t)) i, 0)`, for `φ(t) = σ(2t)`, are given by
the iterates of `sigmoidStep` on `P`. -/
theorem iterate_timeDeriv_constPair (P : ℝ[X]) (j : ℕ) :
    timeDeriv^[j] (fun s => constPair (P.eval (Real.sigmoid (2 * s)))) =
      fun s => constPair ((sigmoidStep^[j] P).eval (Real.sigmoid (2 * s))) := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext t
    exact timeDeriv_constPair (hasDerivAt_eval_sigmoid P t)

/-- The extended Hessian of the trivial connection for the round metric annihilates the pairs
`(r i, 0)`. -/
theorem extendedHessian_one_zero_constPair (r : ℝ) : extendedHessian 1 0 (constPair r) = 0 := by
  have h0 : ∀ a : Fin 3, ∀ x : ℍ[ℝ], frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := fun a x =>
    frameDeriv_const a (0 : ℍ[ℝ]) x
  refine Prod.ext ?_ ?_
  · funext x
    simp [extendedHessian, constPair, starOne_one, covDiv, h0, Ring.lie_def]
  · funext a x
    simp [extendedHessian, constPair, starTwo_one, covCurl, covDeriv, h0, frameDeriv_const,
      Ring.lie_def]

/-- The pointwise norm of `(r i, 0)` for the round metric is `|r|`. -/
theorem pairNorm_one_constPair (r : ℝ) (x : ℍ[ℝ]) : pairNorm 1 (constPair r) x = |r| := by
  simp [pairNorm, constPair, norm_smul, norm_imUnit, Real.sqrt_sq_eq_abs]

/-- The pairs `(P(φ(t)) i, 0)` are exponentially small on the whole line when the polynomial
`P` is divisible by `X` and by `1 - X`. -/
theorem isExpSmall_constPair_univ (V : Set ℍ[ℝ]) {P : ℝ[X]} (h0 : X ∣ P) (h1 : (1 - X) ∣ P) :
    IsExpSmall V 1 0 Set.univ fun t => constPair (P.eval (Real.sigmoid (2 * t))) := by
  refine ⟨2, by norm_num, fun j l => ?_⟩
  obtain ⟨C, hC⟩ := exists_abs_eval_sigmoid_le_of_X_dvd (X_dvd_iterate_sigmoidStep h0 j)
  obtain ⟨C', hC'⟩ :=
    exists_abs_eval_sigmoid_le_of_one_sub_X_dvd (one_sub_X_dvd_iterate_sigmoidStep h1 j)
  refine ⟨max C C', fun t _ x _ => ?_⟩
  have h2 : |(sigmoidStep^[j] P).eval (Real.sigmoid (2 * t))| ≤
      max C C' * Real.exp (-2 * |t|) := by
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, show -2 * -t = 2 * t by ring]
      exact (hC (2 * t)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [abs_of_nonneg ht, show -2 * t = -(2 * t) by ring]
      exact (hC' (2 * t)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [iterate_timeDeriv_constPair]
  rcases l with _ | l
  · rw [Function.iterate_zero, id_eq, pairNorm_one_constPair]
    exact h2
  · rw [Function.iterate_succ_apply, extendedHessian_one_zero_constPair,
      Function.iterate_fixed (extendedHessian_zero 1 0), pairNorm_zero]
    exact (abs_nonneg _).trans h2

/-- The paths `t ↦ (P(φ(t)) i, 0)`, cut off outside the sphere, are smooth decaying sections
over the cylinder `ℝ × S³` when the polynomial `P` is divisible by `X` and by `1 - X`. -/
theorem restrict_constPair_mem_sections {P : ℝ[X]} (h0 : X ∣ P) (h1 : (1 - X) ∣ P) :
    (fun t => restrict (sphere 0 1) (constPair (P.eval (Real.sigmoid (2 * t))))) ∈
      sections (sphere 0 1) 1 0 := by
  have hsnd : ∀ (r : ℝ) (a : Fin 3), (restrict (sphere 0 1) (constPair r)).2 a = 0 := fun r a => by
    funext x
    simp [restrict, constPair]
  refine ⟨?_, fun a => ?_, fun t x => ⟨?_, fun hx => ?_, fun a => ⟨?_, fun _ => ?_⟩⟩,
    (isExpSmall_constPair_univ _ h0 h1).restrict_sphere⟩
  · have hP : ContDiff ℝ ∞ fun y : ℝ => P.eval y := by
      simpa using P.contDiff_aeval (𝕜 := ℝ) ∞
    have h : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => P.eval (Real.sigmoid (2 * p.1)) • imUnit 0 :=
      (hP.comp ((contDiff_sigmoid.of_le le_top).comp
        (contDiff_const.mul contDiff_fst))).smul contDiff_const
    refine h.contDiffOn.congr fun p hp => ?_
    exact Set.indicator_of_mem (show ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1 from hp) _
  · refine contDiffOn_const (c := (0 : ℍ[ℝ])) |>.congr fun p _ => ?_
    exact congrFun (hsnd _ a) _
  · show ((sphere (0 : ℍ[ℝ]) 1).indicator
      (fun _ => P.eval (Real.sigmoid (2 * t)) • imUnit 0) x).re = 0
    by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
    · rw [Set.indicator_of_mem hx, Quaternion.re_smul, re_imUnit, smul_zero]
    · rw [Set.indicator_of_notMem hx, Quaternion.re_zero]
  · exact Set.indicator_of_notMem hx _
  · rw [hsnd]
    rfl
  · rw [hsnd]
    rfl

section Sections

variable {G : Gram} {A₀ : Form} {u : PairPath}

/-- For the round metric, the function of a pair is bounded by the pointwise norm of the
pair. -/
theorem norm_fst_le_pairNorm_one (u : Pair) (x : ℍ[ℝ]) : ‖u.1 x‖ ≤ pairNorm 1 u x := by
  have h : pairNorm 1 u x = Real.sqrt (‖u.1 x‖ ^ 2 + ∑ b, ‖u.2 b x‖ ^ 2) := by
    simp only [pairNorm, Pi.one_apply, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, real_inner_self_eq_norm_sq]
  rw [h]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : 0 ≤ ∑ b, ‖u.2 b x‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  linarith

/-- At a point of the sphere, the function of a smooth decaying section is differentiable in
the time. -/
theorem hasDerivAt_fst_of_mem_sections (hu : u ∈ sections (sphere 0 1) G A₀) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) (t : ℝ) : HasDerivAt (fun s => (u s).1 x) ((timeDeriv u t).1 x) t := by
  have hmem : (t, x) ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} := by
    show ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1
    rw [hx, inv_one, one_smul]
    exact mem_sphere_zero_iff_norm.2 hx
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2)) (t, x) :=
    (hu.1.contDiffAt (isOpen_cylinder_cone.mem_nhds hmem)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, x)) t :=
    (differentiableAt_id.prodMk (differentiableAt_const x))
  have h3 := (h1.comp t h2).hasDerivAt
  have h4 : ((fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2)) ∘ fun s : ℝ => (s, x)) =
      fun s => (u s).1 x := by
    funext s
    simp only [Function.comp_apply, hx, inv_one, one_smul]
  rw [h4] at h3
  exact h3

/-- The time derivative of the function of a smooth decaying section is continuous on the
sphere. -/
theorem continuousOn_timeDeriv_fst_of_mem_sections (hu : u ∈ sections (sphere 0 1) G A₀)
    (t : ℝ) : ContinuousOn (timeDeriv u t).1 (sphere 0 1) := by
  have hd : ContinuousOn (fderiv ℝ fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2))
      {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} :=
    hu.1.continuousOn_fderiv_of_isOpen isOpen_cylinder_cone (by simp)
  have hmaps : Set.MapsTo (fun x : ℍ[ℝ] => (t, x)) (sphere (0 : ℍ[ℝ]) 1)
      {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1} := fun x hx => by
    show ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1
    rwa [mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]
  have hc : ContinuousOn (fun x : ℍ[ℝ] =>
      fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2)) (t, x) ((1 : ℝ), (0 : ℍ[ℝ])))
      (sphere 0 1) :=
    (hd.comp (continuous_const.prodMk continuous_id).continuousOn hmaps).clm_apply
      continuousOn_const
  refine hc.congr fun x hx => ?_
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2)) (t, x) :=
    (hu.1.contDiffAt (isOpen_cylinder_cone.mem_nhds (hmaps hx))).differentiableAt (by simp)
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℍ[ℝ])) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h3 := h1.hasFDerivAt.comp_hasDerivAt t h2
  have h4 : ((fun p : ℝ × ℍ[ℝ] => (u p.1).1 (‖p.2‖⁻¹ • p.2)) ∘ fun s : ℝ => (s, x)) =
      fun s => (u s).1 x := by
    funext s
    simp only [Function.comp_apply, hx1, inv_one, one_smul]
  rw [h4] at h3
  exact h3.deriv

/-- The pairing with a fixed quaternion of the function of a smooth decaying section over the
round sphere has an integral that is differentiable in the time, with derivative the integral
of the pairing of the time derivative; that pairing is integrable. -/
theorem hasDerivAt_sphereIntegral_inner_fst (hu : u ∈ sections (sphere 0 1) 1 A₀) (v : ℍ[ℝ])
    (t : ℝ) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ⟪(timeDeriv u t).1 (toQuaternion p), v⟫)
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere ∧
      HasDerivAt (fun s => sphereIntegral fun x => ⟪(u s).1 x, v⟫)
        (sphereIntegral fun x => ⟪(timeDeriv u t).1 x, v⟫) t := by
  obtain ⟨δ, hδ, hexp⟩ := hu.2.2.2
  obtain ⟨C, hC⟩ := hexp 1 0
  have hbound : ∀ (s : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 →
      |⟪(timeDeriv u s).1 x, v⟫| ≤ |C| * ‖v‖ := fun s x hx => by
    have h1 := hC s trivial x (mem_sphere_zero_iff_norm.2 hx)
    simp only [Function.iterate_zero, Function.iterate_one, id_eq] at h1
    have h2 : C * Real.exp (-δ * |s|) ≤ |C| := by
      have h3 : Real.exp (-δ * |s|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
      calc C * Real.exp (-δ * |s|) ≤ |C| * Real.exp (-δ * |s|) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
        _ = |C| := mul_one _
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_fst_le_pairNorm_one (timeDeriv u s) x).trans (h1.trans h2)) (norm_nonneg v))
  have hcs : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion p :=
    continuous_toQuaternion.comp continuous_subtype_val
  have hcont : ∀ s : ℝ, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⟪(u s).1 (toQuaternion p), v⟫ := fun s =>
    (((smoothOn_fst_of_mem_sections hu s).inner_const v).continuousOn subset_rfl).comp_continuous
      hcs toQuaternion_mem_sphere
  have hcont' : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ⟪(timeDeriv u t).1 (toQuaternion p), v⟫ :=
    ((continuousOn_timeDeriv_fst_of_mem_sections hu t).inner continuousOn_const).comp_continuous
      hcs toQuaternion_mem_sphere
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (F := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ⟪(u s).1 (toQuaternion p), v⟫)
    (F' := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      ⟪(timeDeriv u s).1 (toQuaternion p), v⟫)
    (x₀ := t) (bound := fun _ => |C| * ‖v‖) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    ((hcont t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hcont'.aestronglyMeasurable
    (Eventually.of_forall fun p s _ =>
      hbound s _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)))
    (integrable_const _)
    (Eventually.of_forall fun p s _ => by
      have h := (hasDerivAt_fst_of_mem_sections hu
        (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)) s).inner ℝ
        (hasDerivAt_const s v)
      simpa using h)

/-- The integral over the sphere of the pairing with a fixed quaternion of the function of a
smooth decaying section over the round sphere tends to zero at both ends. -/
theorem tendsto_sphereIntegral_inner_fst (hu : u ∈ sections (sphere 0 1) 1 A₀) (v : ℍ[ℝ]) :
    Tendsto (fun t => sphereIntegral fun x => ⟪(u t).1 x, v⟫) atTop (𝓝 0) ∧
      Tendsto (fun t => sphereIntegral fun x => ⟪(u t).1 x, v⟫) atBot (𝓝 0) := by
  obtain ⟨δ, hδ, hexp⟩ := hu.2.2.2
  obtain ⟨C, hC⟩ := hexp 0 0
  have hbd : ∀ t : ℝ, ‖sphereIntegral fun x => ⟪(u t).1 x, v⟫‖ ≤
      C * Real.exp (-δ * |t|) * ‖v‖ * sphereIntegral fun _ => (1 : ℝ) := fun t => by
    rw [Real.norm_eq_abs]
    refine abs_sphereIntegral_le fun x hx => ?_
    have h1 := hC t trivial x (mem_sphere_zero_iff_norm.2 hx)
    simp only [Function.iterate_zero, id_eq] at h1
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_fst_le_pairNorm_one (u t) x).trans h1) (norm_nonneg v))
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop →
      Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|) * ‖v‖ * sphereIntegral fun _ => (1 : ℝ)) l
        (𝓝 0) := fun l hl => by
    have h2 : Tendsto (fun t : ℝ => -δ * |t|) l atBot :=
      hl.const_mul_atTop_of_neg (neg_neg_of_pos hδ)
    have h3 := (((Real.tendsto_exp_atBot.comp h2).const_mul C).mul_const ‖v‖).mul_const
      (sphereIntegral fun _ => (1 : ℝ))
    simpa using h3
  exact ⟨squeeze_zero_norm hbd (hlim _ tendsto_abs_atTop_atTop),
    squeeze_zero_norm hbd (hlim _ tendsto_abs_atBot_atTop)⟩

end Sections

/-- The constant path at the trivial connection is not a regular path over the round sphere
without perturbation, although it is a trajectory between critical points: the section
`m(t) i` of the adjoint bundle, parallel for the trivial connection at every time, is not in
the image of the linearised operator `d/dt + K_0`.  If `u = (γ, b)` were a smooth decaying
section with that image, the integral of `⟨γ(t), i⟩` over the sphere would have the positive
derivative `vol(S³) m(t)`, by the divergence theorem, and tend to zero at both ends. -/
theorem not_isRegularPath_const_zero :
    ¬ IsRegularPath (sphere 0 1) 1 0 (fun _ => 0) fun _ => 0 := by
  intro hreg
  have hw : (fun t => restrict (sphere 0 1)
      (constPair ((sigmoidStep X).eval (Real.sigmoid (2 * t))))) ∈ sections (sphere 0 1) 1 0 :=
    restrict_constPair_mem_sections (Dvd.intro_left _ rfl |>.mul_right _ |>.mul_right _)
      ((Dvd.intro_left _ rfl).mul_right _)
  obtain ⟨u, hu, hDu⟩ := hreg _ hw
  set m : ℝ → ℝ := fun t => (sigmoidStep X).eval (Real.sigmoid (2 * t)) with hm
  set c : ℝ → ℝ := fun t => sphereIntegral fun x => ⟪(u t).1 x, imUnit 0⟫ with hc
  have hvol : 0 < sphereIntegral fun _ => (1 : ℝ) := sphereIntegral_one_pos
  have hmpos : ∀ t, 0 < m t := fun t => by
    have h0 : m t = 2 * Real.sigmoid (2 * t) * (1 - Real.sigmoid (2 * t)) := by
      simp [hm, sigmoidStep]
    rw [h0]
    have h1 := Real.sigmoid_pos (2 * t)
    have h2 := Real.sigmoid_lt_one (2 * t)
    have h3 : 0 < 1 - Real.sigmoid (2 * t) := by linarith
    positivity
  -- the equation on the sphere
  have heq : ∀ (t : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 →
      (timeDeriv u t).1 x + ∑ a, frameDeriv a ((u t).2 a) x = m t • imUnit 0 := by
    intro t x hx
    have h1 := congrFun hDu t
    rw [linearizedOperator, perturbedHessian_zero_sphere] at h1
    have h2 := (restrict_sphere_apply (timeDeriv u t + extendedHessian 1 0 (u t)) x hx).1
    have h3 := (restrict_sphere_apply (constPair (m t)) x hx).1
    rw [h1] at h2
    have h4 : (extendedHessian 1 0 (u t)).1 x = ∑ a, frameDeriv a ((u t).2 a) x := by
      simp [extendedHessian, starOne_one, covDiv, Ring.lie_def]
    rw [← h4]
    exact h2.symm.trans h3
  -- the derivative of the pairing of `u` with the parallel section `i`
  have hcderiv : ∀ t, HasDerivAt c (m t * sphereIntegral fun _ => (1 : ℝ)) t := by
    intro t
    obtain ⟨hi1, hd⟩ := hasDerivAt_sphereIntegral_inner_fst hu (imUnit 0) t
    have hsm : ∀ a, SmoothOn (fun y => ⟪(u t).2 a y, imUnit 0⟫) (sphere 0 1) := fun a =>
      (smoothOn_snd_of_mem_sections hu t a).inner_const _
    have hi2 : ∀ a : Fin 3, Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p))
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := fun a =>
      integrable_comp_toQuaternion (continuousOn_frameDeriv (hsm a) a)
    have hz : ∀ a : Fin 3, ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0 := fun a =>
      sphereIntegral_frameDeriv (hsm a) a
    have hval : (sphereIntegral fun x => ⟪(timeDeriv u t).1 x, imUnit 0⟫) =
        m t * sphereIntegral fun _ => (1 : ℝ) := by
      have h5 : (sphereIntegral fun x => ⟪(timeDeriv u t).1 x, imUnit 0⟫) +
          ∑ a : Fin 3, ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
          m t * sphereIntegral fun _ => (1 : ℝ) := by
        rw [← sphereIntegral_const, ← integral_finsetSum _ fun a _ => hi2 a]
        simp only [sphereIntegral]
        rw [← integral_add hi1 (integrable_finsetSum _ fun a _ => hi2 a)]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        have hx := mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
        show ⟪(timeDeriv u t).1 (toQuaternion p), imUnit 0⟫ +
          ∑ a, frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p) = m t
        have h6 : ∀ a : Fin 3,
            frameDeriv a (fun y => ⟪(u t).2 a y, imUnit 0⟫) (toQuaternion p) =
              ⟪frameDeriv a ((u t).2 a) (toQuaternion p), imUnit 0⟫ := fun a =>
          frameDeriv_inner_const (smoothOn_snd_of_mem_sections hu t a) _ a hx
        simp only [h6]
        rw [← sum_inner, ← inner_add_left, heq t _ hx, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_imUnit]
        norm_num
      rw [Finset.sum_eq_zero fun a _ => hz a, add_zero] at h5
      exact h5
    rw [← hval]
    exact hd
  have hmono : StrictMono c := strictMono_of_deriv_pos fun t => by
    rw [(hcderiv t).deriv]
    exact mul_pos (hmpos t) hvol
  obtain ⟨htop, hbot⟩ := tendsto_sphereIntegral_inner_fst hu (imUnit 0)
  have h1 : c 0 < c 1 := hmono zero_lt_one
  have h2 : c 1 ≤ 0 := hmono.monotone.ge_of_tendsto htop 1
  have h3 : 0 ≤ c 0 := hmono.monotone.le_of_tendsto hbot 0
  linarith

end SingularInstanton
