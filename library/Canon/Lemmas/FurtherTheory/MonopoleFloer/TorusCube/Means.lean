/-
The linearised equation of the constant parts along paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Extended
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.SlowPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowPaths

/-!
# The means of extended variations

Along a path of constant data in the boundary of the blow-up the linearised equation with gauge
fixing does not mix the variations that are constant in space with those of mean zero.

## Main definitions

* `TorusCube.constantPath`: the paths of variations that are constant in space.
* `TorusCube.means`: the means of a path of variations.
* `TorusCube.constantHessian`: the extended Hessian on constant variations.
* `TorusCube.cubeOperator`: the linearised equation along a path of constant data.

## Main results

* `TorusCube.means_cubeOperator`: the equation of the means.
* `TorusCube.cubeOperator_add_constantPath`: the equation of the constant part.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot (slowPaths IsSmoothFunctionFamily)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The path of extended variations that are constant in space. -/
def constantPath : (ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) →ₗ[ℝ] ExtendedPath (FlatTorus 3) where
  toFun x t := (fun _ => (x t).1, (fun _ => (x t).2.1, fun _ => (x t).2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The values of a constant path. -/
theorem constantPath_apply (x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) (t : ℝ) :
    constantPath x t = (fun _ => (x t).1, (fun _ => (x t).2.1, fun _ => (x t).2.2)) := rfl

/-- The means of a path of extended variations. -/
def means (u : ExtendedPath (FlatTorus 3)) (t : ℝ) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] :=
  (∫ y, (u t).1 y ∂haar 3, ∫ y, (u t).2.1 y ∂haar 3, ∫ y, (u t).2.2 y ∂haar 3)

variable {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} {u : ExtendedPath (FlatTorus 3)}

/-- The means of a constant path. -/
theorem means_constantPath (x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) : means (constantPath x) = x := by
  funext t
  simp [means, constantPath_apply]

/-- Slow constant paths. -/
theorem constantPath_mem (hx : IsSlow x) : constantPath x ∈ slowPaths (FlatTorus 3) 0 := by
  have h1 (z : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) : |z.1| + ‖z.2.1‖ + ‖z.2.2‖ ≤ 3 * ‖z‖ := by
    have h1 := norm_fst_le z
    have h2 := norm_snd_le z
    have h3 := norm_fst_le z.2
    have h4 := norm_snd_le z.2
    rw [Real.norm_eq_abs] at h1
    linarith
  have h2 {C r t : ℝ} (h : ‖x t‖ ≤ C * r) : |(x t).1| + ‖(x t).2.1‖ + ‖(x t).2.2‖ ≤ 3 * C * r :=
    (h1 _).trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨contMDiff_family_of_contDiff (contDiff_fst.comp hx.contDiff),
    ⟨contMDiff_family_of_contDiff (contDiff_fst.comp (contDiff_snd.comp hx.contDiff)),
      contMDiff_family_of_contDiff (contDiff_snd.comp (contDiff_snd.comp hx.contDiff))⟩, ?_,
    fun η hη => ?_⟩
  · obtain ⟨δ, hδ, C, hC⟩ := hx.forward
    exact ⟨δ, hδ, 3 * C, fun t ht y => h2 (hC t ht)⟩
  · obtain ⟨C, hC⟩ := hx.backward η hη
    refine ⟨3 * C, fun t ht y => h2 ?_⟩
    simpa using hC (-t) (neg_nonneg.2 ht)

/-- The means of a slow path are slow. -/
theorem isSlow_means (hu : u ∈ slowPaths (FlatTorus 3) 0) : IsSlow (means u) := by
  obtain ⟨h1, ⟨h2, h3⟩, ⟨r, hr, C, hC⟩, h4⟩ := hu
  have hb {t K : ℝ} (h : ∀ y, |(u t).1 y| + ‖(u t).2.1 y‖ + ‖(u t).2.2 y‖ ≤ K) :
      ‖means u t‖ ≤ K := by
    have h5 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : FlatTorus 3 → V}
        (hf : ∀ y, ‖f y‖ ≤ K) : ‖∫ y, f y ∂haar 3‖ ≤ K :=
      (norm_integral_le_of_norm_le_const (.of_forall hf)).trans_eq (by simp)
    refine max_le (h5 fun y => ?_) (max_le (h5 fun y => ?_) (h5 fun y => ?_))
    · rw [Real.norm_eq_abs]
      linarith [h y, norm_nonneg ((u t).2.1 y), norm_nonneg ((u t).2.2 y)]
    · linarith [h y, abs_nonneg ((u t).1 y), norm_nonneg ((u t).2.2 y)]
    · linarith [h y, abs_nonneg ((u t).1 y), norm_nonneg ((u t).2.1 y)]
  refine ⟨(contDiff_integral_family h1).prodMk ((contDiff_integral_family h2).prodMk
    (contDiff_integral_family h3)), ⟨r, hr, C, fun t ht => hb (hC t ht)⟩, fun η hη => ?_⟩
  obtain ⟨C, hC⟩ := h4 η hη
  exact ⟨C, fun t ht => by simpa using hb (hC (-t) (neg_nonpos.2 ht))⟩

/-- The extended Hessian on variations that are constant in space, at the constant data `m`, `p` in
the boundary of the blow-up. -/
def constantHessian (ν : Fin 3 → ℝ) (β : ℝ) (m : Fin 3 → ℝ) (p : ℍ[ℝ])
    (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] :=
  (-⟪p * unitI, x.2.2⟫, fun k => 4 * m k * x.2.1 k,
    unitI * x.2.2 * unitI - ⟪p, unitI * p * unitI⟫ • x.2.2 -
      (2 * ⟪x.2.2, unitI * p * unitI⟫) • p +
        ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, x.2.2⟫) • p - x.1 • (p * unitI))

/-- The mean of the derivative of the drift. -/
theorem integral_formDriftDeriv {a b : FlatTorus 3 → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : ∫ y, formDriftDeriv a b y ∂haar 3 =
      fun k => 4 * (∫ y, a y ∂haar 3) k * (∫ y, b y ∂haar 3) k := by
  have i1 := integrable_of_continuous_torus (contMDiff_starCurvature_torus hb).continuous
  have i2 := integrable_of_continuous_torus hb.continuous
  have i3 : Integrable (fun y => b y - ∫ z, b z ∂haar 3) (haar 3) := i2.sub (integrable_const _)
  unfold formDriftDeriv
  rw [integral_add (i1.fun_add i3) (integrable_const _), integral_add i1 i3,
    integral_starCurvature_torus hb, integral_sub i2 (integrable_const _)]
  simp

/-- The extended Hessian of a smooth variation is continuous. -/
theorem continuous_extendedHessian {ν m : Fin 3 → ℝ} {β : ℝ} {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    {x : Extended (FlatTorus 3)} (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ x.1) (hx : IsSmoothField x.2) :
    let y := extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint m 0 p) x
    Continuous y.1 ∧ Continuous y.2.1 ∧ Continuous y.2.2 := by
  rw [extendedHessian_cubePoint hp hx]
  obtain ⟨hb, hΦ⟩ := hx
  have c1 (i j : Fin 3) :=
    (contMDiff_frameDeriv_torusFrame (contMDiff_pi_space.1 hb i) j).continuous
  have c2 (k : Fin 3) := (contMDiff_frameDeriv_torusFrame h1 k).continuous
  have c3 := (contMDiff_starCurvature_torus hb).continuous
  have c4 := hb.continuous
  have c5 := hΦ.continuous
  have c6 := (contMDiff_turnedDirac hΦ).continuous
  have c7 := h1.continuous
  have c8 : Continuous (formDriftDeriv (fun _ => m) x.2.1) :=
    (c3.add (c4.sub continuous_const)).add continuous_const
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

/-- **The mean of the extended Hessian** is that of the means. -/
theorem mean_extendedHessian {ν m : Fin 3 → ℝ} {β : ℝ} {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    {x : Extended (FlatTorus 3)} (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ x.1) (hx : IsSmoothField x.2) :
    means (fun _ => extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint m 0 p) x) 0 = constantHessian ν β m p (means (fun _ => x) 0) := by
  rw [extendedHessian_cubePoint hp hx]
  obtain ⟨hb, hΦ⟩ := hx
  have i1 (i : Fin 3) := integrable_of_continuous_torus
    (contMDiff_frameDeriv_torusFrame (contMDiff_pi_space.1 hb i) i).continuous
  have i2 (k : Fin 3) := integrable_of_continuous_torus
    ((contMDiff_frameDeriv_torusFrame h1 k).continuous.const_mul 2)
  have i3 := integrable_of_continuous_torus hΦ.continuous
  have i4 := integrable_of_continuous_torus h1.continuous
  have i5 := integrable_of_continuous_torus (contMDiff_turnedDirac hΦ).continuous
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ∫ y, (1 / 2) * (∑ i, frameDeriv torusFrame i (fun z => x.2.1 z i) y) -
      ⟪p * unitI, ∫ z, x.2.2 z ∂haar 3⟫ ∂haar 3 = -⟪p * unitI, ∫ z, x.2.2 z ∂haar 3⟫
    rw [integral_sub ((integrable_finsetSum _ fun i _ => i1 i).const_mul _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun i _ => i1 i,
      Finset.sum_eq_zero fun i _ => integral_frameDeriv_eq_zero (contMDiff_pi_space.1 hb i) i]
    simp
  · show ∫ y, formDriftDeriv (fun _ => m) x.2.1 y - (fun k => 2 * frameDeriv torusFrame k x.1 y)
      ∂haar 3 = fun k => 4 * m k * (∫ z, x.2.1 z ∂haar 3) k
    have i6 : Integrable (fun y k => 2 * frameDeriv torusFrame k x.1 y) (haar 3) :=
      Integrable.of_eval i2
    have i7 := integrable_of_continuous_torus
      (contMDiff_starCurvature_torus hb).continuous
    have i8 := integrable_of_continuous_torus hb.continuous
    have i9 : Integrable (formDriftDeriv (fun _ => m) x.2.1) (haar 3) :=
      (i7.fun_add (i8.sub' (integrable_const _))).fun_add (integrable_const _)
    have h2 : ∫ y, (fun k => 2 * frameDeriv torusFrame k x.1 y) ∂haar 3 = (0 : Fin 3 → ℝ) :=
      funext fun k => by
        rw [eval_integral i2, integral_const_mul, integral_frameDeriv_eq_zero h1, mul_zero]
        rfl
    rw [integral_sub i9 i6, integral_formDriftDeriv hb, h2, sub_zero]
    simp
  · show ∫ y, turnedDirac x.2.2 y - ⟪p, unitI * p * unitI⟫ • x.2.2 y -
      (2 * ⟪∫ z, x.2.2 z ∂haar 3, unitI * p * unitI⟫) • p +
        ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, ∫ z, x.2.2 z ∂haar 3⟫) • p -
          x.1 y • (p * unitI) ∂haar 3 = _
    rw [integral_sub ((((i5.sub' (i3.fun_smul _)).sub' (integrable_const _))).fun_add
      (integrable_const _)) (i4.smul_const _), integral_add ((i5.sub' (i3.fun_smul _)).sub'
        (integrable_const _)) (integrable_const _), integral_sub (i5.sub' (i3.fun_smul _))
          (integrable_const _), integral_sub i5 (i3.fun_smul _), integral_turnedDirac hΦ,
            integral_smul, integral_smul_const x.1 (p * unitI)]
    simp
    rfl

/-- A constant adds its own image to that of a variation. -/
theorem extendedHessian_add_const {ν m : Fin 3 → ℝ} {β : ℝ} {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    {x : Extended (FlatTorus 3)} (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ x.1) (hx : IsSmoothField x.2)
    (c : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (cubePoint m 0 p)
        (x + constantPath (fun _ => c) 0) =
      extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (cubePoint m 0 p) x + constantPath (fun _ => constantHessian ν β m p c) 0 := by
  have hx' : IsSmoothField (x + constantPath (fun _ => c) 0).2 :=
    ⟨hx.1.add contMDiff_const, hx.2.add contMDiff_const⟩
  rw [extendedHessian_cubePoint hp hx', extendedHessian_cubePoint hp hx]
  obtain ⟨hb, hΦ⟩ := hx
  have i3 := integrable_of_continuous_torus hΦ.continuous
  have i8 := integrable_of_continuous_torus hb.continuous
  have e1 : ∫ y, (x + constantPath (fun _ => c) 0).2.2 y ∂haar 3 =
      (∫ y, x.2.2 y ∂haar 3) + c.2.2 := by
    refine (integral_add i3 (integrable_const _)).trans ?_
    simp
  have e2 : ∫ y, (x + constantPath (fun _ => c) 0).2.1 y ∂haar 3 =
      (∫ y, x.2.1 y ∂haar 3) + c.2.1 := by
    refine (integral_add i8 (integrable_const _)).trans ?_
    simp
  have e3 {f : FlatTorus 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (i : Fin 3)
      (y : FlatTorus 3) :
      frameDeriv torusFrame i (fun z => f z + c) y = frameDeriv torusFrame i f y := by
    rw [frameDeriv_fun_add _ _ (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  rw [e1]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · show (1 / 2) * (∑ i, frameDeriv torusFrame i (fun z => x.2.1 z i + c.2.1 i) y) -
      ⟪p * unitI, (∫ z, x.2.2 z ∂haar 3) + c.2.2⟫ =
        (1 / 2) * (∑ i, frameDeriv torusFrame i (fun z => x.2.1 z i) y) -
          ⟪p * unitI, ∫ z, x.2.2 z ∂haar 3⟫ + -⟪p * unitI, c.2.2⟫
    rw [inner_add_right, Finset.sum_congr rfl fun i _ => e3 (contMDiff_pi_space.1 hb i) _ i y]
    ring
  · have e4 := congrFun (congrFun (starCurvature_torus_sub_const hb (-c.2.1)) y) k
    simp only [sub_neg_eq_add] at e4
    show starCurvature isLocalFrameOn_torus (torusFrame 0) (fun y => x.2.1 y + c.2.1) y k +
        ((x.2.1 y k + c.2.1 k) - (∫ z, (x + constantPath (fun _ => c) 0).2.1 z ∂haar 3) k) +
        4 * (∫ _ : FlatTorus 3, m ∂haar 3) k *
          (∫ z, (x + constantPath (fun _ => c) 0).2.1 z ∂haar 3) k -
        2 * frameDeriv torusFrame k (fun z => x.1 z + c.1) y =
      starCurvature isLocalFrameOn_torus (torusFrame 0) x.2.1 y k +
        (x.2.1 y k - (∫ z, x.2.1 z ∂haar 3) k) +
        4 * (∫ _ : FlatTorus 3, m ∂haar 3) k * (∫ z, x.2.1 z ∂haar 3) k -
          2 * frameDeriv torusFrame k x.1 y + 4 * m k * c.2.1 k
    rw [e2, e3 h1, e4, show ∫ _ : FlatTorus 3, m ∂haar 3 = m by simp, Pi.add_apply]
    ring
  · show turnedDirac (x.2.2 + fun _ => c.2.2) y - ⟪p, unitI * p * unitI⟫ • (x.2.2 y + c.2.2) -
      (2 * ⟪(∫ z, x.2.2 z ∂haar 3) + c.2.2, unitI * p * unitI⟫) • p +
        ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, (∫ z, x.2.2 z ∂haar 3) + c.2.2⟫) • p -
          (x.1 y + c.1) • (p * unitI) = _ + _
    rw [turnedDirac_add hΦ contMDiff_const, turnedDirac_const, inner_add_left, inner_add_right]
    simp only [constantPath_apply, constantHessian, Pi.add_apply]
    module

/-- The linearised equation with gauge fixing along the path of the constant data `m` and `p` in the
boundary of the blow-up. -/
def cubeOperator (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ) (p : ℝ → ℍ[ℝ]) :
    ExtendedPath (FlatTorus 3) → ExtendedPath (FlatTorus 3) :=
  pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (fun t => cubePoint (m t) 0 (p t)) fun _ => 0

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {p : ℝ → ℍ[ℝ]}

/-- The equation without the parameter of the deformation. -/
theorem cubeOperator_apply (u : ExtendedPath (FlatTorus 3)) (t : ℝ) :
    cubeOperator ν β m p u t = extendedTimeDeriv u t +
      extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (cubePoint (m t) 0 (p t)) (u t) := by
  simp [cubeOperator, pathOperator, deformedHessian]

variable (hp : ∀ t, ‖p t‖ = 1) (hu : u ∈ slowPaths (FlatTorus 3) 0)
include hp hu

/-- **The equation of the means.** -/
theorem means_cubeOperator (t : ℝ) : means (cubeOperator ν β m p u) t =
    deriv (means u) t + constantHessian ν β (m t) (p t) (means u t) := by
  have f1 : IsSmoothFunctionFamily fun t => (u t).1 := hu.1
  have f2 : IsSmoothFunctionFamily fun t => (u t).2.1 := hu.2.1.1
  have f3 : IsSmoothFunctionFamily fun t => (u t).2.2 := hu.2.1.2
  have hx : IsSmoothField (u t).2 := ⟨f2.contMDiff t, f3.contMDiff t⟩
  have hK := mean_extendedHessian (ν := ν) (m := m t) (β := β) (hp t) (f1.contMDiff t) hx
  obtain ⟨c1, c2, c3⟩ := continuous_extendedHessian (ν := ν) (m := m t) (β := β) (hp t)
    (f1.contMDiff t) hx
  have hd : deriv (means u) t = (∫ y, deriv (fun s => (u s).1 y) t ∂haar 3,
      ∫ y, deriv (fun s => (u s).2.1 y) t ∂haar 3, ∫ y, deriv (fun s => (u s).2.2 y) t ∂haar 3) :=
    ((hasDerivAt_integral_family f1 t).prodMk ((hasDerivAt_integral_family f2 t).prodMk
      (hasDerivAt_integral_family f3 t))).deriv
  have e1 : cubeOperator ν β m p u t = _ := cubeOperator_apply u t
  rw [hd, ← show means (fun _ => u t) 0 = means u t from rfl, ← hK]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ∫ y, (cubeOperator ν β m p u t).1 y ∂haar 3 = _
    rw [e1]
    exact integral_add (integrable_of_continuous_torus (f1.deriv.contMDiff t).continuous)
      (integrable_of_continuous_torus c1)
  · have e2 : (extendedTimeDeriv u t).2.1 = fun y => deriv (fun s => (u s).2.1 y) t :=
      funext fun y => funext fun k => (hasDerivAt_pi.1 (f2.differentiableAt y t).hasDerivAt k).deriv
    show ∫ y, (cubeOperator ν β m p u t).2.1 y ∂haar 3 = _
    rw [e1]
    show ∫ y, (extendedTimeDeriv u t).2.1 y + _ ∂haar 3 = _
    rw [e2]
    exact integral_add (integrable_of_continuous_torus (f2.deriv.contMDiff t).continuous)
      (integrable_of_continuous_torus c2)
  · show ∫ y, (cubeOperator ν β m p u t).2.2 y ∂haar 3 = _
    rw [e1]
    exact integral_add (integrable_of_continuous_torus (f3.deriv.contMDiff t).continuous)
      (integrable_of_continuous_torus c3)

/-- **Constant parts are solved apart.** -/
theorem cubeOperator_add_constantPath (hx : ContDiff ℝ ∞ x) :
    cubeOperator ν β m p (u + constantPath x) = cubeOperator ν β m p u +
      constantPath fun t => deriv x t + constantHessian ν β (m t) (p t) (x t) := by
  have f1 : IsSmoothFunctionFamily fun t => (u t).1 := hu.1
  have f2 : IsSmoothFunctionFamily fun t => (u t).2.1 := hu.2.1.1
  have f3 : IsSmoothFunctionFamily fun t => (u t).2.2 := hu.2.1.2
  funext t
  have hd : HasDerivAt x (deriv x t) t := (hx.differentiable (by simp) t).hasDerivAt
  have hd1 := hasFDerivAt_fst.comp_hasDerivAt t hd
  have hd2 := hasFDerivAt_snd.comp_hasDerivAt t hd
  have e1 : extendedTimeDeriv (u + constantPath x) t =
      extendedTimeDeriv u t + constantPath (fun t => deriv x t) t := by
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
      (funext fun y => ?_))
    · exact ((f1.differentiableAt y t).hasDerivAt.fun_add hd1).deriv
    · have h1 := hasDerivAt_pi.1 (f2.differentiableAt y t).hasDerivAt k
      exact (h1.differentiableAt.hasDerivAt.fun_add
        (hasDerivAt_pi.1 (hasFDerivAt_fst.comp_hasDerivAt t hd2) k)).deriv
    · exact ((f3.differentiableAt y t).hasDerivAt.fun_add
        (hasFDerivAt_snd.comp_hasDerivAt t hd2)).deriv
  have e2 := extendedHessian_add_const (ν := ν) (m := m t) (β := β) (hp t) (f1.contMDiff t)
    ⟨f2.contMDiff t, f3.contMDiff t⟩ (x t)
  rw [cubeOperator_apply, e1]
  show _ + extendedHessian _ _ _ _ (u t + constantPath (fun _ => x t) 0) = _
  rw [e2, Pi.add_apply, cubeOperator_apply, add_add_add_comm]
  rfl

omit hu in
/-- The equation of a constant path. -/
theorem cubeOperator_constantPath (hx : ContDiff ℝ ∞ x) : cubeOperator ν β m p (constantPath x) =
    constantPath fun t => deriv x t + constantHessian ν β (m t) (p t) (x t) := by
  have h0 : cubeOperator ν β m p 0 = 0 := by
    funext t
    have h : IsSmoothField (0 : MonopoleFloer.Field (FlatTorus 3)) :=
      ⟨contMDiff_const, contMDiff_const⟩
    rw [cubeOperator_apply, Pi.zero_apply, extendedHessian_cubePoint (hp t) h]
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
      (funext fun y => ?_))
    · simp [extendedTimeDeriv, frameDeriv_fun_const]
    · have h1 : frameDeriv (torusFrame (d := 3)) k (0 : FlatTorus 3 → ℝ) y = 0 :=
        frameDeriv_fun_const ..
      simp [extendedTimeDeriv, frameDeriv_fun_const, formDriftDeriv, starCurvature_torus, h1]
    · have h1 : turnedDirac 0 y = 0 :=
        (congrFun (turnedDirac_const 0) y).trans (by simp only [mul_zero, zero_mul])
      simp [extendedTimeDeriv, h1]
  have h := cubeOperator_add_constantPath (ν := ν) (β := β) (m := m) hp
    (Submodule.zero_mem (slowPaths (FlatTorus 3) 0)) hx
  rwa [zero_add, h0, zero_add] at h

end FurtherTheory.TorusCube
