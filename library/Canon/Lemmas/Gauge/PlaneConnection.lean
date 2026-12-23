/-
Explicit `SU(2)`-connections on the plane and on the flat torus, and their parallel sections.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Manifold.FlatTorus

/-!
# Explicit connections on the plane and on the flat torus

The `SU(2)`-connection `(x i + x² j) dy` on the plane, where `i` and `j` are two matrices of
`su(2)` that do not commute (`Gauge.planeConnection`).  The only function `f` with values in
`su(2)` and `df = f A - A f` is zero, so the cohomology of degree zero of its covariant derivative
complex vanishes (`Gauge.subsingleton_twistedCohomology_zero_planeConnection`).

On the flat torus `ℝᵈ / ℤᵈ` a connection is given by a smooth periodic map on `ℝᵈ`
(`Gauge.Connection.ofPeriodic`), and its parallel sections are read on `ℝᵈ`
(`Gauge.Connection.fderiv_comp_proj_of_mem_parallelFunctions`).  For the connection `θ J dx₀`
with `sin θ ≠ 0` the parallel sections take their values in the line spanned by `J`
(`Gauge.Connection.exists_smul_of_mem_parallelFunctions_torus`); for the connection
`(cos (2π x₁) J + sin (2π x₁) K) dx₂` on the torus of dimension three the only parallel section
is zero (`Gauge.Connection.eq_zero_of_mem_parallelFunctions_torus`).
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open SU2Rep Manifold

/-- A differentiable function on the plane whose derivative vanishes in the first direction
everywhere, and in the second direction along the axis `x = 0`, is constant. -/
theorem eq_of_fderiv_apply_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (h1 : ∀ p, fderiv ℝ f p (1, 0) = 0)
    (h2 : ∀ y : ℝ, fderiv ℝ f (0, y) (0, 1) = 0) (p : ℝ × ℝ) : f p = f (0, 0) := by
  have hx : ∀ x y : ℝ, f (x, y) = f (0, y) := by
    intro x y
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (t, y)) (fderiv ℝ f (t, y) (1, 0)) t := fun t =>
      (hf (t, y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv, h1]) x 0
  have hy : ∀ y : ℝ, f (0, y) = f (0, 0) := by
    intro y
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (0, t)) (fderiv ℝ f (0, t) (0, 1)) t := fun t =>
      (hf (0, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv, h2]) y 0
  rw [← Prod.mk.eta (p := p), hx, hy]

/-- The `SU(2)`-connection `(x i + x² j) dy` on the plane, where `i` and `j` are the matrices of
`su(2)` with coordinates `(1, 0, 0)` and `(0, 1, 0)`. -/
def planeConnection :
    Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofContDiff
    (fun p : ℝ × ℝ => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (p.1 • su2Mat 1 0 0 + (p.1 * p.1) • su2Mat 0 1 0))
    (contDiff_const.smulRight (by fun_prop))
    (fun p v => by
      rw [lieAlgebra_specialUnitaryGroup_two]
      exact su2.smul_mem _ (su2.add_mem (su2.smul_mem _ (su2Mat_mem 1 0 0))
        (su2.smul_mem _ (su2Mat_mem 0 1 0))))

/-- The value of the connection form `(x i + x² j) dy` at the point `p` on the vector `v`. -/
theorem planeConnection_apply (p v : ℝ × ℝ) :
    planeConnection p ![v] = v.2 • (p.1 • su2Mat 1 0 0 + (p.1 * p.1) • su2Mat 0 1 0) :=
  rfl

/-- The cohomology of degree zero of the connection `(x i + x² j) dy` on the plane vanishes. -/
theorem subsingleton_twistedCohomology_zero_planeConnection :
    Subsingleton (planeConnection.twistedCohomology 0) := by
  rw [Connection.subsingleton_twistedCohomology_zero_iff_function]
  intro f hf hmem hd
  have hmem' : ∀ x, f x ∈ su2 := fun x => by
    have := hmem x
    rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
  have hdiff : Differentiable ℝ f := fun p =>
    mdifferentiableAt_iff_differentiableAt.mp ((hf p).mdifferentiableAt (by simp))
  have hd' : ∀ p v : ℝ × ℝ, fderiv ℝ f p v =
      f p * (v.2 • (p.1 • su2Mat 1 0 0 + (p.1 * p.1) • su2Mat 0 1 0)) -
        (v.2 • (p.1 • su2Mat 1 0 0 + (p.1 * p.1) • su2Mat 0 1 0)) * f p := by
    intro p v
    have h := hd p v
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hconst : ∀ p, f p = f (0, 0) := by
    refine eq_of_fderiv_apply_eq_zero hdiff (fun p => ?_) (fun y => ?_)
    · rw [hd']
      simp
    · rw [hd']
      simp
  have hzero : ∀ p, fderiv ℝ f p = 0 := by
    intro p
    have hfc : f = fun _ => f (0, 0) := funext hconst
    rw [hfc]
    exact (hasFDerivAt_const (f (0, 0)) p).fderiv
  have e1 := hd' (1, 0) (0, 1)
  have e2 := hd' (-1, 0) (0, 1)
  rw [hzero, hconst] at e1 e2
  simp only [zero_apply, one_smul, mul_one, neg_smul, mul_neg, neg_neg] at e1 e2
  have e3 : (f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) +
      (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0)) = 0 := by
    rw [e1]
    noncomm_ring
  have e4 : -(f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) +
      (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0)) = 0 := by
    rw [e2]
    noncomm_ring
  have hX : f (0, 0) * su2Mat 1 0 0 = su2Mat 1 0 0 * f (0, 0) := by
    have h2 : (2 : ℝ) • (f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) = 0 := by
      rw [two_smul]
      calc _ = ((f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) +
            (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0))) -
          (-(f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) +
            (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0))) := by abel
        _ = 0 := by rw [e3, e4, sub_zero]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hY : f (0, 0) * su2Mat 0 1 0 = su2Mat 0 1 0 * f (0, 0) := by
    have h2 : (2 : ℝ) • (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0)) = 0 := by
      rw [two_smul]
      calc _ = ((f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) +
            (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0))) +
          (-(f (0, 0) * su2Mat 1 0 0 - su2Mat 1 0 0 * f (0, 0)) +
            (f (0, 0) * su2Mat 0 1 0 - su2Mat 0 1 0 * f (0, 0))) := by abel
        _ = 0 := by rw [e3, e4, add_zero]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  intro p
  rw [hconst p]
  exact eq_zero_of_mem_su2_of_commute (hmem' _) hX hY

/-! ### Connections on the flat torus -/

section Torus

variable {d : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A connection on the trivial bundle over the flat torus `ℝᵈ / ℤᵈ`, given by a smooth periodic
map `a` from `ℝᵈ` to the linear maps from `ℝᵈ` to `𝔸` all of whose values lie in the Lie algebra
of `G`: at the image of `z` the connection form sends a vector `v` to `a z v`. -/
def Connection.ofPeriodic (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸)
    (ha : ContDiff ℝ ∞ a)
    (hper : ∀ z z' : EuclideanSpace ℝ (Fin d), FlatTorus.proj z = FlatTorus.proj z' → a z = a z')
    (hG : ∀ z v, a z v ∈ lieAlgebra G) : Connection (𝓡 d) (FlatTorus d) G where
  toFun q := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1)
    (a (FlatTorus.lift q))
  smooth' := (FlatTorus.isSmoothForm_iff _).mpr (by
    have h : FlatTorus.pullback (fun q : FlatTorus d =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1)
          (a (FlatTorus.lift q))) = fun z =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1)
          (a z) := by
      funext z
      change ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) 𝔸 (0 : Fin 1)
        (a (FlatTorus.lift (FlatTorus.proj z))) = _
      rw [hper _ _ (FlatTorus.proj_lift (FlatTorus.proj z))]
    rw [h]
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin d)) (F := 𝔸) (0 : Fin 1)).contDiff.comp ha)
  mem_lieAlgebra' := fun q v => hG _ (v 0)

/-- The value of the connection form of `Gauge.Connection.ofPeriodic` at the image of `z`. -/
theorem Connection.ofPeriodic_apply
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] 𝔸) (ha : ContDiff ℝ ∞ a)
    (hper : ∀ z z' : EuclideanSpace ℝ (Fin d), FlatTorus.proj z = FlatTorus.proj z' → a z = a z')
    (hG : ∀ z v, a z v ∈ lieAlgebra G) (z v : EuclideanSpace ℝ (Fin d)) :
    Connection.ofPeriodic a ha hper hG (FlatTorus.proj z) ![v] = a z v := by
  change a (FlatTorus.lift (FlatTorus.proj z)) v = a z v
  rw [hper _ _ (FlatTorus.proj_lift (FlatTorus.proj z))]

/-- A parallel section `f` for a connection `A` on the flat torus, read on `ℝᵈ`: the composite
of `f` with the covering projection is smooth, and its derivative in the direction `v` is
`f A(v) - A(v) f`. -/
theorem Connection.fderiv_comp_proj_of_mem_parallelFunctions
    (A : Connection (𝓡 d) (FlatTorus d) G) {f : FlatTorus d → 𝔸} (hf : f ∈ A.parallelFunctions) :
    ContDiff ℝ ∞ (f ∘ FlatTorus.proj) ∧ ∀ z v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (f ∘ FlatTorus.proj) z v =
        f (FlatTorus.proj z) * A (FlatTorus.proj z) ![v] -
          A (FlatTorus.proj z) ![v] * f (FlatTorus.proj z) := by
  obtain ⟨hsm, -, hd⟩ := (A.mem_parallelFunctions_iff f).mp hf
  refine ⟨contMDiff_iff_contDiff.mp (hsm.comp (FlatTorus.contMDiff_proj ∞)), fun z v => ?_⟩
  have h1 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, 𝔸) f (FlatTorus.proj z) :=
    (hsm _).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 d) (𝓡 d)
      (FlatTorus.proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) z :=
    (FlatTorus.contMDiff_proj 1 z).mdifferentiableAt one_ne_zero
  have h3 := mfderiv_comp z h1 h2
  rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h3
  rw [h3]
  exact hd (FlatTorus.proj z) v

/-- On the flat torus, for the `SU(2)`-connection `θ J dx₀` with `sin θ ≠ 0`, where `J` is the
matrix of `su(2)` with coordinates `(1, 0, 0)`, every parallel section takes its values in the
line spanned by `J`: the holonomy `exp (θ J)` along the first circle is not central, and a
parallel section commutes with it. -/
theorem Connection.exists_smul_of_mem_parallelFunctions_torus {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (A : Connection (𝓡 (d + 1)) (FlatTorus (d + 1)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus (d + 1)) (v : EuclideanSpace ℝ (Fin (d + 1))),
      A q ![v] = v 0 • (θ • su2Mat 1 0 0))
    {f : FlatTorus (d + 1) → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ A.parallelFunctions)
    (q : FlatTorus (d + 1)) : ∃ a : ℝ, f q = a • su2Mat 1 0 0 := by
  obtain ⟨hF, hdF⟩ := A.fderiv_comp_proj_of_mem_parallelFunctions hf
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  have hmem : f (FlatTorus.proj z) ∈ su2 := by
    have := ((A.mem_parallelFunctions_iff f).mp hf).2.1 (FlatTorus.proj z)
    rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
  set F : EuclideanSpace ℝ (Fin (d + 1)) → Matrix (Fin 2) (Fin 2) ℂ := f ∘ FlatTorus.proj with hFdef
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1 with he₀
  set L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (1 : Fin 2)) with hL
  have hLapp : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, L X = X 0 1 := fun X => rfl
  have he0 : e₀ 0 = 1 := by simp [he₀]
  have key : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
      (Y * (θ • su2Mat 1 0 0) - (θ • su2Mat 1 0 0) * Y) 0 1 =
        -(2 * (θ : ℂ) * Complex.I) * Y 0 1 := by
    intro Y
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [su2Mat]
    ring
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (z + t • e₀) 0 1)
      (-(2 * (θ : ℂ) * Complex.I) * F (z + t • e₀) 0 1) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => F (z + t • e₀)) (fderiv ℝ F (z + t • e₀) e₀) t := by
      have := ((hF.differentiable (by simp)) (z + t • e₀)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id' t).smul_const e₀).const_add z)
      rw [one_smul] at this
      exact this
    have h2 := L.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : L (fderiv ℝ F (z + t • e₀) e₀) = -(2 * (θ : ℂ) * Complex.I) * F (z + t • e₀) 0 1 := by
      rw [hdF, hA, hLapp, he0, one_smul]
      exact key _
    rw [h3] at h2
    exact h2
  have hh : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (z + t • e₀) 0 1 *
      Complex.exp (2 * (θ : ℂ) * Complex.I * (t : ℂ))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (2 * (θ : ℂ) * Complex.I * (t : ℂ)))
        (Complex.exp (2 * (θ : ℂ) * Complex.I * (t : ℂ)) * (2 * (θ : ℂ) * Complex.I)) t := by
      have h0 : HasDerivAt (fun t : ℝ => 2 * (θ : ℂ) * Complex.I * (t : ℂ))
          (2 * (θ : ℂ) * Complex.I) t := by
        have := ((hasDerivAt_id t).ofReal_comp).const_mul (2 * (θ : ℂ) * Complex.I)
        simpa using this
      exact h0.cexp
    have h2 := (hg t).mul h1
    have h3 : -(2 * (θ : ℂ) * Complex.I) * F (z + t • e₀) 0 1 *
        Complex.exp (2 * (θ : ℂ) * Complex.I * (t : ℂ)) + F (z + t • e₀) 0 1 *
        (Complex.exp (2 * (θ : ℂ) * Complex.I * (t : ℂ)) * (2 * (θ : ℂ) * Complex.I)) = 0 := by
      ring
    rw [h3] at h2
    exact h2
  have hconst := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 1 0
  have hper : F (z + (1 : ℝ) • e₀) = F (z + (0 : ℝ) • e₀) := by
    rw [one_smul, zero_smul, add_zero, hFdef, Function.comp_apply, Function.comp_apply, he₀,
      FlatTorus.proj_add_single_one]
  rw [hper] at hconst
  simp only [zero_smul, add_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at hconst
  have hexp : Complex.exp (2 * (θ : ℂ) * Complex.I) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hθn : θ = n * Real.pi := by
      have h2 : (2 * Complex.I) * (θ : ℂ) = (2 * Complex.I) * ((n * Real.pi : ℝ) : ℂ) := by
        push_cast
        linear_combination hn
      exact_mod_cast mul_left_cancel₀ (by simp) h2
    exact hθ (by rw [hθn, Real.sin_int_mul_pi])
  have h01 : F z 0 1 = 0 := by
    have h3 : F z 0 1 * (Complex.exp (2 * (θ : ℂ) * Complex.I) - 1) = 0 := by
      rw [mul_sub, mul_one, hconst, sub_self]
    exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hexp)
  obtain ⟨a, b, c, habc⟩ := mem_su2_iff_exists.mp hmem
  change F z = su2Mat a b c at habc
  rw [habc] at h01
  have hbc : b = 0 ∧ c = 0 := by
    have h4 : ((b : ℂ) + (c : ℂ) * Complex.I) = 0 := by simpa [su2Mat] using h01
    have hre := congrArg Complex.re h4
    have him := congrArg Complex.im h4
    simp at hre him
    exact ⟨hre, him⟩
  refine ⟨a, ?_⟩
  change F z = a • su2Mat 1 0 0
  rw [habc, hbc.1, hbc.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- On the flat torus there is a connection with form `X dx₀`, for every `X` in the Lie algebra. -/
theorem exists_connection_torus_const {X : 𝔸} (hX : X ∈ lieAlgebra G) (d : ℕ) :
    ∃ A : Connection (𝓡 (d + 1)) (FlatTorus (d + 1)) G,
      ∀ (q : FlatTorus (d + 1)) (v : EuclideanSpace ℝ (Fin (d + 1))), A q ![v] = v 0 • X :=
  ⟨Connection.ofPeriodic (fun _ => (EuclideanSpace.proj (0 : Fin (d + 1))).smulRight X)
    contDiff_const (fun _ _ _ => rfl) (fun _ _ => smul_mem_lieAlgebra hX _), fun _ _ => rfl⟩

/-- On the flat torus of dimension three there is an `SU(2)`-connection with form
`(cos (2π x₁) J + sin (2π x₁) K) dx₂`, where `J` and `K` are the matrices of `su(2)` with
coordinates `(1, 0, 0)` and `(0, 1, 0)`. -/
theorem exists_connection_torus_twist :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ∀ z v : EuclideanSpace ℝ (Fin 3), A (FlatTorus.proj z) ![v] =
        v 2 • (Real.cos (2 * Real.pi * z 1) • su2Mat 1 0 0 +
          Real.sin (2 * Real.pi * z 1) • su2Mat 0 1 0) := by
  have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z 1) := by
    fun_prop
  refine ⟨Connection.ofPeriodic (fun z => (EuclideanSpace.proj (2 : Fin 3)).smulRight
      (Real.cos (2 * Real.pi * z 1) • su2Mat 1 0 0 + Real.sin (2 * Real.pi * z 1) • su2Mat 0 1 0))
    (contDiff_const.smulRight
      (((Real.contDiff_cos.comp (contDiff_const.mul h1)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_const.mul h1)).smul contDiff_const)))
    (fun z z' h => ?_) (fun z v => ?_), fun z v => Connection.ofPeriodic_apply _ _ _ _ z v⟩
  · obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.mp h 1
    have hz : 2 * Real.pi * z' 1 = 2 * Real.pi * z 1 + n * (2 * Real.pi) := by
      linear_combination (2 * Real.pi) * hn
    simp only
    rw [hz, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · rw [lieAlgebra_specialUnitaryGroup_two]
    exact su2.smul_mem _ (su2.add_mem (su2.smul_mem _ (su2Mat_mem 1 0 0))
      (su2.smul_mem _ (su2Mat_mem 0 1 0)))

/-- On the flat torus of dimension three, for the `SU(2)`-connection
`(cos (2π x₁) J + sin (2π x₁) K) dx₂`, the only parallel section is zero: a parallel section does
not depend on `x₁`, so it commutes with both `J` and `K`. -/
theorem Connection.eq_zero_of_mem_parallelFunctions_torus
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ z v : EuclideanSpace ℝ (Fin 3), A (FlatTorus.proj z) ![v] =
      v 2 • (Real.cos (2 * Real.pi * z 1) • su2Mat 1 0 0 +
        Real.sin (2 * Real.pi * z 1) • su2Mat 0 1 0))
    {f : FlatTorus 3 → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ A.parallelFunctions) : f = 0 := by
  obtain ⟨hF, hdF⟩ := A.fderiv_comp_proj_of_mem_parallelFunctions hf
  have hmem : ∀ z, f (FlatTorus.proj z) ∈ su2 := fun z => by
    have := ((A.mem_parallelFunctions_iff f).mp hf).2.1 (FlatTorus.proj z)
    rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
  set F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ := f ∘ FlatTorus.proj with hFdef
  set B : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    Real.cos (2 * Real.pi * s) • su2Mat 1 0 0 + Real.sin (2 * Real.pi * s) • su2Mat 0 1 0 with hB
  have hd : ∀ z v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ F z v = v 2 • (F z * B (z 1) - B (z 1) * F z) := by
    intro z v
    rw [hdF, hA, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rfl
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with he₁
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he₂
  have h12 : e₁ 2 = 0 := by simp [he₁]
  have h11 : e₁ 1 = 1 := by simp [he₁]
  have h22 : e₂ 2 = 1 := by simp [he₂]
  have hstep : ∀ (z : EuclideanSpace ℝ (Fin 3)) (s : ℝ), F (z + s • e₁) = F z := by
    intro z s
    have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (z + t • e₁)) 0 t := by
      intro t
      have := ((hF.differentiable (by simp)) (z + t • e₁)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id' t).smul_const e₁).const_add z)
      rw [one_smul, hd, h12, zero_smul] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv) s 0
    simpa using this
  have hfd : ∀ (z : EuclideanSpace ℝ (Fin 3)) (s : ℝ), fderiv ℝ F (z + s • e₁) = fderiv ℝ F z := by
    intro z s
    have h1 : (fun w => F (w + s • e₁)) = F := funext fun w => hstep w s
    rw [← fderiv_comp_add_right, h1]
  have hC : ∀ (z : EuclideanSpace ℝ (Fin 3)) (s : ℝ),
      F z * B (z 1 + s) - B (z 1 + s) * F z = F z * B (z 1) - B (z 1) * F z := by
    intro z s
    have h1 := hd (z + s • e₁) e₂
    rw [hfd, hd, h22, one_smul, one_smul, hstep] at h1
    have h2 : (z + s • e₁) 1 = z 1 + s := by
      simp [h11]
    rw [h2] at h1
    exact h1.symm
  have hB0 : B 0 = su2Mat 1 0 0 := by simp [hB]
  have hB2 : B (1 / 2) = -su2Mat 1 0 0 := by
    have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    change Real.cos (2 * Real.pi * (1 / 2)) • su2Mat 1 0 0 +
      Real.sin (2 * Real.pi * (1 / 2)) • su2Mat 0 1 0 = _
    rw [h, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]
  have hB4 : B (1 / 4) = su2Mat 0 1 0 := by
    have h : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    change Real.cos (2 * Real.pi * (1 / 4)) • su2Mat 1 0 0 +
      Real.sin (2 * Real.pi * (1 / 4)) • su2Mat 0 1 0 = _
    rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul]
  have hzero : ∀ z, F z = 0 := by
    intro z
    have hCab : ∀ a b : ℝ, F z * B a - B a * F z = F z * B b - B b * F z := by
      intro a b
      have ha := hC z (a - z 1)
      have hb := hC z (b - z 1)
      rw [add_sub_cancel] at ha hb
      rw [ha, hb]
    have hJ : F z * su2Mat 1 0 0 = su2Mat 1 0 0 * F z := by
      have h1 := hCab 0 (1 / 2)
      rw [hB0, hB2] at h1
      have h2 : (2 : ℝ) • (F z * su2Mat 1 0 0 - su2Mat 1 0 0 * F z) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h1]
        noncomm_ring
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    have hK : F z * su2Mat 0 1 0 = su2Mat 0 1 0 * F z := by
      have h1 := hCab (1 / 4) 0
      rw [hB0, hB4, sub_eq_zero.mpr hJ] at h1
      exact sub_eq_zero.mp h1
    exact eq_zero_of_mem_su2_of_commute (hmem z) hJ hK
  funext q
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  exact hzero z

end Torus

end Gauge
