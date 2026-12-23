/-
The potentials of the ends of curves at covers of closed orbits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.EllipticPath
import Canon.Lemmas.FloerApplications.Taubes.Orientation.FramedFlow
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopIndex

/-!
# The potential of a cover

The potential `-i Φ' Φ⁻¹` of a smooth path `Φ` of area-preserving maps of the plane is symmetric,
and it is periodic if the path repeats itself.  For the linearised Reeb flow along a cover of a closed
orbit of a nondegenerate form the potential is nondegenerate, and it deforms to a complex linear one
if the orbit is elliptic.

## Main definition

* `FarFloer.Taubes.flowPotential`: the potential of a path of linear maps.

## Main result

* `FarFloer.Taubes.asymptoticPotential_spec`
-/

open Complex EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

section Flow

variable {Φ : ℝ → ℂ →L[ℝ] ℂ} {P : ℂ →L[ℝ] ℂ}

/-- The potential `-i Φ' Φ⁻¹` of the linear flow `Φ`. -/
def flowPotential (Φ : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  -(mulI.comp ((deriv Φ t).comp (Φ t).inverse))

theorem isInvertible_of_det_eq_one (h : P.det = 1) : P.IsInvertible :=
  ⟨P.toContinuousLinearEquivOfDetNeZero (h.trans_ne one_ne_zero), rfl⟩

/-- The area of the images of two vectors. -/
theorem inner_I_mul_apply (P : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    ⟪I * P a, P b⟫ = P.det * ⟪I * a, b⟫ := by
  have h (z : ℂ) : P z = z.re • P 1 + z.im • P I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg P (Complex.ext (by simp) (by simp))
  rw [Flat.det_eq_inner, h a, h b]
  simp [Complex.inner]
  ring

variable (hΦ : ContDiff ℝ ∞ Φ) (hdet : ∀ t, (Φ t).det = 1)
include hdet

/-- The flow solves the equation of its potential. -/
theorem I_mul_flowPotential (t : ℝ) (v : ℂ) : I * flowPotential Φ t (Φ t v) = deriv Φ t v := by
  have h1 := (isInvertible_of_det_eq_one (hdet t)).inverse_apply_self v
  change I * -(I * deriv Φ t ((Φ t).inverse (Φ t v))) = _
  rw [h1]
  linear_combination -deriv Φ t v * I_sq

include hΦ

/-- The potential of a periodic flow is periodic. -/
theorem flowPotential_add {τ : ℝ} (hP : ∀ t, Φ (t + τ) = (Φ t).comp P) (t : ℝ) :
    flowPotential Φ (t + τ) = flowPotential Φ t := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (isInvertible_of_det_eq_one (hdet (t + τ))).bijective.surjective v
  refine mul_left_cancel₀ I_ne_zero ((I_mul_flowPotential hdet _ w).trans ?_)
  have h1 := hΦ.differentiable (by simp)
  have h2 (s : ℝ) (w : ℂ) : HasDerivAt (fun s => Φ s w) (deriv Φ s w) s := by
    simpa using (h1 s).hasDerivAt.clm_apply (hasDerivAt_const s w)
  have h3 := (h2 (t + τ) w).comp_add_const t τ
  rw [hP, ContinuousLinearMap.comp_apply, I_mul_flowPotential hdet]
  refine h3.unique ((h2 t (P w)).congr_of_eventuallyEq (.of_forall fun s => ?_))
  simp only [hP]
  rfl

theorem contDiff_flowPotential : ContDiff ℝ ∞ (flowPotential Φ) := by
  refine (contDiff_const.clm_comp ((contDiff_infty_iff_deriv.1 hΦ).2.clm_comp
    (contDiff_iff_contDiffAt.2 fun t => ?_))).neg
  obtain ⟨e, he⟩ := isInvertible_of_det_eq_one (hdet t)
  exact (he ▸ contDiffAt_map_inverse e).comp t hΦ.contDiffAt

/-- The potential of an area-preserving flow is symmetric. -/
theorem inner_flowPotential (t : ℝ) (v w : ℂ) :
    ⟪flowPotential Φ t v, w⟫ = ⟪v, flowPotential Φ t w⟫ := by
  obtain ⟨a, rfl⟩ := (isInvertible_of_det_eq_one (hdet t)).bijective.surjective v
  obtain ⟨b, rfl⟩ := (isInvertible_of_det_eq_one (hdet t)).bijective.surjective w
  have h1 := hΦ.differentiable (by simp)
  have h2 (w : ℂ) : HasDerivAt (fun s => Φ s w) (I * flowPotential Φ t (Φ t w)) t := by
    rw [I_mul_flowPotential hdet]
    simpa using (h1 t).hasDerivAt.clm_apply (hasDerivAt_const t w)
  have h3 := (((h2 a).const_mul I).inner ℝ (h2 b)).unique
    ((hasDerivAt_const t ⟪I * a, b⟫).congr_of_eventuallyEq (.of_forall fun s => by
      simp only [inner_I_mul_apply, hdet, one_mul]))
  simp [Complex.inner] at h3 ⊢
  linarith

end Flow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {φ : ℝ → M → M} {x : M}
  {T : ℝ}

/-- **The potential of a cover** of a closed orbit of a nondegenerate form is a nondegenerate loop
of symmetric maps, with the period of the orbit.  If the linearised return map has no real
eigenvectors, the potential deforms to a complex linear one. -/
theorem asymptoticPotential_spec [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hφ : IsReebFlow α φ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1)
    (hT : 0 < T) (hx : φ T x = x) {k : ℕ} (hk : 0 < k) :
    Ends.IsSymmetricLoop (asymptoticPotential α J ψ φ x (k * T)) ∧
      Function.Periodic (asymptoticPotential α J ψ φ x (k * T)) (1 / k) ∧
      IsNondegeneratePotential (asymptoticPotential α J ψ φ x (k * T)) ∧
      ((∀ (v : ℂ) (r : ℝ), framedFlow α J ψ φ x T v = r • v → v = 0) →
        ∃ P, IsEllipticDeformation P (asymptoticPotential α J ψ φ x (k * T))) := by
  have hF {T : ℝ} (hT : 0 < T) (hx : φ T x = x) :=
    framedFlow_spec hα hn hJ hφ hψ hψα h1 hT hx
  obtain ⟨hs, h0, hadd, hdet, -, -⟩ := hF hT hx
  let Φ (t : ℝ) : ℂ →L[ℝ] ℂ := framedFlow α J ψ φ x (k * T * t)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hΦ : ContDiff ℝ ∞ Φ := hs.comp (contDiff_const.mul contDiff_id)
  have hΦd (t : ℝ) : (Φ t).det = 1 := hdet _
  have hΦk (t : ℝ) : Φ (t + 1 / k) = (Φ t).comp (framedFlow α J ψ φ x T) := by
    rw [← hadd]
    simp only [Φ]
    congr 1
    field_simp
  have hxn (n : ℕ) : φ (n * T) x = x := by
    induction n with
    | zero => simpa using hφ.2.1 x
    | succ n ih => rw [Nat.cast_succ, add_one_mul, flow_add hα hφ, hx, ih]
  have hp : Function.Periodic (flowPotential Φ) (1 / k) := flowPotential_add hΦ hΦd hΦk
  have hS : Ends.IsSymmetricLoop (flowPotential Φ) := by
    refine ⟨contDiff_flowPotential hΦ hΦd, ?_, inner_flowPotential hΦ hΦd⟩
    have h2 := hp.nat_mul k
    rwa [mul_one_div_cancel hk'] at h2
  have h0' : Φ 0 = ContinuousLinearMap.id ℝ ℂ := by
    simp only [Φ]
    rw [mul_zero, h0]
  have hd (t : ℝ) : HasDerivAt Φ (I • (flowPotential Φ t).comp (Φ t)) t :=
    (hΦ.differentiable (by simp) t).hasDerivAt.congr_deriv
      (ContinuousLinearMap.ext fun v => (I_mul_flowPotential hΦd t v).symm)
  refine ⟨hS, hp, (isNondegeneratePotential_iff_fixed hS h0' hd).2 fun v hv => ?_, fun h => ?_⟩
  · refine (hF (mul_pos (Nat.cast_pos.2 hk) hT) (hxn k)).2.2.2.2.1 v ?_
    simpa only [Φ, mul_one] using hv
  -- without real eigenvectors the return map is a rotation in suitable coordinates
  have h2 : ∀ (v : ℂ) (r : ℝ), v ≠ 0 → framedFlow α J ψ φ x T v ≠ r • v :=
    fun v r hv hr => hv (h v r hr)
  obtain ⟨A, hA, θ, hθ⟩ := Flat.exists_rotation (hdet T) (abs_trace_lt_two (hdet T) h2)
  have hn (n : ℕ) (z : ℂ) : framedFlow α J ψ φ x (n * T) (A z) = A (exp (n * (θ * I)) * z) := by
    induction n generalizing z with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, hadd, ContinuousLinearMap.comp_apply, hθ, ih, ← mul_assoc,
        ← exp_add]
      push_cast
      ring_nf
  refine exists_isEllipticDeformation hΦ (fun t => ?_)
    (fun t => (det_eq_planeDet _).symm.trans (hΦd t)) fun v r hv hr => hv ?_
  · have h3 := (hF (mul_pos (Nat.cast_pos.2 hk) hT) (hxn k)).2.2.1 (k * T * t)
    rw [mul_add, mul_one, h3]
  · obtain ⟨z, rfl⟩ := (isInvertible_of_det_eq_one hA).bijective.surjective v
    have hz : z ≠ 0 := fun h => hv (by rw [h, map_zero])
    have h3 : exp (k * (θ * I)) * z = r • z :=
      (isInvertible_of_det_eq_one hA).bijective.injective (by
        rw [← hn, map_smul, ← hr, mul_one])
    have h4 : exp (k * (θ * I)) = r := mul_right_cancel₀ hz (h3.trans real_smul)
    have h5 : r ^ 2 = 1 := by
      have h6 := congrArg norm h4
      rw [← mul_assoc, ← ofReal_natCast, ← ofReal_mul, norm_exp_ofReal_mul_I, norm_real,
        Real.norm_eq_abs] at h6
      rw [← sq_abs, ← h6, one_pow]
    refine (hF (mul_pos (Nat.cast_pos.2 (Nat.mul_pos two_pos hk)) hT)
      (hxn (2 * k))).2.2.2.2.1 _ ?_
    rw [hn, Nat.cast_mul, mul_assoc, Nat.cast_two, two_mul, exp_add, h4, ← ofReal_mul, ← sq, h5,
      ofReal_one, one_mul]

end FarFloer.Taubes
