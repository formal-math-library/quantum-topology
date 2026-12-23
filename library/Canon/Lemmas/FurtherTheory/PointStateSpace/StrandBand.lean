/-
Two parallel strands through the ball and their doubles in the 3-sphere.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FurtherTheory.PointStateSpace.Profiles
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The bands of two parallel strands

For a smooth profile `f` of the absolute value and a turning `θ`, the surface
`(u, T) ↦ (e^{-iθ u} sin T · f (sin u), cos T · sin u, cos u)`, made of norm one, is a family of
loops in the 3-sphere, one for each `T`, each of which meets the equator `x₃ = 0` twice, at
`u = ± π/2`.  It is an embedded surface where `cos T` and `sin T` are positive, so two windows
of `T` give a family of two bands.

## Main results

* `FurtherTheory.StrandBand.isBandFamily_band`: the two bands are a family of bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory.StrandBand

variable (f θ : ℝ → ℝ)

/-- The part across, before turning and normalising. -/
def across (u T : ℝ) : ℝ := Real.sin T * f (Real.sin u)

/-- The height, before normalising. -/
def height (u T : ℝ) : ℝ := Real.cos T * Real.sin u

/-- The square of the norm. -/
def normSq (u T : ℝ) : ℝ := across f u T ^ 2 + height u T ^ 2 + Real.cos u ^ 2

/-- The norm. -/
def len (u T : ℝ) : ℝ := Real.sqrt (normSq f u T)

/-- The vector before normalising. -/
def vec (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (θ q.1) * across f q.1 q.2, -(Real.sin (θ q.1) * across f q.1 q.2),
    height q.1 q.2, Real.cos q.1]

/-- The surface in four-space. -/
def point (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) := (len f q.1 q.2)⁻¹ • vec f θ q

variable {f θ}

/-- The vector never vanishes. -/
theorem normSq_pos (hf : IsAbsProfile f) (u T : ℝ) : 0 < normSq f u T := by
  have h0 := hf.pos (Real.sin u)
  have hTT := Real.sin_sq_add_cos_sq T
  have hu := Real.sin_sq_add_cos_sq u
  unfold normSq across height
  by_cases hC : Real.cos u = 0
  · rw [hC] at hu ⊢
    have hS : 0 < Real.sin u ^ 2 := by linarith
    by_cases hs : Real.sin T = 0
    · rw [hs] at hTT ⊢
      nlinarith
    · have : 0 < (Real.sin T * f (Real.sin u)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hs h0.ne')
      nlinarith [sq_nonneg (Real.cos T * Real.sin u)]
  · have : 0 < Real.cos u ^ 2 := sq_pos_of_ne_zero hC
    nlinarith [sq_nonneg (Real.cos T * Real.sin u), sq_nonneg (Real.sin T * f (Real.sin u))]

/-- The norm is positive. -/
theorem len_pos (hf : IsAbsProfile f) (u T : ℝ) : 0 < len f u T :=
  Real.sqrt_pos.2 (normSq_pos hf u T)

/-- The square of the norm. -/
theorem len_sq (hf : IsAbsProfile f) (u T : ℝ) : len f u T ^ 2 = normSq f u T :=
  Real.sq_sqrt (normSq_pos hf u T).le

/-- From `|sin u| ≥ 1/2` on the vector has norm one. -/
theorem normSq_radial (hf : IsAbsProfile f) {u : ℝ} (hu : 1 / 2 ≤ |Real.sin u|) (T : ℝ) :
    normSq f u T = 1 := by
  unfold normSq across height
  rw [hf.eq_abs _ hu, mul_pow, sq_abs]
  linear_combination Real.sin u ^ 2 * Real.sin_sq_add_cos_sq T + Real.sin_sq_add_cos_sq u

/-- The surface lies on the sphere. -/
theorem point_mem_sphere (hf : IsAbsProfile f) (q : ℝ × ℝ) :
    point f θ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hl := len_pos hf q.1 q.2
  have h : ‖vec f θ q‖ = len f q.1 q.2 := by
    rw [len, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    simp only [vec, normSq, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination across f q.1 q.2 ^ 2 * Real.cos_sq_add_sin_sq (θ q.1)
  rw [mem_sphere_zero_iff_norm, point, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl, h,
    inv_mul_cancel₀ hl.ne']

/-- The part across is smooth. -/
theorem contDiff_across (hf : IsAbsProfile f) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => across f q.1 q.2 :=
  (Real.contDiff_sin.comp contDiff_snd).mul
    (hf.contDiff.comp (Real.contDiff_sin.comp contDiff_fst))

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ fun q : ℝ × ℝ => height q.1 q.2 :=
  (Real.contDiff_cos.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst)

/-- The norm is smooth. -/
theorem contDiff_len (hf : IsAbsProfile f) : ContDiff ℝ ∞ fun q : ℝ × ℝ => len f q.1 q.2 :=
  (((contDiff_across hf).pow 2).add (contDiff_height.pow 2) |>.add
    ((Real.contDiff_cos.comp contDiff_fst).pow 2)).sqrt fun q => (normSq_pos hf q.1 q.2).ne'

/-- The vector is smooth. -/
theorem contDiff_vec (hf : IsAbsProfile f) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (vec f θ) := by
  have hc := Real.contDiff_cos.comp (hθ.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have hs := Real.contDiff_sin.comp (hθ.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [vec] using hc.mul (contDiff_across hf)
  · simpa [vec] using (hs.mul (contDiff_across hf)).neg
  · simpa [vec] using contDiff_height
  · exact Real.contDiff_cos.comp contDiff_fst

/-- The surface is smooth. -/
theorem contDiff_point (hf : IsAbsProfile f) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (point f θ) :=
  ((contDiff_len hf).inv fun q => (len_pos hf q.1 q.2).ne').smul (contDiff_vec hf hθ)

/-- The surface closes up after a period. -/
theorem point_add_two_pi (hc : Function.Periodic (fun u => Real.cos (θ u)) (2 * Real.pi))
    (hs : Function.Periodic (fun u => Real.sin (θ u)) (2 * Real.pi)) (u T : ℝ) :
    point f θ (u + 2 * Real.pi, T) = point f θ (u, T) := by
  simp [point, vec, len, normSq, across, height, hc u, hs u]

/-- A velocity of the vector along itself vanishes. -/
theorem eq_zero_of_velocity {F F' S C sT cT cθ sθ t μ a b : ℝ} (hF : 0 < F) (hSF : 0 ≤ S * F')
    (hTT : sT ^ 2 + cT ^ 2 = 1) (hSC : S ^ 2 + C ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1)
    (hT : cT ≠ 0)
    (e0 : μ * (cθ * (sT * F)) =
      -sθ * (t * a) * (sT * F) + cθ * (cT * b * F + sT * (F' * (C * a))))
    (e1 : μ * -(sθ * (sT * F)) =
      -(cθ * (t * a) * (sT * F) + sθ * (cT * b * F + sT * (F' * (C * a)))))
    (e2 : μ * (cT * S) = -sT * b * S + cT * (C * a)) (e3 : μ * C = -S * a) :
    a = 0 ∧ b = 0 := by
  have k0 : μ * (sT * F) = cT * b * F + sT * (F' * (C * a)) := by
    linear_combination cθ * e0 - sθ * e1 -
      (μ * (sT * F) - (cT * b * F + sT * (F' * (C * a)))) * hθ
  have k1 : cT * a = sT * S * C * b := by
    linear_combination -C * e2 + cT * S * e3 - cT * a * hSC
  have k2 : sT * (F' * C ^ 2 + F * S) * a + cT * F * C * b = 0 := by
    linear_combination -C * k0 + sT * F * e3
  have hK : 0 < sT ^ 2 * ((S * F') * C ^ 2 + F * S ^ 2) + cT ^ 2 * F := by
    have h1 : 0 ≤ sT ^ 2 * ((S * F') * C ^ 2 + F * S ^ 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hSF (sq_nonneg _))
        (mul_nonneg hF.le (sq_nonneg _)))
    have h2 : 0 < cT ^ 2 * F := mul_pos (sq_pos_of_ne_zero hT) hF
    linarith
  have ha : a = 0 := by
    have h : (sT ^ 2 * ((S * F') * C ^ 2 + F * S ^ 2) + cT ^ 2 * F) * a = 0 := by
      linear_combination sT * S * k2 + cT * F * k1
    exact (mul_eq_zero.1 h).resolve_left hK.ne'
  refine ⟨ha, ?_⟩
  by_cases hC : C = 0
  · have hS : S ≠ 0 := fun hS => by rw [hS, hC] at hSC; norm_num at hSC
    rw [ha, hC] at k0 e2
    have h : F * S * ((sT ^ 2 + cT ^ 2) * b) = 0 := by
      linear_combination sT * F * e2 - S * cT * k0
    rw [hTT, one_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hF.ne' hS)
  · rw [ha] at k2
    have h : cT * F * C * b = 0 := by linear_combination k2
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero hT hF.ne') hC)

/-- The derivatives of the coordinates of the vector along a curve. -/
theorem coordinate_derivatives {g h : ℝ → ℝ} {c u T : ℝ}
    (hc : HasDerivAt (fun r : ℝ => vec f θ (g r, h r)) (c • vec f θ (u, T)) 0) :
    HasDerivAt ((Real.cos ∘ θ ∘ g) * ((Real.sin ∘ h) * (f ∘ Real.sin ∘ g)))
        (c * (Real.cos (θ u) * (Real.sin T * f (Real.sin u)))) 0 ∧
      HasDerivAt (-((Real.sin ∘ θ ∘ g) * ((Real.sin ∘ h) * (f ∘ Real.sin ∘ g))))
        (c * -(Real.sin (θ u) * (Real.sin T * f (Real.sin u)))) 0 ∧
      HasDerivAt ((Real.cos ∘ h) * (Real.sin ∘ g))
        (c * (Real.cos T * Real.sin u)) 0 ∧
      HasDerivAt (Real.cos ∘ g) (c * Real.cos u) 0 := by
  have key : ∀ i : Fin 4, HasDerivAt (fun r : ℝ => vec f θ (g r, h r) i)
      (c * vec f θ (u, T) i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hc
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  simp only [vec, across, height, Matrix.cons_val] at k0 k1 k2 k3
  exact ⟨k0, k1, k2, k3⟩

/-- The surface is an immersion where `cos T` is not zero. -/
theorem injective_fderiv_point (hf : IsAbsProfile f) (hθ : ContDiff ℝ ∞ θ) {q : ℝ × ℝ}
    (hT : Real.cos q.2 ≠ 0) : Function.Injective (fderiv ℝ (point f θ) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, T⟩ := q
  obtain ⟨a, b⟩ := v
  have hd : Differentiable ℝ (point f θ) := (contDiff_point hf hθ).differentiable (by simp)
  have hu : HasDerivAt (fun r : ℝ => u + r * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u
  have hT' : HasDerivAt (fun r : ℝ => T + r * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add T
  have hw : HasDerivAt (fun r : ℝ => ((u + r * a, T + r * b) : ℝ × ℝ)) (a, b) 0 :=
    HasDerivAt.prodMk hu hT'
  have hP : HasDerivAt (fun r : ℝ => point f θ (u + r * a, T + r * b)) 0 0 :=
    ((hd (u, T)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hw (by simp)).congr_deriv hv
  have hN : DifferentiableAt ℝ (fun r : ℝ => len f (u + r * a) (T + r * b)) 0 := by
    have h : Differentiable ℝ fun r : ℝ => ((u + r * a, T + r * b) : ℝ × ℝ) := by fun_prop
    exact (((contDiff_len hf).differentiable (by simp)).comp h) 0
  -- the derivative of the vector is proportional to the vector
  have hV : HasDerivAt (fun r : ℝ => vec f θ (u + r * a, T + r * b))
      ((deriv (fun r : ℝ => len f (u + r * a) (T + r * b)) 0) • point f θ (u, T)) 0 := by
    refine ((hN.hasDerivAt.smul hP).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => ?_)
    · rw [smul_zero, zero_add, zero_mul, zero_mul, add_zero, add_zero]
    · show _ = len f (u + r * a) (T + r * b) • point f θ (u + r * a, T + r * b)
      rw [point, smul_smul, mul_inv_cancel₀ (len_pos hf _ _).ne', one_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, HasDerivAt (fun r : ℝ => vec f θ (u + r * a, T + r * b))
      (c • vec f θ (u, T)) 0 :=
    ⟨_, hV.congr_deriv (smul_smul _ _ _)⟩
  have hcθ := (Real.hasDerivAt_cos (θ u)).comp_of_eq (0 : ℝ)
    (((hθ.differentiable (by simp)) u).hasDerivAt.comp_of_eq (0 : ℝ) hu (by simp)) (by simp)
  have hsθ := (Real.hasDerivAt_sin (θ u)).comp_of_eq (0 : ℝ)
    (((hθ.differentiable (by simp)) u).hasDerivAt.comp_of_eq (0 : ℝ) hu (by simp)) (by simp)
  have hsinT := (Real.hasDerivAt_sin T).comp_of_eq (0 : ℝ) hT' (by simp)
  have hcosT := (Real.hasDerivAt_cos T).comp_of_eq (0 : ℝ) hT' (by simp)
  have hsinu := (Real.hasDerivAt_sin u).comp_of_eq (0 : ℝ) hu (by simp)
  have hcosu := (Real.hasDerivAt_cos u).comp_of_eq (0 : ℝ) hu (by simp)
  have hfs := ((hf.contDiff.differentiable (by simp)) (Real.sin u)).hasDerivAt.comp_of_eq (0 : ℝ)
    hsinu (by simp)
  obtain ⟨h0, h1, h2, h3⟩ := coordinate_derivatives hc
  have e0 := h0.unique (hcθ.mul (hsinT.mul hfs))
  have e1 := h1.unique (hsθ.mul (hsinT.mul hfs)).neg
  have e2 := h2.unique (hcosT.mul hsinu)
  have e3 := h3.unique hcosu
  simp only [Pi.mul_apply, Function.comp_apply, zero_mul, add_zero] at e0 e1 e2 e3
  obtain ⟨rfl, rfl⟩ := eq_zero_of_velocity (hf.pos (Real.sin u))
    (hf.mul_deriv_nonneg (Real.sin u))
    (Real.sin_sq_add_cos_sq T) (Real.sin_sq_add_cos_sq u) (Real.cos_sq_add_sin_sq (θ u)) hT
    e0 e1 e2 e3
  rfl

/-- Proportional coordinates: the one with the factor has its parameter no farther from the
middle. -/
theorem sq_le_of_proportional (hf : IsAbsProfile f) {b c S C b' c' S' C' l : ℝ} (hl : 0 < l)
    (h1 : b ^ 2 + c ^ 2 = 1) (h1' : b' ^ 2 + c' ^ 2 = 1) (h2 : S ^ 2 + C ^ 2 = 1)
    (h2' : S' ^ 2 + C' ^ 2 = 1) (hc' : 0 < c') (e0 : |b'| * f S' = l * (|b| * f S))
    (e2 : c' * S' = l * (c * S)) (e3 : C' = l * C) : b' ^ 2 ≤ b ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hC : C' ^ 2 = l ^ 2 * C ^ 2 := by rw [e3]; ring
  have hS : l ^ 2 * S ^ 2 ≤ S' ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero hc'.ne')
    calc c' ^ 2 * (l ^ 2 * S ^ 2) ≤ c ^ 2 * (l ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = c' ^ 2 * S' ^ 2 := by linear_combination -(l * c * S + c' * S') * e2
  have hl2 : l ^ 2 ≤ 1 := by nlinarith
  have hl1 : l ≤ 1 := by nlinarith
  have hS' : S ^ 2 ≤ S' ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl2) (sq_nonneg C)]
  have h : l * (|b| * f S) < |b'| * f S' :=
    calc l * (|b| * f S) ≤ |b| * f S :=
          mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (hf.pos _).le) hl1
      _ < |b'| * f S := mul_lt_mul_of_pos_right (sq_lt_sq.1 hlt) (hf.pos _)
      _ ≤ |b'| * f S' := mul_le_mul_of_nonneg_left (hf.mono _ _ hS') (abs_nonneg _)
  linarith

/-- Parameters with the same point: the same `T` and congruent `u`. -/
theorem eq_of_point_eq (hf : IsAbsProfile f)
    (hc : Function.Periodic (fun u => Real.cos (θ u)) (2 * Real.pi))
    (hs : Function.Periodic (fun u => Real.sin (θ u)) (2 * Real.pi)) {u T u' T' : ℝ}
    (hT : T ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hT' : T' ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hT0 : T ≠ 0) (hT0' : T' ≠ 0) (h : point f θ (u, T) = point f θ (u', T')) :
    T = T' ∧ ∃ k : ℤ, u' - u = k * (2 * Real.pi) := by
  have hcT : 0 < Real.cos T := Real.cos_pos_of_mem_Ioo hT
  have hcT' : 0 < Real.cos T' := Real.cos_pos_of_mem_Ioo hT'
  have hsT : Real.sin T ≠ 0 := fun h0 =>
    hT0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hT.1, Real.pi_pos])
      (by linarith [hT.2, Real.pi_pos])).1 h0)
  have hsT' : Real.sin T' ≠ 0 := fun h0 =>
    hT0' ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hT'.1, Real.pi_pos])
      (by linarith [hT'.2, Real.pi_pos])).1 h0)
  set N := len f u T with hN
  set N' := len f u' T' with hN'
  have hNp : 0 < N := len_pos hf u T
  have hNp' : 0 < N' := len_pos hf u' T'
  set l : ℝ := N' / N with hl
  have hlp : 0 < l := div_pos hNp' hNp
  have e : ∀ i : Fin 4, vec f θ (u', T') i = l * vec f θ (u, T) i := fun i => by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
    simp only [point, PiLp.smul_apply, smul_eq_mul, ← hN, ← hN'] at hi
    rw [hl]
    field_simp at hi ⊢
    linarith
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [vec, height, Matrix.cons_val] at e0 e1 e2 e3
  have hw : |Real.sin T'| * f (Real.sin u') = l * (|Real.sin T| * f (Real.sin u)) := by
    have h2 : across f u' T' ^ 2 = (l * across f u T) ^ 2 := by
      linear_combination
        (Real.cos (θ u') * across f u' T' + l * (Real.cos (θ u) * across f u T)) * e0 -
        (-(Real.sin (θ u') * across f u' T') - l * (Real.sin (θ u) * across f u T)) * (-e1) -
        across f u' T' ^ 2 * Real.cos_sq_add_sin_sq (θ u') +
        l ^ 2 * across f u T ^ 2 * Real.cos_sq_add_sin_sq (θ u)
    have h3 := (sq_eq_sq_iff_abs_eq_abs _ _).1 h2
    rwa [abs_mul, abs_of_pos hlp, across, across, abs_mul, abs_mul,
      abs_of_pos (hf.pos _), abs_of_pos (hf.pos _)] at h3
  -- the two parameters have the same distance from the middle
  have hsq : Real.sin T' ^ 2 = Real.sin T ^ 2 ∧ l = 1 := by
    have p1 := Real.sin_sq_add_cos_sq T
    have p2 := Real.sin_sq_add_cos_sq T'
    have p3 := Real.sin_sq_add_cos_sq u
    have p4 := Real.sin_sq_add_cos_sq u'
    have hle := sq_le_of_proportional hf hlp p1 p2 p3 p4 hcT' hw e2 e3
    have hge := sq_le_of_proportional hf (inv_pos.2 hlp) p2 p1 p4 p3 hcT
      (by rw [hw, inv_mul_cancel_left₀ hlp.ne']) (by rw [e2, inv_mul_cancel_left₀ hlp.ne'])
      (by rw [e3, inv_mul_cancel_left₀ hlp.ne'])
    have heq := le_antisymm hle hge
    refine ⟨heq, ?_⟩
    rw [(sq_eq_sq₀ hcT'.le hcT.le).1 (by linarith)] at e2
    have hS : Real.sin u' = l * Real.sin u :=
      mul_left_cancel₀ hcT.ne' (by linear_combination e2)
    have hl2 : l ^ 2 = 1 := by
      rw [hS, e3] at p4
      linear_combination p4 - l ^ 2 * p3
    exact (sq_eq_one_iff.1 hl2).resolve_right (by linarith)
  obtain ⟨hsq, hl1⟩ := hsq
  rw [hl1, one_mul] at e0 e1 e2 e3
  have hcc : Real.cos T' = Real.cos T := (sq_eq_sq₀ hcT'.le hcT.le).1
    (by linarith [Real.sin_sq_add_cos_sq T, Real.sin_sq_add_cos_sq T'])
  rw [hcc] at e2
  have hS : Real.sin u' = Real.sin u := mul_left_cancel₀ hcT.ne' e2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e3 hS)
  have hk' : u' - u = k * (2 * Real.pi) := by rw [hk]; ring
  refine ⟨?_, k, hk'⟩
  have hcu : Real.cos (θ u') = Real.cos (θ u) := by
    rw [show u' = u + k * (2 * Real.pi) by linarith]
    exact hc.int_mul k u
  have hsu : Real.sin (θ u') = Real.sin (θ u) := by
    rw [show u' = u + k * (2 * Real.pi) by linarith]
    exact hs.int_mul k u
  rw [hcu] at e0
  rw [hsu] at e1
  have hac : across f u' T' = across f u T := by
    linear_combination Real.cos (θ u) * e0 - Real.sin (θ u) * e1 -
      (across f u' T' - across f u T) * Real.cos_sq_add_sin_sq (θ u)
  rw [across, across, hS] at hac
  have hsin : Real.sin T' = Real.sin T := mul_right_cancel₀ (hf.pos _).ne' hac
  exact (Real.injOn_sin ⟨hT'.1.le, hT'.2.le⟩ ⟨hT.1.le, hT.2.le⟩ hsin).symm

/-- The centres of the two windows. -/
def centre (i : Fin 2) : ℝ := if i = 0 then 1 / 2 else -(1 / 2)

/-- The parameter across of the two windows is bounded and not zero. -/
theorem window {i : Fin 2} {t : ℝ} (ht : |t| ≤ 1) :
    centre i + t / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ centre i + t / 4 ≠ 0 ∧
      1 / 4 ≤ |centre i + t / 4| ∧ |centre i + t / 4| ≤ 3 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have := Real.pi_gt_three
  fin_cases i
  · simp only [centre, Fin.zero_eta, if_true]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_, ?_⟩ <;>
      rw [abs_of_pos (by linarith)] <;> linarith
  · simp only [centre, Fin.mk_one, one_ne_zero, if_false]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_, ?_⟩ <;>
      rw [abs_of_neg (by linarith)] <;> linarith

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The two bands. -/
def band (f θ : ℝ → ℝ) (hf : IsAbsProfile f) (i : Fin 2) (q : ℝ × ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨point f θ (Real.pi / 2 - 2 * Real.pi * q.1, centre i + q.2 / 4), point_mem_sphere hf _⟩

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **The two bands are a family of bands.** -/
theorem isBandFamily_band (hf : IsAbsProfile f) (hθ : ContDiff ℝ ∞ θ)
    (hc : Function.Periodic (fun u => Real.cos (θ u)) (2 * Real.pi))
    (hs : Function.Periodic (fun u => Real.sin (θ u)) (2 * Real.pi)) :
    Skein.IsBandFamily (𝓡 3) (band f θ hf) := by
  have hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      point f θ (Real.pi / 2 - 2 * Real.pi * q.1, centre i + q.2 / 4) := fun i =>
    (contDiff_point hf hθ).comp ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_snd.div_const _)))
  have hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (band f θ hf i) := fun i =>
    (hF i).contMDiff.codRestrict_sphere fun q => point_mem_sphere hf _
  refine ⟨hb, fun i s t => Subtype.ext ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t _ => BoundarylessManifold.isInteriorPoint⟩
  · show point f θ (_, _) = point f θ (_, _)
    rw [← point_add_two_pi (f := f) hc hs (Real.pi / 2 - 2 * Real.pi * (s + 1))]
    ring_nf
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hcomp := mfderiv_comp (s, t)
      (Manifold.mdifferentiableAt_coe_sphere (n := 3) (band f θ hf i (s, t)))
      ((hb i).mdifferentiableAt (by simp))
    have h2 := DFunLike.congr_fun hcomp v
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hv, map_zero] at h2
    let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((-(2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have haff : HasFDerivAt (fun q : ℝ × ℝ =>
        ((Real.pi / 2 - 2 * Real.pi * q.1, centre i + q.2 / 4) : ℝ × ℝ)) Λ (s, t) := by
      refine ((Λ.hasFDerivAt (x := (s, t))).const_add
        ((Real.pi / 2, centre i) : ℝ × ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => ?_)
      simp [Λ, sub_eq_add_neg]
      ring
    have hcd := ((((contDiff_point hf hθ).differentiable (by simp))
      _).hasFDerivAt.comp (s, t) haff).fderiv
    have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) hcd
    have h4 := (injective_fderiv_point hf hθ
      (q := (Real.pi / 2 - 2 * Real.pi * s, centre i + t / 4))
      (Real.cos_pos_of_mem_Ioo (window ht).1).ne') ((h3.symm.trans h2).trans (map_zero _).symm)
    obtain ⟨v1, v2⟩ := v
    obtain ⟨h5, h6⟩ := Prod.mk.inj (h4.trans Prod.zero_eq_mk)
    change (-(2 * Real.pi)) * v1 = 0 at h5
    change (1 / 4 : ℝ) * v2 = 0 at h6
    exact Prod.ext ((mul_eq_zero.1 h5).resolve_left (by simp [Real.pi_ne_zero]))
      ((mul_eq_zero.1 h6).resolve_left (by norm_num))
  · obtain ⟨hT, k, hk⟩ := eq_of_point_eq hf hc hs (window ht).1 (window ht').1 (window ht).2.1
      (window ht').2.1 (congrArg Subtype.val h)
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    obtain ⟨h1', h2'⟩ := abs_le.1 ht'
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> simp [centre] at hT ⊢ <;> linarith
    subst hij
    refine ⟨rfl, by linarith, -k, ?_⟩
    push_cast
    have : (s - s' - k) * (2 * Real.pi) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith

end FurtherTheory.StrandBand
