/-
The configuration space of the split link contains no flat connection.
-/
import Canon.Lemmas.InstantonFloer.FlatFamily
import Canon.Lemmas.InstantonFloer.HolonomySeries
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.SingularModel
import Canon.Lemmas.InstantonFloer.HopfModel.Irreducible
import Canon.Lemmas.InstantonFloer.SplitLink.Model

/-!
# No flat connection on the split link with its arc

The circles of latitude of the great sphere `x₀ = 0` around `(0, 1, 0, 0)`, a point of the arc,
miss the link and the arc and shrink at the other pole.  A flat connection has holonomy of
constant real part along them, so `1`; a connection of the configuration space of the model has
holonomy near `-1` around the small ones.  So the configuration space has no flat connection.
-/

open scoped Quaternion ContDiff Topology Real ComplexConjugate
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The circle of latitude at the angle `θ` in the sphere `x₀ = 0`. -/
def latLoop (θ τ : ℝ) : ℍ[ℝ] :=
  Real.cos θ • imUnit 0 + (Real.sin θ * Real.cos τ) • imUnit 1 +
    (Real.sin θ * Real.sin τ) • imUnit 2

/-- The coordinates of the circles of latitude. -/
theorem latLoop_coords (θ τ : ℝ) :
    (latLoop θ τ).re = 0 ∧ (latLoop θ τ).imI = Real.cos θ ∧
      (latLoop θ τ).imJ = Real.sin θ * Real.cos τ ∧
      (latLoop θ τ).imK = Real.sin θ * Real.sin τ := by
  simp [latLoop, imUnit_coords, re_imUnit]

/-- The circles of latitude lie on the sphere. -/
theorem norm_latLoop (θ τ : ℝ) : ‖latLoop θ τ‖ = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := latLoop_coords θ τ
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', h0, h1, h2, h3]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq τ + Real.sin_sq_add_cos_sq θ

/-- The circles of latitude, except the one at the pole, miss the link and the arc. -/
theorem latLoop_mem {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) (τ : ℝ) :
    latLoop θ τ ∈ splitArcLink.complement := by
  obtain ⟨h0, h1, h2, h3⟩ := latLoop_coords θ τ
  refine mem_complement_splitArcLink_iff.2 ⟨norm_latLoop θ τ, fun h => ?_, fun h => ?_⟩
  · rw [h0] at h
    norm_num at h
  · obtain ⟨hJ, hK, -, hI⟩ := h
    rw [h1] at hI
    rw [h2] at hJ
    rw [h3] at hK
    have hs : Real.sin θ = 0 := by
      linear_combination Real.cos τ * hJ + Real.sin τ * hK -
        Real.sin θ * Real.sin_sq_add_cos_sq τ
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    have hn0 : 0 < n := by exact_mod_cast (pos_of_mul_pos_left (hn ▸ hθ.1) Real.pi_pos.le)
    have hn2 : (n : ℝ) < 2 := lt_of_mul_lt_mul_right (hn ▸ hθ.2) Real.pi_pos.le
    have hn1 : n = 1 := by
      have : n < 2 := by exact_mod_cast hn2
      omega
    rw [← hn, hn1, Int.cast_one, one_mul, Real.cos_pi] at hI
    linarith

/-- The direction of latitude, in the left-invariant frame. -/
def latX (τ : ℝ) : Fin 3 → ℝ := ![0, Real.sin τ, -Real.cos τ]

/-- The direction of longitude, in the left-invariant frame. -/
def latY (θ τ : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sin θ * Real.sin θ), Real.sin θ * (Real.cos θ * Real.cos τ),
    Real.sin θ * (Real.cos θ * Real.sin τ)]

/-- The velocities of the family in the left-invariant frame. -/
theorem star_latLoop_mul_deriv (θ τ : ℝ) :
    ((star (latLoop θ τ) * deriv (latLoop θ) τ).imI = latY θ τ 0 ∧
      (star (latLoop θ τ) * deriv (latLoop θ) τ).imJ = latY θ τ 1 ∧
      (star (latLoop θ τ) * deriv (latLoop θ) τ).imK = latY θ τ 2) ∧
    (star (latLoop θ τ) * deriv (fun t => latLoop t τ) θ).imI = latX τ 0 ∧
      (star (latLoop θ τ) * deriv (fun t => latLoop t τ) θ).imJ = latX τ 1 ∧
      (star (latLoop θ τ) * deriv (fun t => latLoop t τ) θ).imK = latX τ 2 := by
  have d1 : HasDerivAt (latLoop θ) ((Real.sin θ * -Real.sin τ) • imUnit 1 +
      (Real.sin θ * Real.cos τ) • imUnit 2) τ :=
    ((((Real.hasDerivAt_cos τ).const_mul _).smul_const (imUnit 1)).const_add _).add
      (((Real.hasDerivAt_sin τ).const_mul _).smul_const (imUnit 2))
  have d2 : HasDerivAt (fun t => latLoop t τ) ((-Real.sin θ) • imUnit 0 +
      (Real.cos θ * Real.cos τ) • imUnit 1 + (Real.cos θ * Real.sin τ) • imUnit 2) θ :=
    (((Real.hasDerivAt_cos θ).smul_const _).add
      (((Real.hasDerivAt_sin θ).mul_const _).smul_const _)).add
      (((Real.hasDerivAt_sin θ).mul_const _).smul_const _)
  rw [d1.deriv, d2.deriv]
  have hθ := Real.sin_sq_add_cos_sq θ
  have hτ := Real.sin_sq_add_cos_sq τ
  simp only [latX, latY, latLoop, imUnit_coords, re_imUnit, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linear_combination (-Real.sin θ * Real.sin θ) * hτ
  · ring
  · ring
  · ring
  · linear_combination Real.sin τ * hθ
  · linear_combination (-Real.cos τ) * hθ

/-- The algebra of flatness along two directions. -/
theorem flat_bracket (B : Fin 3 → ℍ[ℝ]) (E : Fin 3 → Fin 3 → ℍ[ℝ]) (X Y : Fin 3 → ℝ)
    (hflat : ∀ a, E (a + 1) (a + 2) - E (a + 2) (a + 1) - (2 : ℝ) • B a +
      ⁅B (a + 1), B (a + 2)⁆ = 0) :
    (Y 0 • (X 0 • E 0 0 + X 1 • E 1 0 + X 2 • E 2 0) +
        Y 1 • (X 0 • E 0 1 + X 1 • E 1 1 + X 2 • E 2 1) +
        Y 2 • (X 0 • E 0 2 + X 1 • E 1 2 + X 2 • E 2 2)) -
      (X 0 • (Y 0 • E 0 0 + Y 1 • E 1 0 + Y 2 • E 2 0) +
        X 1 • (Y 0 • E 0 1 + Y 1 • E 1 1 + Y 2 • E 2 1) +
        X 2 • (Y 0 • E 0 2 + Y 1 • E 1 2 + Y 2 • E 2 2)) +
      (2 * (Y 1 * X 2 - Y 2 * X 1)) • B 0 + (2 * (Y 2 * X 0 - Y 0 * X 2)) • B 1 +
      (2 * (Y 0 * X 1 - Y 1 * X 0)) • B 2 =
    (Y 0 • B 0 + Y 1 • B 1 + Y 2 • B 2) * (X 0 • B 0 + X 1 • B 1 + X 2 • B 2) -
      (X 0 • B 0 + X 1 • B 1 + X 2 • B 2) * (Y 0 • B 0 + Y 1 • B 1 + Y 2 • B 2) := by
  have h : ∀ {p q r : ℍ[ℝ]}, p - q - r = 0 → p = q + r := fun {p q r} e => by
    rw [sub_sub, sub_eq_zero] at e
    exact e
  have h0 : E 1 2 = E 2 1 + (2 : ℝ) • B 0 - (B 1 * B 2 - B 2 * B 1) := by
    have := hflat 0
    simp only [Ring.lie_def] at this
    rw [← sub_eq_zero]
    rw [← this]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    abel
  have h1 : E 2 0 = E 0 2 + (2 : ℝ) • B 1 - (B 2 * B 0 - B 0 * B 2) := by
    have := hflat 1
    simp only [Ring.lie_def] at this
    rw [← sub_eq_zero]
    rw [← this]
    simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    abel
  have h2 : E 0 1 = E 1 0 + (2 : ℝ) • B 2 - (B 0 * B 1 - B 1 * B 0) := by
    have := hflat 2
    simp only [Ring.lie_def] at this
    rw [← sub_eq_zero]
    rw [← this]
    simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    abel
  rw [h0, h1, h2]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  module

variable {B : Form}

/-- The value of a connection on the velocity of a circle of latitude. -/
theorem alongCurve_latLoop (θ τ : ℝ) : alongCurve B (latLoop θ) τ =
    latY θ τ 0 • B 0 (latLoop θ τ) + latY θ τ 1 • B 1 (latLoop θ τ) +
      latY θ τ 2 • B 2 (latLoop θ τ) := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := star_latLoop_mul_deriv θ τ
  rw [alongCurve, h0, h1, h2]

/-- A flat connection has holonomy of real part one around the circles of latitude. -/
theorem re_holonomyAround_latLoop_of_flat (hB : ∀ a, SmoothOn (B a) splitArcLink.complement)
    (hre : ∀ a, ∀ x ∈ splitArcLink.complement, (B a x).re = 0)
    (hflat : ∀ a, ∀ x ∈ splitArcLink.complement, curvatureForm B a x = 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 π) : (holonomyAround B (latLoop θ)).re = 1 := by
  set I := Set.Ioo (0 : ℝ) (2 * π)
  have hU := splitArcLink.isClosed_singularSet.isOpen_compl
  have hV := splitArcLink.complement_eq_inter
  set R : Fin 3 → ℍ[ℝ] → ℍ[ℝ] := fun a y => B a (‖y‖⁻¹ • y)
  set E : Fin 3 → Fin 3 → ℍ[ℝ] → ℍ[ℝ] := fun b a y => fderiv ℝ (R a) y (y * imUnit b)
  have hR : ∀ a x, x ∈ splitArcLink.complement → ContDiffAt ℝ ∞ (R a) x := fun a x hx =>
    (hB a).contDiffAt_radial hU hV hx
  have hRB : ∀ a t τ, R a (latLoop t τ) = B a (latLoop t τ) := fun a t τ => by
    simp [R, norm_latLoop]
  have hfr : ∀ b a x, x ∈ splitArcLink.complement → frameDeriv b (B a) x = E b a x :=
    fun b a x hx => by
      rw [← frameDeriv_radial b (B a) hx.1,
        frameDeriv_eq_of_hasFDerivAt b ((hR a x hx).differentiableAt (by simp)).hasFDerivAt]
  have hEc : ∀ b a x, x ∈ splitArcLink.complement → ContinuousAt (E b a) x := fun b a x hx =>
    (((hR a x hx).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      (continuousAt_id.mul continuousAt_const)
  have hcurve : Continuous fun p : ℝ × ℝ => latLoop p.1 p.2 := by unfold latLoop; fun_prop
  have hdiff : ∀ t τ, DifferentiableAt ℝ (latLoop t) τ ∧
      DifferentiableAt ℝ (fun r => latLoop r τ) t := fun t τ => by
    constructor <;> unfold latLoop <;> fun_prop
  have hθd : ∀ a, ∀ t ∈ I, ∀ τ, HasDerivAt (fun r => B a (latLoop r τ))
      (latX τ 0 • E 0 a (latLoop t τ) + latX τ 1 • E 1 a (latLoop t τ) +
        latX τ 2 • E 2 a (latLoop t τ)) t := fun a t ht τ => by
    obtain ⟨-, h0, h1, h2⟩ := star_latLoop_mul_deriv t τ
    have hm := latLoop_mem ht τ
    have h := hasDerivAt_comp_curve (g := R a) (c := fun r => latLoop r τ)
      (fun r => norm_latLoop r τ) ((hR a _ hm).differentiableAt (by simp)) (hdiff t τ).2
    simp only [hRB, h0, h1, h2] at h
    simpa only [frameDeriv_eq_of_hasFDerivAt _
      ((hR a _ hm).differentiableAt (by simp)).hasFDerivAt] using h
  have hτd : ∀ a, ∀ t ∈ I, ∀ τ, HasDerivAt (fun r => B a (latLoop t r))
      (latY t τ 0 • E 0 a (latLoop t τ) + latY t τ 1 • E 1 a (latLoop t τ) +
        latY t τ 2 • E 2 a (latLoop t τ)) τ := fun a t ht τ => by
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := star_latLoop_mul_deriv t τ
    have hm := latLoop_mem ht τ
    have h := hasDerivAt_comp_curve (g := R a) (c := latLoop t)
      (norm_latLoop t) ((hR a _ hm).differentiableAt (by simp)) (hdiff t τ).1
    simp only [hRB, h0, h1, h2] at h
    simpa only [frameDeriv_eq_of_hasFDerivAt _
      ((hR a _ hm).differentiableAt (by simp)).hasFDerivAt] using h
  set α : ℝ → ℝ → ℍ[ℝ] := fun t τ => alongCurve B (latLoop t) τ
  set β : ℝ → ℝ → ℍ[ℝ] := fun t τ => latX τ 0 • B 0 (latLoop t τ) +
    latX τ 1 • B 1 (latLoop t τ) + latX τ 2 • B 2 (latLoop t τ)
  -- the derivatives of `α` and `β`
  set Yd : ℝ → ℝ → Fin 3 → ℝ := fun t τ => ![-(2 * Real.sin t * Real.cos t),
    (Real.cos t ^ 2 - Real.sin t ^ 2) * Real.cos τ, (Real.cos t ^ 2 - Real.sin t ^ 2) * Real.sin τ]
  set Xd : ℝ → Fin 3 → ℝ := fun τ => ![0, Real.cos τ, Real.sin τ]
  have hYd : ∀ t τ a, HasDerivAt (fun r => latY r τ a) (Yd t τ a) t := fun t τ a => by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    fin_cases a
    · exact (hs.mul hs).neg.congr_deriv (by simp [Yd]; ring)
    · exact (hs.mul (hc.mul_const _)).congr_deriv (by simp [Yd]; ring)
    · exact (hs.mul (hc.mul_const _)).congr_deriv (by simp [Yd]; ring)
  have hXd : ∀ τ a, HasDerivAt (fun r => latX r a) (Xd τ a) τ := fun τ a => by
    fin_cases a
    · exact hasDerivAt_const τ (0 : ℝ)
    · exact Real.hasDerivAt_sin τ
    · exact (Real.hasDerivAt_cos τ).neg.congr_deriv (by simp [Xd])
  set D : Fin 3 → ℝ → ℝ → ℍ[ℝ] := fun a t τ => latX τ 0 • E 0 a (latLoop t τ) +
    latX τ 1 • E 1 a (latLoop t τ) + latX τ 2 • E 2 a (latLoop t τ)
  set α' : ℝ → ℝ → ℍ[ℝ] := fun t τ =>
    (latY t τ 0 • D 0 t τ + Yd t τ 0 • B 0 (latLoop t τ)) +
    (latY t τ 1 • D 1 t τ + Yd t τ 1 • B 1 (latLoop t τ)) +
    (latY t τ 2 • D 2 t τ + Yd t τ 2 • B 2 (latLoop t τ))
  set F : Fin 3 → ℝ → ℝ → ℍ[ℝ] := fun a t τ => latY t τ 0 • E 0 a (latLoop t τ) +
    latY t τ 1 • E 1 a (latLoop t τ) + latY t τ 2 • E 2 a (latLoop t τ)
  set β' : ℝ → ℝ → ℍ[ℝ] := fun t τ =>
    (latX τ 0 • F 0 t τ + Xd τ 0 • B 0 (latLoop t τ)) +
    (latX τ 1 • F 1 t τ + Xd τ 1 • B 1 (latLoop t τ)) +
    (latX τ 2 • F 2 t τ + Xd τ 2 • B 2 (latLoop t τ))
  have hα : ∀ t ∈ I, ∀ τ, HasDerivAt (fun r => α r τ) (α' t τ) t := fun t ht τ => by
    simp only [α, alongCurve_latLoop]
    exact (((hYd t τ 0).smul (hθd 0 t ht τ)).add ((hYd t τ 1).smul (hθd 1 t ht τ))).add
      ((hYd t τ 2).smul (hθd 2 t ht τ))
  have hβ : ∀ t ∈ I, ∀ τ, HasDerivAt (β t) (β' t τ) τ := fun t ht τ =>
    (((hXd τ 0).smul (hτd 0 t ht τ)).add ((hXd τ 1).smul (hτd 1 t ht τ))).add
      ((hXd τ 2).smul (hτd 2 t ht τ))
  have hBc : ∀ a, ∀ t ∈ I, ∀ τ,
      ContinuousAt (fun p : ℝ × ℝ => B a (latLoop p.1 p.2)) (t, τ) := fun a t ht τ => by
    have h : ContinuousAt (fun p : ℝ × ℝ => R a (latLoop p.1 p.2)) (t, τ) :=
      ContinuousAt.comp (g := R a) (f := fun p : ℝ × ℝ => latLoop p.1 p.2)
        (hR a _ (latLoop_mem ht τ)).continuousAt hcurve.continuousAt
    simpa only [hRB] using h
  have hYc : ∀ a, Continuous (fun p : ℝ × ℝ => latY p.1 p.2 a) ∧
      Continuous (fun p : ℝ × ℝ => Yd p.1 p.2 a) ∧ Continuous (fun p : ℝ × ℝ => latX p.2 a) :=
    fun a => by fin_cases a <;> simp [latY, latX, Yd] <;> refine ⟨?_, ?_, ?_⟩ <;> fun_prop
  have hα' : ∀ t ∈ I, ∀ τ, ContinuousAt (fun p : ℝ × ℝ => α' p.1 p.2) (t, τ) := fun t ht τ => by
    have hE : ∀ b a, ContinuousAt (fun p : ℝ × ℝ => E b a (latLoop p.1 p.2)) (t, τ) := fun b a =>
      ContinuousAt.comp (g := E b a) (f := fun p : ℝ × ℝ => latLoop p.1 p.2)
        (hEc b a _ (latLoop_mem ht τ)) hcurve.continuousAt
    have hX : ∀ a, ContinuousAt (fun p : ℝ × ℝ => latX p.2 a) (t, τ) := fun a =>
      (hYc a).2.2.continuousAt
    have hD : ∀ a, ContinuousAt (fun p : ℝ × ℝ => D a p.1 p.2) (t, τ) := fun a =>
      (((hX 0).smul (hE 0 a)).add ((hX 1).smul (hE 1 a))).add ((hX 2).smul (hE 2 a))
    have hterm : ∀ a, ContinuousAt (fun p : ℝ × ℝ =>
        latY p.1 p.2 a • D a p.1 p.2 + Yd p.1 p.2 a • B a (latLoop p.1 p.2)) (t, τ) := fun a =>
      ((hYc a).1.continuousAt.smul (hD a)).add ((hYc a).2.1.continuousAt.smul (hBc a t ht τ))
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hper : ∀ t τ, latLoop t (τ + 2 * π) = latLoop t τ := fun t τ => by simp [latLoop]
  have hαre : ∀ t ∈ I, ∀ τ, (α t τ).re = 0 := fun t ht τ => by
    simp [α, alongCurve_latLoop, hre _ _ (latLoop_mem ht τ)]
  have hαp : ∀ t, Function.Periodic (α t) (2 * π) := fun t τ => by
    simp [α, alongCurve_latLoop, hper, latY]
  have hαc : ∀ t ∈ I, Continuous (α t) := fun t ht => by
    have h : ∀ a, Continuous fun τ => latY t τ a • B a (latLoop t τ) := fun a =>
      ((hYc a).1.comp (continuous_const.prodMk continuous_id)).smul
        (continuous_iff_continuousAt.2 fun τ =>
          (hBc a t ht τ).comp (f := fun τ : ℝ => (t, τ))
            (continuousAt_const.prodMk continuousAt_id))
    exact (((h 0).add (h 1)).add (h 2)).congr fun τ => by simp [α, alongCurve_latLoop]
  have hsol : ∀ t : I, ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧
      (∀ τ, HasDerivAt u (-(α t τ) * u τ) τ) ∧ holonomyAround B (latLoop t) = u (2 * π) := by
    rintro ⟨t, ht⟩
    obtain ⟨M, hM⟩ := ((hαp t).compact_of_continuous (by positivity)
      (hαc t ht)).exists_bound_of_continuousOn continuousOn_id
    have hγ : Continuous (Function.uncurry fun τ (_ : Unit) => α t τ) :=
      (hαc t ht).comp continuous_fst
    have hM' : ∀ τ, ‖α t τ‖ ≤ M := fun τ => hM _ (Set.mem_range_self τ)
    refine ⟨fun τ => seriesTransport (fun τ (_ : Unit) => α t τ) 1 τ (),
      seriesTransport_zero _ _, fun τ => ?_, ?_⟩
    · have h := hasDerivAt_seriesTransport hγ (y := ()) hM' 1 τ
      rwa [one_smul] at h
    · refine holonomyAround_eq_of_solution (u := fun τ =>
        seriesTransport (fun τ (_ : Unit) => α t τ) 1 τ ()) (fun τ _ => hM' τ)
        (seriesTransport_zero _ _) fun τ => ?_
      have h := hasDerivAt_seriesTransport hγ (y := ()) hM' 1 τ
      rwa [one_smul] at h
  choose v hv0 hv hhol using hsol
  set u : ℝ → ℝ → ℍ[ℝ] := fun t => if h : t ∈ I then v ⟨t, h⟩ else 1
  have hu : ∀ t (ht : t ∈ I), u t = v ⟨t, ht⟩ := fun t ht => dif_pos ht
  have hder : ∀ t ∈ I, HasDerivAt (fun r => (u r (2 * π)).re) 0 t := fun t ht => by
    refine hasDerivAt_re_transport (β := β) (β' := β') isOpen_Ioo ht hα (hα' t ht) (hβ t ht)
      (by simp [β, latX, latLoop]) (fun τ => ?_) hαre (fun r hr => by rw [hu r hr]; exact hv0 _)
      fun r hr τ => by rw [hu r hr]; exact hv _ τ
    have hm := latLoop_mem ht τ
    have key := flat_bracket (fun a => B a (latLoop t τ)) (fun b a => E b a (latLoop t τ))
      (latX τ) (latY t τ) fun a => by
        have h := hflat a _ hm
        rwa [curvatureForm, hfr _ _ _ hm, hfr _ _ _ hm] at h
    simp only [α, alongCurve_latLoop, β]
    rw [← key]
    simp only [α', β', D, F, latX, latY, Yd, Xd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    match_scalars <;>
      first
        | ring1
        | linear_combination 2 * Real.sin t * Real.cos t * Real.sin_sq_add_cos_sq τ
        | linear_combination (Real.cos τ) * Real.sin_sq_add_cos_sq t
        | linear_combination (Real.sin τ) * Real.sin_sq_add_cos_sq t
  have hπ : π ∈ I := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hθI : θ ∈ I := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hconst : (u π (2 * π)).re = (u θ (2 * π)).re := by
    refine (convex_Ioo (0 : ℝ) (2 * π)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun r => (u r (2 * π)).re) (fun r hr => (hder r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => ?_) hπ hθI
    rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hder r hr).hasFDerivAt.fderiv]
    ext
    simp
  have hone : holonomyAround B (latLoop π) = 1 := by
    refine holonomyAround_eq_of_solution (K := 0) (u := fun _ => 1) (fun τ _ => ?_) rfl fun τ => ?_
    · simp [alongCurve_latLoop, latY]
    · simpa [alongCurve_latLoop, latY] using hasDerivAt_const τ (1 : ℍ[ℝ])
  have e1 := hhol ⟨π, hπ⟩
  have e2 := hhol ⟨θ, hθI⟩
  rw [hu π hπ, hu θ hθI, ← e1, ← e2, hone] at hconst
  simpa using hconst.symm

/-- The disc in the sphere `x₀ = 0` bounded by a small circle of latitude. -/
def latDisc (r : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  ‖imUnit 0 + (r * y 0) • imUnit 1 + (r * y 1) • imUnit 2‖⁻¹ •
    (imUnit 0 + (r * y 0) • imUnit 1 + (r * y 1) • imUnit 2)

/-- For small angles the model has holonomy `-1` around the circle of latitude. -/
theorem exists_holonomyAround_splitModel_latLoop : ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀,
    holonomyAround splitModel (latLoop r) = -1 := by
  obtain ⟨hc, hsn, hp, hp2⟩ := splitAngle_spec
  have hmid : splitParam 2⁻¹ = π / 2 := by simp only [splitParam]; ring
  have hI0 : imUnit 0 = toQuaternion (splitArcLink.arcCoe (1 / 2)) := by
    show imUnit 0 = toQuaternion (splitArc (1 / 2))
    ext <;> simp [toQuaternion_coords, splitArc, hmid, imUnit_coords, re_imUnit]
  have hsing : imUnit 0 ∈ splitArcLink.singularSet :=
    Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hI0⟩
  have hev : ∀ᶠ x in 𝓝 (imUnit 0), splitBump (‖x‖⁻¹ • x) = 1 := by
    have hn : ContinuousAt (fun x : ℍ[ℝ] => ‖x‖⁻¹ • x) (imUnit 0) :=
      (continuous_norm.continuousAt.inv₀ (by simp [norm_imUnit])).smul continuousAt_id
    have h := eventually_nhdsSet_iff_forall.1 splitBump_spec.2.2 _ hsing
    rw [show imUnit 0 = ‖imUnit 0‖⁻¹ • imUnit 0 by simp [norm_imUnit]] at h
    exact hn.eventually h
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min (1 / 2) (Real.arctan (η / 3)),
    lt_min (by norm_num) (by simpa using Real.arctan_strictMono (by positivity : (0:ℝ) < η / 3)),
    fun r hr => ?_⟩
  have hr2 : r < π / 2 := by
    linarith [hr.2.trans_le (min_le_left _ _), Real.two_le_pi]
  have hcr : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], hr2⟩
  set t := Real.tan r with htdef
  have ht : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hr.1 hr2
  have htη : t < η / 3 := by
    rw [← Real.tan_arctan (η / 3)]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hr.1.le (Real.arctan_lt_pi_div_two _)
      (hr.2.trans_le (min_le_right _ _))
  set P := fun y : EuclideanSpace ℝ (Fin 2) =>
    imUnit 0 + (t * y 0) • imUnit 1 + (t * y 1) • imUnit 2 with hP
  have hPc : ∀ y, (P y).re = 0 ∧ (P y).imI = 1 ∧ (P y).imJ = t * y 0 ∧ (P y).imK = t * y 1 :=
    fun y => by simp [hP, imUnit_coords, re_imUnit]
  have hP0 : ∀ y, P y ≠ 0 := fun y h => by simpa [h] using (hPc y).2.1
  have hP1 : ContDiff ℝ ∞ P := by simp only [hP]; fun_prop
  have hδc : ContDiff ℝ ∞ (latDisc t) :=
    ((hP1.norm ℝ hP0).inv fun y => norm_ne_zero_iff.2 (hP0 y)).smul hP1
  have hbound : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 → P y ∈ ball (imUnit 0) η := fun y hy => by
    rw [mem_ball, dist_eq_norm, show P y - imUnit 0 = (t * y 0) • imUnit 1 + (t * y 1) • imUnit 2 by
      simp [hP]; abel]
    refine (norm_add_le _ _).trans_lt ?_
    have h : ∀ i, |y i| ≤ 1 := fun i => (PiLp.norm_apply_le y i).trans hy
    simp only [norm_smul, norm_imUnit, Real.norm_eq_abs, mul_one, abs_mul, abs_of_pos ht]
    nlinarith [h 0, h 1]
  have hd : IsSplitDisc (latDisc t) := ⟨hδc, fun y _ => norm_smul_inv_norm (hP0 y),
    fun y hy => hball _ (hbound y hy), fun y hy hy0 hmem => by
      have hc' : latDisc t y ∈ splitArcLink.complement := by
        refine mem_complement_splitArcLink_iff.2 ⟨norm_smul_inv_norm (hP0 y), fun h => ?_,
          fun h => hy0 ?_⟩
        · have : (latDisc t y).re = 0 := by
            show (‖P y‖⁻¹ • P y).re = 0
            simp [(hPc y).1]
          rw [this] at h
          norm_num at h
        · have hk : ‖P y‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hP0 y))
          have h1 : (‖P y‖⁻¹ • P y).imJ = 0 := h.1
          have h2 : (‖P y‖⁻¹ • P y).imK = 0 := h.2.1
          simp [(hPc y).2.2.1, hk, ht.ne'] at h1
          simp [(hPc y).2.2.2, hk, ht.ne'] at h2
          ext i
          fin_cases i
          · simpa using h1
          · simpa using h2
      exact hc'.2 hmem⟩
  have h0 : latDisc t 0 = toQuaternion (splitArcLink.arcCoe (1 / 2)) := by
    rw [← hI0]
    simp [latDisc, norm_imUnit]
  have hloop : (fun τ => latDisc t !₂[Real.cos τ, Real.sin τ]) = latLoop r := by
    funext τ
    set p := imUnit 0 + (t * Real.cos τ) • imUnit 1 + (t * Real.sin τ) • imUnit 2
    have e : p = (Real.cos r)⁻¹ • latLoop r τ := by
      simp only [p, latLoop, htdef, Real.tan_eq_sin_div_cos, smul_add, smul_smul]
      rw [inv_mul_cancel₀ hcr.ne', one_smul]
      simp only [div_eq_inv_mul, mul_assoc]
    show ‖p‖⁻¹ • p = _
    rw [e, norm_smul, norm_latLoop, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hcr, inv_inv,
      smul_smul, mul_inv_cancel₀ hcr.ne', one_smul]
  rw [← hloop]
  refine hd.holonomyAround_arc (s := 1 / 2) ⟨by norm_num, by norm_num⟩ h0 ?_
  have hK : HasFDerivAt (latDisc t) (fderiv ℝ (latDisc t) 0) 0 :=
    (hδc.differentiable (by simp) 0).hasFDerivAt
  have hcomp : ∀ y : EuclideanSpace ℝ (Fin 2), (fderiv ℝ (latDisc t) 0 y).imJ = t * y 0 ∧
      (fderiv ℝ (latDisc t) 0 y).imK = t * y 1 ∧ (fderiv ℝ (latDisc t) 0 y).re = 0 := by
    intro y
    have hl : HasDerivAt (fun s : ℝ => s • y) y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
    have h1 : HasDerivAt (fun s : ℝ => latDisc t (s • y)) (fderiv ℝ (latDisc t) 0 y) 0 :=
      hK.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ y).symm
    have hp : HasDerivAt (fun s : ℝ => P (s • y))
        ((t * y 0) • imUnit 1 + (t * y 1) • imUnit 2) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (t * y 0)).smul_const (imUnit 1)).const_add
        (imUnit 0)).add (((hasDerivAt_id (0 : ℝ)).mul_const (t * y 1)).smul_const (imUnit 2))
      simp only [id_eq, one_mul] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [hP, mul_left_comm]
    have hk : DifferentiableAt ℝ (fun s : ℝ => ‖P (s • y)‖⁻¹) 0 :=
      (hp.differentiableAt.norm ℝ (hP0 _)).inv (norm_ne_zero_iff.2 (hP0 _))
    have h2 := h1.unique (hk.hasDerivAt.smul hp)
    rw [h2]
    simp [hP, norm_imUnit, imUnit_coords, re_imUnit]
  rw [show deriv splitArcLink.arcCoe (1 / 2) = _ from (hasDerivAt_splitArc (1 / 2)).deriv,
    Fintype.linearIndependent_iff]
  intro g hg
  have hJ := congrArg (fun q : ℍ[ℝ] => q.imJ) hg
  have hK' := congrArg (fun q : ℍ[ℝ] => q.imK) hg
  have hR := congrArg (fun q : ℍ[ℝ] => q.re) hg
  simp [Fin.sum_univ_three, toQuaternion_coords, hcomp, hmid, ht.ne'] at hJ hK' hR
  intro i
  fin_cases i
  · exact hJ
  · exact hK'
  · exact hR.resolve_right fun h => by linarith [splitSpeed_pos]

/-- The cone metric of the defining function is bounded on the great sphere `x₀ = 0`. -/
theorem coneMetric_splitFn_diag_le {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h0 : x.re = 0) (a : Fin 3) :
    coneMetric splitFn x a a ≤ 4 := by
  set w : ℍ[ℝ] →L[ℝ] ℂ := (innerSL ℝ (1 : ℍ[ℝ])).smulRight (1 : ℂ) +
    (innerSL ℝ (imUnit 2)).smulRight Complex.I
  have hw : ∀ y : ℍ[ℝ], w y = ⟨y.re, y.imK⟩ := fun y => by
    apply Complex.ext <;> simp [w, inner_eq_components, imUnit_coords, re_imUnit]
  have hwn : ∀ y : ℍ[ℝ], ‖w y‖ ≤ ‖y‖ := fun y => by
    rw [hw, Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (norm_nonneg y)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq ‖y‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg y.imI, sq_nonneg y.imJ]
  have hd : HasFDerivAt splitFn ((2 * w x) • w) x := by
    have h : splitFn = fun y => w y ^ 2 - 9 / 25 := funext fun y => by rw [hw]; rfl
    rw [h]
    refine (((w.hasFDerivAt (x := x)).pow 2).sub_const (9 / 25)).congr_fderiv ?_
    ext v
    simp
  have hfd : ‖frameDeriv a splitFn x‖ ≤ 2 := by
    rw [frameDeriv_eq_of_hasFDerivAt a hd, smul_apply, smul_eq_mul,
      norm_mul, norm_mul, Complex.norm_two]
    have h1 := hwn x
    have h2 := hwn (x * imUnit a)
    rw [norm_mul, hx, norm_imUnit, one_mul] at h2
    rw [hx] at h1
    nlinarith [norm_nonneg (w x), norm_nonneg (w (x * imUnit a))]
  have hz : 9 / 25 ≤ ‖splitFn x‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp [splitFn, h0, sq]
    rw [abs_of_nonpos (by nlinarith [mul_self_nonneg x.imK])]
    nlinarith [mul_self_nonneg x.imK]
  have hval : coneMetric splitFn x a a = 1 + ‖frameDeriv a splitFn x‖ ^ 2 / (4 * ‖splitFn x‖) := by
    simp only [coneMetric, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hval]
  have : ‖frameDeriv a splitFn x‖ ^ 2 / (4 * ‖splitFn x‖) ≤ 2 ^ 2 / (4 * (9 / 25)) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hfd 2) (by positivity)
      (by linarith)
  linarith

/-- The configuration space of the split link with its arc contains no flat connection, for the
cone metric scaled by a bounded function. -/
theorem not_flat_of_mem_configurationSpace_smul {r : ℍ[ℝ] → ℝ} {R : ℝ} (h0 : ∀ x, 0 < r x)
    (hR : ∀ x, r x ≤ R) (hB : B ∈ configurationSpace splitArcLink.complement
      (fun x => r x • coneMetric splitFn x) splitModel) :
    ¬ ∀ a, ∀ x ∈ splitArcLink.complement, curvatureForm B a x = 0 := by
  intro hflat
  obtain ⟨-, hb, hbre, hbd⟩ := hB
  have hre : ∀ a, ∀ x ∈ splitArcLink.complement, (B a x).re = 0 := fun a x hx => by
    have h := (hbre x hx).2 a
    simpa [re_splitModel] using h
  have hsm : ∀ a, SmoothOn (B a) splitArcLink.complement := fun a =>
    (ContDiffOn.add (hb a) (smoothOn_splitModel a)).congr fun y _ => by simp
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ splitArcLink.complement,
      pairNorm (coneMetric splitFn) (0, B - splitModel) x ≤ C := by
    obtain ⟨C, hC⟩ := hbd 0
    refine ⟨Real.sqrt R * C, fun x hx => ?_⟩
    have h1 := hC x hx
    have h2 : pairNorm (coneMetric splitFn) (0, B - splitModel) x = Real.sqrt (r x) *
        pairNorm (fun x => r x • coneMetric splitFn x) (0, B - splitModel) x := by
      have h3 : (r x • coneMetric splitFn x)⁻¹ = (r x)⁻¹ • (coneMetric splitFn x)⁻¹ :=
        Matrix.inv_smul' _ (Units.mk0 _ (h0 x).ne') (posDef_coneMetric splitFn x).det_pos.ne'.isUnit
      simp only [pairNorm, h3, ← Real.sqrt_mul (h0 x).le]
      simp [Finset.mul_sum, ← mul_assoc, (h0 x).ne']
    rw [h2]
    exact mul_le_mul (Real.sqrt_le_sqrt (hR x)) h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨r₀, hr₀, hmodel⟩ := exists_holonomyAround_splitModel_latLoop
  set K := 2 * π * (3 * (|C| * 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  set r := min (min (r₀ / 2) (1 / (K + 1))) 1 with hrdef
  have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hr0 : r < r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrK : r * (K + 1) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hrπ : r ≤ π := (min_le_right _ _).trans (by linarith [Real.two_le_pi])
  have hI : r ∈ Set.Ioo 0 (2 * π) := ⟨hr, by linarith [Real.pi_pos]⟩
  have hone := re_holonomyAround_latLoop_of_flat hsm hre hflat ⟨hr, hrπ⟩
  set c := latLoop r with hcdef
  have hsin : |Real.sin r| ≤ r := by
    simpa [abs_of_pos hr] using Real.abs_sin_le_abs (x := r)
  have hspeed : ∀ τ, ‖deriv c τ‖ ≤ r := fun τ => by
    have d1 : HasDerivAt (latLoop r) ((Real.sin r * -Real.sin τ) • imUnit 1 +
        (Real.sin r * Real.cos τ) • imUnit 2) τ :=
      ((((Real.hasDerivAt_cos τ).const_mul _).smul_const (imUnit 1)).const_add _).add
        (((Real.hasDerivAt_sin τ).const_mul _).smul_const (imUnit 2))
    rw [hcdef, d1.deriv]
    refine le_trans (le_of_eq ?_) hsin
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), sq ‖_‖,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imUnit_coords, re_imUnit]
    congr 1
    linear_combination Real.sin r ^ 2 * Real.sin_sq_add_cos_sq τ
  have hdiff : ∀ τ, ‖alongCurve B c τ - alongCurve splitModel c τ‖ ≤ 3 * (|C| * 2) * r := fun τ => by
    rw [show alongCurve B c τ - alongCurve splitModel c τ = alongCurve (B - splitModel) c τ by
      simp only [alongCurve, Pi.sub_apply, smul_sub]; abel]
    refine (norm_alongCurve_le (norm_latLoop r τ) (C := |C| * 2) fun a => ?_).trans ?_
    · refine (norm_snd_le_pairNorm (posDef_coneMetric splitFn _) (0, B - splitModel) a).trans ?_
      rw [mul_comm |C|]
      refine mul_le_mul ?_ ((hC _ (latLoop_mem hI τ)).trans (le_abs_self C)) (Real.sqrt_nonneg _)
        zero_le_two
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt
        (coneMetric_splitFn_diag_le (norm_latLoop r τ) (latLoop_coords r τ).1 a)
    · rw [mul_assoc (3 : ℝ) (|C| * 2) r]
      gcongr
      exact hspeed τ
  have hcont : ∀ A : Form, (∀ a, SmoothOn (A a) splitArcLink.complement) →
      Continuous (alongCurve A c) := fun A hA => by
    have hA' : ∀ a, Continuous fun τ => A a (c τ) := fun a => by
      have h : ∀ τ, ContinuousAt (fun τ => A a (‖c τ‖⁻¹ • c τ)) τ := fun τ =>
        ((hA a).contDiffAt_radial splitArcLink.isClosed_singularSet.isOpen_compl
          splitArcLink.complement_eq_inter (latLoop_mem hI τ)).continuousAt.comp
          (f := c) (by simp only [hcdef]; unfold latLoop; fun_prop)
      refine (continuous_iff_continuousAt.2 h).congr fun τ => ?_
      simp [hcdef, norm_latLoop]
    simp only [funext (alongCurve_latLoop (B := A) r), hcdef]
    have hY : ∀ a, Continuous fun τ => latY r τ a := fun a => by
      fin_cases a <;> simp [latY] <;> fun_prop
    exact (((hY 0).smul (hA' 0)).add ((hY 1).smul (hA' 1))).add ((hY 2).smul (hA' 2))
  have hsol : ∀ A : Form, (∀ a, SmoothOn (A a) splitArcLink.complement) →
      ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ (∀ τ, HasDerivAt u (-(alongCurve A c τ) * u τ) τ) ∧
        holonomyAround A c = u (2 * π) := fun A hA => by
    have hp : Function.Periodic (alongCurve A c) (2 * π) := fun τ => by
      simp [hcdef, alongCurve_latLoop, latY, latLoop]
    obtain ⟨M, hM⟩ := (hp.compact_of_continuous (by positivity)
      (hcont A hA)).exists_bound_of_continuousOn continuousOn_id
    have hγ : Continuous (Function.uncurry fun t (_ : Unit) => alongCurve A c t) :=
      (hcont A hA).comp continuous_fst
    have hM' : ∀ t, ‖alongCurve A c t‖ ≤ M := fun t => hM _ (Set.mem_range_self t)
    let u : ℝ → ℍ[ℝ] := fun t => seriesTransport (fun t (_ : Unit) => alongCurve A c t) 1 t ()
    have hu0 : u 0 = 1 := seriesTransport_zero _ _
    have hud : ∀ t, HasDerivAt u (-(alongCurve A c t) * u t) t := fun t => by
      have h := hasDerivAt_seriesTransport hγ (y := ()) hM' 1 t
      rwa [one_smul] at h
    exact ⟨u, hu0, hud, holonomyAround_eq_of_solution (fun t _ => hM' t) hu0 hud⟩
  obtain ⟨u, hu0, hu, hhu⟩ := hsol splitModel smoothOn_splitModel
  obtain ⟨v, hv0, hv, hhv⟩ := hsol B hsm
  have hαre : ∀ τ, (alongCurve splitModel c τ).re = 0 := fun τ => by
    simp [alongCurve, re_splitModel]
  have hβre : ∀ τ, (alongCurve B c τ).re = 0 := fun τ => by
    simp [alongCurve, hre _ _ (latLoop_mem hI τ), hcdef]
  have hle := norm_solution_sub_le hαre hβre hu0 hu hv0 hv hdiff
  rw [← hhu, ← hhv, hcdef, hmodel r ⟨hr, hr0⟩] at hle
  have hv1 : ‖holonomyAround B (latLoop r)‖ = 1 :=
    norm_holonomyAround_of_re_eq_zero fun τ _ => hβre τ
  have heq : holonomyAround B (latLoop r) = 1 := by
    set q := holonomyAround B (latLoop r)
    have e : ‖q‖ * ‖q‖ = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rw [hv1, hone] at e
    ext <;> simp [hone] <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  rw [heq, sub_neg_eq_add, show (1 : ℍ[ℝ]) + 1 = ((2 : ℝ) : ℍ[ℝ]) by
    ext <;> simp; norm_num, Quaternion.norm_coe] at hle
  norm_num at hle
  rw [hK] at hrK
  nlinarith

/-- The configuration space of the split link with its arc contains no flat connection. -/
theorem not_flat_of_mem_configurationSpace_splitModel
    (hB : B ∈ configurationSpace splitArcLink.complement (coneMetric splitFn) splitModel) :
    ¬ ∀ a, ∀ x ∈ splitArcLink.complement, curvatureForm B a x = 0 :=
  not_flat_of_mem_configurationSpace_smul (r := fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
    (by simpa using hB)

end SingularInstanton
