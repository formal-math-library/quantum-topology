/-
Parallel sections and the stabiliser of an `SU(2)`-connection, on any manifold.
-/
import Canon.Lemmas.Gauge.LocallyConstant

/-!
# Parallel sections and the stabiliser of an `SU(2)`-connection

Let `A` be an `SU(2)`-connection on a manifold `M`, connected or not, and let `f` be a function
with values in `su(2)` and `df = f A - A f`, that is a parallel section of the adjoint bundle.
The square `f²` is the scalar matrix `-|f|²`, and it is locally constant.  Hence
`(1 + f) / √(1 + |f|²)` is a gauge transformation fixing `A`, with values different from `1` and
`-1` wherever `f` does not vanish.  It follows that the gauge transformations fixing `A` all have
central values exactly when the cohomology of degree zero of `A` vanishes.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open SU2Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A function `f` with values in `su(2)` and `df = f A - A f` has a locally constant square. -/
theorem isLocallyConstant_mul_self_of_deriv_eq
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (f : M → Matrix (Fin 2) (Fin 2) ℂ) (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ f)
    (hmem : ∀ x, f x ∈ su2)
    (hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) =
        f x * A x ![v] - A x ![v] * f x) :
    IsLocallyConstant fun z => f z * f z := by
  have hmul : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun z => f z * f z) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp_contMDiff (hf.prodMk_space hf)
  have hsmooth : Manifold.IsSmoothForm I (fun z : M => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace I z) (Fin 0) (f z * f z)) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff _).mpr hmul
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  refine Manifold.eventually_eq_of_extDeriv_eq_zero hsmooth ?_ x
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have hfz : HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z) :=
    ((hf z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hm : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun z => f z * f z) z = _ :=
    (hfz.mul' hfz).mfderiv
  rw [hv, Manifold.extDeriv_constOfIsEmpty_apply (fun z => f z * f z) z
    ((hmul z).mdifferentiableAt (by simp)) (v 0), hm]
  change f z * NormedSpace.fromTangentSpace (f z)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z (v 0)) +
    NormedSpace.fromTangentSpace (f z)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f z (v 0)) * f z = 0
  rw [hd z (v 0)]
  obtain ⟨a, b, c, habc⟩ := mem_su2_iff_exists.mp (hmem z)
  have hsq := su2Mat_mul_self a b c
  rw [← habc] at hsq
  calc f z * (f z * A z ![v 0] - A z ![v 0] * f z) + (f z * A z ![v 0] - A z ![v 0] * f z) * f z
      = f z * f z * A z ![v 0] - A z ![v 0] * (f z * f z) := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
    _ = 0 := by
        rw [hsq]
        simp

/-- For real numbers with `s² (1 + a² + b² + c²) = 1`, the matrix `s (1 + su2Mat a b c)` lies in
`SU(2)`: it is the unit quaternion `s (1 + a i + b j + c k)`. -/
theorem smul_one_add_su2Mat_mem_specialUnitaryGroup {s a b c : ℝ}
    (h : s * s * (1 + (a * a + b * b + c * c)) = 1) :
    s • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat a b c) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_fin_two_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [su2Mat]
  · simp [su2Mat]
    ring
  · simp only [su2Mat, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), zero_add]
    rw [← Complex.ofReal_add]
    have : Complex.normSq (s • ((1 : ℂ) + (a : ℂ) * Complex.I)) +
        Complex.normSq (s • ((b : ℂ) + (c : ℂ) * Complex.I)) =
          s * s * (1 + (a * a + b * b + c * c)) := by
      simp [Complex.normSq_apply]
      ring
    rw [this, h]
    simp

/-- A non-zero function `f` with values in `su(2)` and `df = f A - A f` gives a gauge
transformation that fixes the `SU(2)`-connection `A` and is neither `1` nor `-1` at a point where
`f` does not vanish, namely `(1 + f) / √(1 + |f|²)`.  The manifold need not be connected. -/
theorem GaugeTransformation.exists_carries_self_of_deriv_eq_of_ne
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (f : M → Matrix (Fin 2) (Fin 2) ℂ) (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ f)
    (hmem : ∀ x, f x ∈ su2)
    (hd : ∀ (x : M) (v : TangentSpace I x),
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) =
        f x * A x ![v] - A x ![v] * f x) (x₀ : M) (h0 : f x₀ ≠ 0) :
    ∃ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      g.Carries A A ∧ g x₀ ≠ 1 ∧ g x₀ ≠ -1 := by
  -- the squared length of `f`, read off the square of `f`, and the normalising factor
  set N : M → ℝ := fun z => -((f z * f z) 0 0).re with hN
  set s : M → ℝ := fun z => (Real.sqrt (1 + N z))⁻¹ with hs
  have hNeq : ∀ z (a b c : ℝ), f z = su2Mat a b c → N z = a * a + b * b + c * c := by
    intro z a b c hz
    simp only [hN, hz, su2Mat_mul_self, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.real_smul, mul_one, Complex.ofReal_re, neg_neg]
  have hNnonneg : ∀ z, 0 ≤ N z := by
    intro z
    obtain ⟨a, b, c, hz⟩ := mem_su2_iff_exists.mp (hmem z)
    rw [hNeq z a b c hz]
    nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  have hss : ∀ z, s z * s z * (1 + N z) = 1 := by
    intro z
    have hpos : 0 < 1 + N z := by linarith [hNnonneg z]
    have h1 : Real.sqrt (1 + N z) * Real.sqrt (1 + N z) = 1 + N z := Real.mul_self_sqrt hpos.le
    have h2 : Real.sqrt (1 + N z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc s z * s z * (1 + N z)
        = (Real.sqrt (1 + N z))⁻¹ * (Real.sqrt (1 + N z))⁻¹ *
            (Real.sqrt (1 + N z) * Real.sqrt (1 + N z)) := by rw [h1]
      _ = 1 := by field_simp
  have hsne : ∀ z, s z ≠ 0 := fun z hz => by
    have := hss z
    rw [hz] at this
    simp at this
  have hsloc : IsLocallyConstant s :=
    (isLocallyConstant_mul_self_of_deriv_eq A f hf hmem hd).comp
      fun X : Matrix (Fin 2) (Fin 2) ℂ => (Real.sqrt (1 + -(X 0 0).re))⁻¹
  have hmemG : ∀ z, s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro z
    obtain ⟨a, b, c, hz⟩ := mem_su2_iff_exists.mp (hmem z)
    rw [hz]
    apply smul_one_add_su2Mat_mem_specialUnitaryGroup
    rw [← hNeq z a b c hz]
    exact hss z
  -- near each point the map is `s x • (1 + f)` with the factor `s x` frozen
  have hev : ∀ x : M, (fun z => s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z)) =ᶠ[nhds x]
      fun z => s x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s x • f z := by
    intro x
    filter_upwards [(IsLocallyConstant.iff_eventually_eq s).mp hsloc x] with z hz
    rw [hz, smul_add]
  have hfrozen : ∀ x : M, mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun z => s x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s x • f z) x =
      s x • mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x := by
    intro x
    have hfx : HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x) :=
      ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 := ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
      (s x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) x).add (hfx.const_smul (s x))).mfderiv
    exact h1.trans (zero_add _)
  have hsmooth : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z)) := by
    intro x
    have hc : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun z => s x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s x • f z) :=
      contMDiff_const.add
        (((s x • ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℂ)).contMDiff).comp hf)
    exact (hc x).congr_of_eventuallyEq (hev x)
  let g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun z => s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z)
      smooth' := hsmooth
      mem' := hmemG
      isUnit' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (hmemG x)).1
      inverse_mem' := fun x => (isUnit_and_inverse_mem_specialUnitaryGroup (hmemG x)).2 }
  have hvec : ∀ z, vecPart (g z) = s z • f z := by
    intro z
    change vecPartLinear (s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z)) = _
    rw [map_smul, map_add]
    change s z • (vecPart 1 + vecPart (f z)) = _
    have h1 : vecPart (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [vecPart, su2Mat_eq_zero_iff]
      simp
    rw [h1, zero_add, vecPart_of_mem_su2 (hmem z)]
  have hne : vecPart (g x₀) ≠ 0 := by
    rw [hvec x₀]
    exact smul_ne_zero (hsne x₀) h0
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [GaugeTransformation.carries_self_iff g A fun y =>
      isUnit_of_mem_specialUnitaryGroup (hmemG y)]
    intro x v
    have hm : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z)) x =
        s x • mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x := by
      rw [(hev x).mfderiv_eq]
      exact hfrozen x
    change NormedSpace.fromTangentSpace (s x • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f x))
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => s z • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f z)) x v) =
        s x • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f x) * A x ![v] -
          A x ![v] * s x • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + f x)
    rw [hm]
    change s x • NormedSpace.fromTangentSpace (f x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) = _
    rw [hd x v, smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add, one_mul, mul_one,
      add_sub_add_left_eq_sub]
  · intro h1
    exact hne ((vecPart_eq_zero_iff ⟨g x₀, g.mem' x₀⟩).mpr (Or.inl h1))
  · intro h1
    exact hne ((vecPart_eq_zero_iff ⟨g x₀, g.mem' x₀⟩).mpr (Or.inr h1))

/-- Every gauge transformation fixing the `SU(2)`-connection `A` has its values in the centre of
`SU(2)` exactly when the cohomology of degree zero of `A` vanishes.  The manifold need not be
connected. -/
theorem GaugeTransformation.forall_carries_self_central_iff_subsingleton
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    (∀ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), g.Carries A A →
      ∀ x : M, ∀ h ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, g x * h = h * g x) ↔
      Subsingleton (A.twistedCohomology 0) := by
  constructor
  · intro hirr
    rw [Connection.subsingleton_twistedCohomology_zero_iff_function]
    intro f hf hmem hd x₀
    by_contra h0
    have hmem' : ∀ x, f x ∈ su2 := fun x => by
      have := hmem x
      rwa [span_lieAlgebra_specialUnitaryGroup_two] at this
    obtain ⟨g, hg, h1, h2⟩ :=
      GaugeTransformation.exists_carries_self_of_deriv_eq_of_ne A f hf hmem' hd x₀ h0
    rcases (forall_commute_specialUnitaryGroup_iff (g.mem' x₀)).mp (hirr g hg x₀) with h | h
    · exact h1 h
    · exact h2 h
  · intro hs g hg x
    exact (forall_commute_specialUnitaryGroup_iff (g.mem' x)).mpr
      (GaugeTransformation.eq_one_or_neg_one_of_subsingleton A hs g hg x)

end Gauge
