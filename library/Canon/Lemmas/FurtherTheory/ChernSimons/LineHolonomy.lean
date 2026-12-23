/-
Parallel transport around a square in a Hermitian line bundle with connection.
-/
import Canon.Lemmas.ChernSimons.PhaseTransport
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature

/-!
# Parallel transport around a square

Along a curve in the domain of a frame a parallel section has the coefficient `exp (-i ∫ θ)` times
the initial one. So transport along the lower and right sides of a square differs from transport
along the left and upper sides by `exp (2πi ∫∫ w)`, where `w` is `i/2π` times the curvature, and the
squares of all sizes at a point determine `w` there.

## Main results

* `FurtherTheory.ChernSimons.inner_frame_eq_exp`: the coefficient of a parallel section.
* `FurtherTheory.ChernSimons.parallel_square`: transport around a square.
* `FurtherTheory.ChernSimons.eq_of_exp_squareMean_eq`: the phases of all squares at a point
  determine the integrand.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ChernSimons

section Square

/-- The mean of a function over the square with corner zero and side `ε`. -/
def squareMean (g : ℝ × ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g (ε * s, ε * t)

/-- The mean is continuous in the side. -/
theorem continuous_squareMean {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (squareMean g) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, g (p.1 * p.2, p.1 * t) :=
    contDiff_intervalIntegral_of_contDiff (hg.comp
      (((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).prodMk
        ((contDiff_fst.comp contDiff_fst).mul contDiff_snd)))
  exact (contDiff_intervalIntegral_of_contDiff (ψ := fun ε s =>
    ∫ t in (0 : ℝ)..1, g (ε * s, ε * t)) h1).continuous

/-- The phases of the integrals over the squares of all sizes at a point determine the value
there. -/
theorem eq_of_exp_squareMean_eq {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ ε : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ε ^ 2 * squareMean f ε : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((ε ^ 2 * squareMean g ε : ℝ) : ℂ))) :
    f 0 = g 0 := by
  set F : ℝ → ℝ := fun ε => ε ^ 2 * (squareMean f ε - squareMean g ε) with hF
  have hint : ∀ ε : ℝ, F ε ∈ range ((↑) : ℤ → ℝ) := fun ε => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h ε)
    refine ⟨k, Complex.ofReal_injective ?_⟩
    have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    refine mul_left_cancel₀ hπ ?_
    simp only [F]
    push_cast at hk ⊢
    linear_combination -hk
  have hcont := (continuous_squareMean hf).sub (continuous_squareMean hg)
  have hzero : ∀ ε : ℝ, F ε = 0 := fun ε => by
    refine (isPreconnected_univ.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.2
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.discreteTopology)
      ((continuous_pow 2).mul hcont).continuousOn (fun x _ => hint x) (mem_univ ε)
      (mem_univ 0)).trans ?_
    simp
  have h0 : squareMean f 0 - squareMean g 0 = 0 :=
    congrFun (hcont.ext_on (dense_compl_singleton (0 : ℝ)) (g := fun _ => (0 : ℝ))
      continuous_const fun ε hε => (mul_eq_zero.1 (hzero ε)).resolve_left (pow_ne_zero 2 hε)) 0
  have e : ∀ k : ℝ × ℝ → ℝ, squareMean k 0 = k 0 := fun k => by
    simp only [squareMean, zero_mul, intervalIntegral.integral_const, sub_zero, one_smul]
    rfl
  rwa [e, e, sub_eq_zero] at h0

end Square

section Parallel

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {B : Manifold.HermitianLineConnection I M} {i : B.Index}

/-- Along a curve in the domain of a frame the coefficient of a parallel section is `exp (-i ∫ θ)`
times the initial one. -/
theorem inner_frame_eq_exp {γ : ℝ → M} (hγ : ∀ t, γ t ∈ B.domain i) {u : ∀ t, B.Line (γ t)}
    (hu : B.IsParallel γ u) {f : ℝ → ℝ} (hf : Continuous f)
    (hfγ : ∀ t, B.form i (γ t) ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)] = f t) (t : ℝ) :
    inner ℂ (B.frame i (γ t)) (u t) =
      Complex.exp (-Complex.I * ((∫ r in (0 : ℝ)..t, f r : ℝ) : ℂ)) *
        inner ℂ (B.frame i (γ 0)) (u 0) := by
  have hF : ∀ r, HasDerivAt (fun r => ((∫ x in (0 : ℝ)..r, f x : ℝ) : ℂ)) (f r : ℂ) r := fun r =>
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 r)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).ofReal_comp
  have hd : ∀ r, HasDerivAt (fun r => Complex.exp (Complex.I * ((∫ x in (0 : ℝ)..r, f x : ℝ) : ℂ)) *
      inner ℂ (B.frame i (γ r)) (u r)) 0 r := fun r => by
    refine (((hF r).const_mul Complex.I).cexp.mul (hu r i (hγ r))).congr_deriv ?_
    rw [hfγ]
    ring
  have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0
  simp only [intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul] at h
  rw [← h, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The coefficient determines a vector of a line. -/
theorem eq_of_inner_frame_eq {x : M} (hx : x ∈ B.domain i) {v v' : B.Line x}
    (h : inner ℂ (B.frame i x) v = inner ℂ (B.frame i x) v') : v = v' := by
  have h0 : B.frame i x ≠ 0 := fun h => by simpa [h] using B.norm_frame i x hx
  have hspan := (finrank_eq_one_iff_of_nonzero' (B.frame i x) h0).1 (B.finrank_line x)
  obtain ⟨c, rfl⟩ := hspan v
  obtain ⟨d, rfl⟩ := hspan v'
  rw [inner_smul_right, inner_smul_right] at h
  rw [mul_right_cancel₀ (inner_self_ne_zero.2 h0) h]

/-- **Transport around a square.** Along the lower and right sides it is `exp (2πi ∫∫ w)` times
that along the left and upper sides. -/
theorem parallel_square {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hw : B.HasCurvature w)
    {Γ : ℝ × ℝ → M} (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Γ) (hi : ∀ z, Γ z ∈ B.domain i)
    {ub : ∀ s, B.Line (Γ (s, 0))} {ur : ∀ t, B.Line (Γ (1, t))} {ul : ∀ t, B.Line (Γ (0, t))}
    {ut : ∀ s, B.Line (Γ (s, 1))} (hb : B.IsParallel (fun s => Γ (s, 0)) ub)
    (hr : B.IsParallel (fun t => Γ (1, t)) ur) (hl : B.IsParallel (fun t => Γ (0, t)) ul)
    (ht : B.IsParallel (fun s => Γ (s, 1)) ut) (h00 : ub 0 = ul 0) (h10 : ur 0 = ub 1)
    (h01 : ut 0 = ul 1) :
    ur 1 = Complex.exp (2 * Real.pi * Complex.I * ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      w (Γ (s, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (s, t) ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (s, t) ((0, 1) : ℝ × ℝ)] : ℝ) : ℂ)) • ut 1 := by
  let η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℝ) I Γ (B.form i)
  have hΓd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I Γ z := fun z => hΓ.mdifferentiableAt (by simp)
  have hη : ContDiff ℝ ∞ η := (Manifold.isSmoothForm_self_iff η).1
    (Manifold.isSmoothForm_of_forall_contDiffWithinAt fun z =>
      Manifold.contDiffWithinAt_formInChart_pullback (Filter.Eventually.of_forall fun z' => hΓ z')
        (B.contDiffWithinAt_form (hi z)))
  have hη' : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun z => η z ![v] := fun v =>
    (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![v]).contDiff.comp hη
  have hηa : ∀ z (v : ℝ × ℝ), η z ![v] = B.form i (Γ z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ z v] :=
    fun z v => congrArg (B.form i (Γ z)) (funext fun k => by fin_cases k; rfl)
  -- the connection form on the velocity of a side
  have hside : ∀ (c : ℝ → ℝ × ℝ) (v : ℝ × ℝ), (∀ t, HasDerivAt c v t) → ∀ t,
      B.form i (Γ (c t)) ![mfderiv 𝓘(ℝ, ℝ) I (fun s => Γ (c s)) t (1 : ℝ)] = η (c t) ![v] :=
    fun c v hc t => by
      rw [hηa]
      have h := (hΓd (c t)).hasMFDerivAt.comp t (hc t).hasFDerivAt.hasMFDerivAt
      refine congrArg (fun x => B.form i (Γ (c t)) ![x]) ?_
      refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace I (Γ (c t)) => L 1) h.mfderiv).trans ?_
      refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ (c t)) ?_
      exact one_smul ℝ v
  have hd : ∀ z, fderiv ℝ (fun z => η z ![((0, 1) : ℝ × ℝ)]) z (1, 0) -
      fderiv ℝ (fun z => η z ![((1, 0) : ℝ × ℝ)]) z (0, 1) =
      -(2 * Real.pi * w (Γ z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ z ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ z ((0, 1) : ℝ × ℝ)]) := fun z => by
    refine (Manifold.extDeriv_oneForm_apply (hη.differentiable (by simp) z) _ _).symm.trans ?_
    have h1 := Manifold.extDeriv_pullback_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) (f := Γ) (x := z)
      (Filter.Eventually.of_forall fun z' => hΓ z') (η := B.form i)
      ((B.contDiffWithinAt_form (hi z)).differentiableWithinAt (by simp))
    refine (congrArg (fun ζ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![(1, 0), (0, 1)]) h1).trans ?_
    have hv : (fun k => mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ z ((![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ) k)) =
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ z ((1, 0) : ℝ × ℝ),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I Γ z ((0, 1) : ℝ × ℝ)] := funext fun k => by fin_cases k <;> rfl
    refine (congrArg (Manifold.extDeriv I (B.form i) (Γ z)) hv).trans ?_
    rw [hw i (Γ z) (hi z)]
    rfl
  have hcurl := ChernSimons.SurfaceBundle.integral_curl (hη' (0, 1)) (hη' (1, 0))
  simp only [hd, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hcurl
  have hrow : ∀ r t : ℝ, HasDerivAt (fun s : ℝ => ((s, r) : ℝ × ℝ)) (1, 0) t := fun r t =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have hcol : ∀ r t : ℝ, HasDerivAt (fun s : ℝ => ((r, s) : ℝ × ℝ)) (0, 1) t := fun r t =>
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  have hqc : ∀ r, Continuous fun s : ℝ => η (s, r) ![((1, 0) : ℝ × ℝ)] := fun r =>
    (hη' (1, 0)).continuous.comp (continuous_id.prodMk continuous_const)
  have hpc : ∀ r, Continuous fun t : ℝ => η (r, t) ![((0, 1) : ℝ × ℝ)] := fun r =>
    (hη' (0, 1)).continuous.comp (continuous_const.prodMk continuous_id)
  have eb := inner_frame_eq_exp (fun _ => hi _) hb (hqc 0) (hside _ _ (hrow 0)) 1
  have er := inner_frame_eq_exp (fun _ => hi _) hr (hpc 1) (hside _ _ (hcol 1)) 1
  have el := inner_frame_eq_exp (fun _ => hi _) hl (hpc 0) (hside _ _ (hcol 0)) 1
  have et := inner_frame_eq_exp (fun _ => hi _) ht (hqc 1) (hside _ _ (hrow 1)) 1
  refine eq_of_inner_frame_eq (hi (1, 1)) ?_
  rw [inner_smul_right, er, et, h10, h01, eb, el, h00, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have h := congrArg (fun r : ℝ => -Complex.I * (r : ℂ)) hcurl
  push_cast at h ⊢
  linear_combination -h

end Parallel

end FurtherTheory.ChernSimons
