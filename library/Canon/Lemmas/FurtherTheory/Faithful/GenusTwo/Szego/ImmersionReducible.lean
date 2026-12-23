/-
The values of the Szegő kernel along a curve of reducible representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Immersion
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Reducible

/-!
# The Szegő kernel as an immersion of the reducible representations

On a surface of genus two, three values of the determinant of the Szegő kernel are functions of the
representation.  If their derivatives along a curve of representations into one torus vanish at a
representation that is not central, then so does the velocity of the curve.

## Main results

* `FurtherTheory.Faithful.Szego.deriv_eq_zero_of_values`: the immersion.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ComplexOrder ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {N M : Matrix (Fin 2) (Fin 2) ℂ}
  {F : ℝ → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℝ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ} {p q r : ℂ}

/-- A holomorphic function with real periods has no periods. -/
theorem eq_zero_of_real_periods (h : IsProperCocompact ι) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) {r : Γ → ℝ}
    (hr : ∀ γ, ∀ z ∈ upperHalfPlaneSet, f (moebius (ι γ) z) = r γ + f z) (γ : Γ) : r γ = 0 := by
  by_contra h0
  set g : ℂ → ℂ := fun z => exp (((Real.pi / r γ : ℝ) : ℂ) * f z * I) with hg
  have hgd : DifferentiableOn ℂ g upperHalfPlaneSet := ((hf.const_mul _).mul_const _).cexp
  have hinv : ∀ δ, ∀ z ∈ upperHalfPlaneSet, ‖g (moebius (ι δ) z)‖ = ‖g z‖ := fun δ z hz => by
    simp [hg, norm_exp, hr δ z hz, -ofReal_div]
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨γ₀, hγ₀⟩ := hcov I hI
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩ (hgd.continuousOn.mono hKU).norm
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hgd (hKU hz₀) fun z hz => by
      obtain ⟨δ, hδ⟩ := hcov z hz
      exact (hinv δ z hz).symm.le.trans (hmax hδ)
  have h1 : g (moebius (ι γ) I) = g I :=
    (hconst (moebius_mem (ι γ) hI)).trans (hconst hI).symm
  have h2 : g (moebius (ι γ) I) = -g I := by
    simp only [hg, hr γ I hI]
    rw [mul_add, add_mul, exp_add, ← ofReal_mul, div_mul_cancel₀ _ h0, exp_pi_mul_I, neg_one_mul]
  exact exp_ne_zero _ (self_eq_neg.1 (h1.symm.trans h2))

/-- A matrix that commutes with a regular matrix without trace is a combination of it and the unit
matrix. -/
theorem eq_smul_one_sub_smul (hN0 : N.trace = 0) (hNd : N.det ≠ 0) (hM : N * M = M * N) :
    M = (M.trace / 2) • 1 - ((N * M).trace / (2 * N.det)) • N := by
  have h0 : N 1 1 = -N 0 0 := by
    rw [Matrix.trace_fin_two] at hN0
    linear_combination hN0
  have e := fun i j => congrFun (congrFun hM i) j
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  rw [Matrix.det_fin_two, h0, mul_neg, ← sq] at hNd
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h0] at e00 e01 e10
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h0]
  fin_cases i <;> fin_cases j <;> simp [h0] <;> field_simp
  · linear_combination -N 0 1 * e10 - N 0 0 * e00
  · linear_combination -N 0 0 * e01 + N 0 1 * e00
  · linear_combination N 0 0 * e10 - N 1 0 * e00
  · linear_combination N 0 1 * e10 + N 0 0 * e00

/-- The triangles of the Szegő kernel commute with what commutes with the representation. -/
theorem mul_triangle_comm {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hN : ∀ γ, (ρ γ).1 * N = N * (ρ γ).1) (hp : p ∈ upperHalfPlaneSet)
    (hr : r ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) :
    N * triangle S p r q = triangle S p r q * N := by
  have e := fun {z w} hz hw => mul_eq_mul_of_commute (z := z) (w := w) hS h hfree hN hz hw
  rw [triangle, ← mul_assoc, ← mul_assoc, e hp hq, mul_assoc (S p q), e hq hr, mul_assoc,
    mul_assoc, e hr hp]
  simp only [mul_assoc]

/-- If all triangles are scalars, then the representation is central. -/
theorem exists_eq_smul_one_of_triangle {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0)
    (ht : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      ∃ c : ℂ, triangle S p r q = c • 1) (γ : Γ) : ∃ c : ℂ, (ρ γ).1 = c • 1 := by
  have hne := det_ne_zero_of_forall_or hS hp hcov
  have hc : ∀ b : Matrix (Fin 2) (Fin 2) ℂ, (ρ γ).1 * b = b * (ρ γ).1 := fun b => by
    have h1 := mul_eq_mul_of_triangle hS hS h hfree (fun _ _ _ _ => rfl) hp hr hcov
      (a := S p r * b * S r p) (fun q hq hn => by
        obtain ⟨c, hc⟩ := ht q hq hn
        rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]) γ
    rw [mul_mul_mul_eq hS hS h hfree hr hp rfl b, mul_smul_comm, smul_mul_assoc,
      det_comm hS h hfree hp hr] at h1
    exact smul_right_injective _ (mul_ne_zero hne hne) h1
  obtain ⟨c, hc'⟩ := Matrix.mem_range_scalar_of_commute_single fun i j _ =>
    (hc (Matrix.single i j 1)).symm
  exact ⟨c, by rw [← hc', Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- **If three values of the determinant are stationary along reducible representations, then so are
the triangles.** -/
theorem velocity_triangle_eq_zero (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t))
    (hs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w))
    (hF : ∀ γ, DifferentiableAt ℝ (fun t => (F t γ).1) 0) (hN0 : N.trace = 0) (hNd : N.det ≠ 0)
    (hN : ∀ᶠ t in 𝓝 0, ∀ γ, (F t γ).1 * N = N * (F t γ).1)
    (hc : ∃ γ, ∀ c : ℂ, (F 0 γ).1 ≠ c • 1) (hx : IsTriple ι x m)
    (hv : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S 0 p q).det ≠ 0 ∨ (S 0 q r).det ≠ 0)
    (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) (hq : q ∈ upperHalfPlaneSet)
    (hn : ∀ y ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) y ≠ q) :
    deriv (fun t => S t p q) 0 * S 0 q r * S 0 r p +
      S 0 p q * deriv (fun t => S t q r) 0 * S 0 r p +
        S 0 p q * S 0 q r * deriv (fun t => S t r p) 0 = 0 := by
  have hS0 := hS.self_of_nhds
  have hne := det_ne_zero_of_forall_or hS0 hp hcov
  have hpr : ∀ γ, moebius (ι γ) r ≠ p := fun γ he => hne (by simp [← he, hS0.orbit γ r hr])
  have hrp := forall_moebius_ne_comm hp hpr
  have hD := isVariation_deriv h hS hs hF
  set D : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z w => deriv (fun t => S t z w) 0 with hDdef
  set E : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    D p q * S 0 q r * S 0 r p + S 0 p q * D q r * S 0 r p + S 0 p q * S 0 q r * D r p with hE
  have hk : ∀ {z w}, z ∈ upperHalfPlaneSet → w ∈ upperHalfPlaneSet → (∀ γ, moebius (ι γ) w ≠ z) →
      HasDerivAt (fun t => S t z w) (D z w) 0 := fun {z w} hz hw hn =>
    hasDerivAt_kernel (hs z hz w hw hn)
  -- the triangles whose part without trace does not vanish
  have key : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      (N * triangle (S 0) p r q).trace ≠ 0 → E q = 0 := fun q hq hn h0 => by
    have hqp := forall_moebius_ne_comm hq (hn p (by simp))
    have hqr := hn r (by simp)
    have hT : HasDerivAt (fun t => triangle (S t) p r q) (E q) 0 := by
      have h1 := ((hk hp hq hqp).mul (hk hq hr hqr)).mul (hk hr hp hrp)
      rwa [add_mul] at h1
    have htr := hasDerivAt_trace_triangle h hfree hdim hS hx hv hp hr hne hbase hq hn
    have hd : ∀ {z w}, z ∈ upperHalfPlaneSet → w ∈ upperHalfPlaneSet →
        (∀ γ, moebius (ι γ) z ≠ w) → HasDerivAt (fun t => (S t z w).det) 0 0 :=
      fun {z w} hz hw hn => hasDerivAt_det h hfree hS hx hv hz hw hn
    have hNT : HasDerivAt (fun t => N * triangle (S t) p r q) (N * E q) 0 := hT.const_mul N
    have hcomm : N * E q = E q * N := hNT.unique ((hT.mul_const N).congr_of_eventuallyEq <| by
      filter_upwards [hS, hN] with t ht hNt
      exact mul_triangle_comm ht h hfree hNt hp hr hq)
    have hE0 : (E q).trace = 0 := ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt 0 hT).unique htr
    have hsq : HasDerivAt (fun t => (N * triangle (S t) p r q).trace ^ 2) 0 0 := by
      have h1 := ((htr.pow 2).sub ((((hd hp hq (hn p (by simp))).mul
        (hd hq hr (forall_moebius_ne_comm hq hqr))).mul (hd hr hp hpr)).const_mul 4)).const_mul
          (-N.det)
      refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hS, hN] with t ht hNt
      rw [trace_mul_sq hN0 (mul_triangle_comm ht h hfree hNt hp hr hq), discriminant_eq,
        det_triangle]
      rfl
    have hNt : HasDerivAt (fun t => (N * triangle (S t) p r q).trace) (N * E q).trace 0 :=
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hNT
    have h3 : (N * E q).trace = 0 := by simpa [h0] using (hNt.pow 2).unique hsq
    rw [eq_smul_one_sub_smul hN0 hNd hcomm, hE0, h3]
    simp
  -- there are such triangles near every point
  obtain ⟨v, hvd, hvt⟩ := exists_differential_triangle hS0 hS0 h hfree hp hr hpr
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.mulLeft ℂ N)) 0 (by simp [hN0])
  have hva := analyticOnNhd_of_mem hvd
  have hev : ∀ᶠ y in 𝓝[≠] q, v y ≠ 0 := by
    by_contra h0
    have h1 := hva.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected hq (not_eventually.1 h0 |>.mono fun _ => not_not.1)
    obtain ⟨γ, hγ⟩ := hc
    refine (exists_eq_smul_one_of_triangle hS0 h hfree hp hr hcov (fun y hy hyn => ?_) γ).elim hγ
    have h2 : (N * triangle (S 0) p r y).trace = 0 := by
      simpa using ((hvt y hy).2 hyn).symm.trans (h1 hy)
    refine ⟨(triangle (S 0) p r y).trace / 2, ?_⟩
    conv_lhs => rw [eq_smul_one_sub_smul hN0 hNd
      (mul_triangle_comm hS0 h hfree hN.self_of_nhds hp hr hy), h2]
    simp
  have hqp := forall_moebius_ne_comm hq (hn p (by simp))
  have hqr := hn r (by simp)
  have hcont : ContinuousAt E q := by
    have h1 := hS0.analyticAt_right h hp hq hqp
    have h2 := hS0.analyticAt_left h hq hr hqr
    have h3 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ i j, AnalyticAt ℂ (fun _ => M i j) q :=
      fun M i j => analyticAt_const
    exact (analyticAt_matrix fun i j =>
      ((analyticAt_mul (analyticAt_mul (hD.analyticAt_right p hp q hq hqp) h2) (h3 _) i j).add
        (analyticAt_mul (analyticAt_mul h1 (hD.analyticAt_left q hq r hr hqr)) (h3 _) i j)).add
          (analyticAt_mul (analyticAt_mul h1 h2) (h3 _) i j)).continuousAt
  change E q = 0
  refine tendsto_nhds_unique (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {q}ᶜ)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hev, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hq),
    nhdsWithin_le_nhds (eventually_forall_moebius_ne (F := {p, r}) h (forall_mem_pair hp hr) hq hn)]
    with y hy hyU hyn
  exact (key y hyU hyn fun h0 => hy (((hvt y hyU).2 hyn).trans (by simpa using h0))).symm

/-- **Three values of the determinant of the Szegő kernel are an immersion of the reducible
representations**, off the central ones. -/
theorem deriv_eq_zero_of_values (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t))
    (hs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w))
    (hF : ∀ γ, DifferentiableAt ℝ (fun t => (F t γ).1) 0) (hN0 : N.trace = 0) (hNd : N.det ≠ 0)
    (hN : ∀ᶠ t in 𝓝 0, ∀ γ, (F t γ).1 * N = N * (F t γ).1)
    (hc : ∃ γ, ∀ c : ℂ, (F 0 γ).1 ≠ c • 1) (hx : IsTriple ι x m)
    (hv : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0) (γ : Γ) :
    deriv (fun t => (F t γ).1) 0 = 0 := by
  obtain ⟨p, hp, r, hr, hcov, hbase⟩ := exists_pair hS.self_of_nhds h hdim
  have hD := isVariation_deriv h hS hs hF
  obtain ⟨H, hH, hHγ⟩ := hD.exists_primitive hS.self_of_nhds h hfree hp hr hcov (a := 0)
    fun q hq hn => by
      rw [zero_mul, mul_zero, sub_zero, velocity_triangle_eq_zero h hfree hdim hS hs hF hN0 hNd hN
        hc hx hv hp hr hcov hbase hq hn]
  set X : Γ → Matrix (Fin 2) (Fin 2) ℂ := fun γ =>
    deriv (fun t => (F t γ).1) 0 * star (F 0 γ).1 with hX
  have hXs : ∀ γ, star (X γ) = -X γ := fun γ => by
    have h1 := hD.mul_star_add γ
    rw [hX, star_mul, star_star]
    exact eq_neg_of_add_eq_zero_right h1
  have hu : ∀ δ, star (F 0 δ).1 * (F 0 δ).1 = 1 := fun δ =>
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (F 0 δ).2).1
  have hu' : ∀ δ, (F 0 δ).1 * star (F 0 δ).1 = 1 := fun δ =>
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (F 0 δ).2).1
  have hNF := hN.self_of_nhds
  -- the velocity commutes with the representation
  have hNX : N * X γ = X γ * N := by
    have h1 : N * deriv (fun t => (F t γ).1) 0 = deriv (fun t => (F t γ).1) 0 * N :=
      ((hF γ).hasDerivAt.const_mul N).unique (((hF γ).hasDerivAt.mul_const N).congr_of_eventuallyEq
        (hN.mono fun t ht => (ht γ).symm))
    have h2 : N * star (F 0 γ).1 = star (F 0 γ).1 * N := by
      calc N * star (F 0 γ).1 = star (F 0 γ).1 * ((F 0 γ).1 * N) * star (F 0 γ).1 := by
            rw [← mul_assoc, hu, one_mul]
        _ = star (F 0 γ).1 * N := by rw [hNF, mul_assoc, mul_assoc, hu', mul_one]
    rw [hX, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  have hXF : ∀ δ, (F 0 δ).1 * X γ = X γ * (F 0 δ).1 := fun δ => by
    rw [eq_smul_one_sub_smul hN0 hNd hNX, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, hNF, mul_one, one_mul]
  have hreal : ∀ δ, (((X γ * X δ).trace.re : ℝ) : ℂ) = (X γ * X δ).trace := fun δ => by
    refine conj_eq_iff_re.1 ?_
    rw [← star_def, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hXs,
      hXs, neg_mul_neg, Matrix.trace_mul_comm]
  have h0 : (X γ * X γ).trace.re = 0 := by
    refine eq_zero_of_real_periods h (f := fun q => (X γ * H q).trace)
      (r := fun δ => (X γ * X δ).trace.re) (fun q hq => ?_) (fun δ q hq => ?_) γ
    · exact (analyticAt_linear (hH q hq) ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp
        (LinearMap.mulLeft ℂ (X γ)))).differentiableAt.differentiableWithinAt
    · rw [hreal, hHγ δ q hq, mul_add, Matrix.trace_add]
      congr 1
      rw [← mul_assoc, ← mul_assoc, ← hXF, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hu,
        one_mul]
  have h1 : X γ = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← Matrix.star_eq_conjTranspose, hXs,
      neg_mul, Matrix.trace_neg, ← hreal, h0, ofReal_zero, neg_zero]
  rw [← mul_one (deriv _ _), ← hu γ, ← mul_assoc]
  exact (congrArg (· * (F 0 γ).1) h1).trans (zero_mul _)

end FurtherTheory.Faithful.Szego
