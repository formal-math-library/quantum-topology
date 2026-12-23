/-
The differential of the determinant of the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Affine
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Commutator
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Primitive
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.SmoothFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Variation
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness

/-!
# The differential of the determinant of the Szegő kernel

On a surface of genus two, three values of the determinant of the Szegő kernel are functions of the
representation.  If their derivatives along a curve vanish at an irreducible representation, then
the velocity of the curve has a holomorphic primitive.

## Main results

* `FurtherTheory.Faithful.Szego.isVariation_deriv`: the derivative of a family of kernels;
* `FurtherTheory.Faithful.Szego.exists_primitive_of_values`: the velocity has a primitive.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {F : ℝ → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℝ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q r z w : ℂ}

/-- The derivative of a family of holomorphic functions is holomorphic. -/
theorem analyticAt_deriv_param {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {u : ℝ × ℂ → V}
    (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ u (0, x) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ (fun x => u (t, x)) x) :
    AnalyticAt ℂ (fun x => deriv (fun t => u (t, x)) 0) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hu] with x hx
  refine differentiableAt_of_dzbar_eq_zero
    ((contDiffAt_fderiv_param hx.1 (1 : ℝ)).differentiableAt (by simp)) ?_
  refine ((fderiv_dz_comm hx.1 (1 : ℝ)).2.symm).trans ?_
  have h1 : (fun t => dzbar (fun x => u (t, x)) x) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 :=
    hx.2.mono fun t ht => dzbar_eq_zero_of_differentiableAt ht
  rw [h1.fderiv_eq]
  simp

/-- A family of Szegő kernels is differentiable in the parameter. -/
theorem hasDerivAt_kernel
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w)) :
    HasDerivAt (fun t => S t z w) (deriv (fun t => S t z w) 0) 0 :=
  ((hs.comp (f := fun t : ℝ => (t, z, w)) 0 (by fun_prop)).differentiableAt (by simp)).hasDerivAt

/-- The entries of a holomorphic matrix are holomorphic. -/
theorem analyticAt_entry {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hM : AnalyticAt ℂ M z) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => M z i j) z :=
  ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hM

/-- **The derivative of a family of Szegő kernels** in the parameter. -/
theorem isVariation_deriv (h : IsProperCocompact ι)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t))
    (hs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w))
    (hF : ∀ γ, DifferentiableAt ℝ (fun t => (F t γ).1) 0) :
    IsVariation ι (F 0) (S 0) (fun γ => deriv (fun t => (F t γ).1) 0)
      fun z w => deriv (fun t => S t z w) 0 := by
  have hstar : ∀ γ, HasDerivAt (fun t => star (F t γ).1) (star (deriv (fun t => (F t γ).1) 0)) 0 :=
    fun γ => (hF γ).hasDerivAt.star
  refine ⟨fun z hz w hw hn i j => ?_, fun z hz w hw hn i j => ?_, fun γ z hz w hw hn => ?_,
    fun γ z hz w hw hn => ?_, fun γ => ?_⟩
  · refine analyticAt_entry ?_ i j
    refine analyticAt_deriv_param (u := fun p : ℝ × ℂ => S p.1 p.2 w) ?_
    filter_upwards [eventually_forall_moebius_ne (F := {w}) h (by simpa using hw) hz
      (by simpa using hn), isOpen_upperHalfPlaneSet.mem_nhds hz] with x hx hxU
    have hx' : ∀ γ, moebius (ι γ) w ≠ x := by simpa using hx
    refine ⟨(hs x hxU w hw hx').comp (f := fun p : ℝ × ℂ => (p.1, p.2, w)) (0, x) (by fun_prop),
      hS.mono fun t ht => ?_⟩
    exact (analyticAt_matrix fun i j => ht.analyticAt_left h hxU hw hx' i j).differentiableAt
  · refine analyticAt_entry ?_ i j
    refine analyticAt_deriv_param (u := fun p : ℝ × ℂ => S p.1 z p.2) ?_
    filter_upwards [eventually_forall_moebius_ne (F := {z}) h (by simpa using hz) hw
      (by simpa using forall_moebius_ne_comm hz hn), isOpen_upperHalfPlaneSet.mem_nhds hw]
      with x hx hxU
    have hx' : ∀ γ, moebius (ι γ) x ≠ z := forall_moebius_ne_comm hxU (by simpa using hx)
    refine ⟨(hs z hz x hxU hx').comp (f := fun p : ℝ × ℂ => (p.1, z, p.2)) (0, x) (by fun_prop),
      hS.mono fun t ht => ?_⟩
    exact (analyticAt_matrix fun i j => ht.analyticAt_right h hz hxU hx' i j).differentiableAt
  · refine HasDerivAt.deriv
      ((((hF γ).hasDerivAt.mul (hasDerivAt_kernel (hs z hz w hw hn))).const_smul
      (automorphyFactor (ι γ) z)).congr_of_eventuallyEq ?_)
    filter_upwards [hS] with t ht
    exact ht.left γ z hz w hw
  · refine HasDerivAt.deriv ((((hasDerivAt_kernel (hs z hz w hw hn)).mul (hstar γ)).const_smul
      (automorphyFactor (ι γ) w)).congr_of_eventuallyEq ?_)
    filter_upwards [hS] with t ht
    exact ht.right γ z hz w hw
  · have h1 := (hF γ).hasDerivAt.mul (hstar γ)
    refine h1.unique ((hasDerivAt_const (0 : ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    exact Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (F t γ).2).1

section Values

variable {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}

/-- If three values of the determinant are stationary, then so are all. -/
theorem hasDerivAt_det (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t)) (hx : IsTriple ι x m)
    (hv : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) z ≠ w) :
    HasDerivAt (fun t => (S t z w).det) 0 0 := by
  have h1 : HasDerivAt (fun t => (S 0 z w).det +
      ∑ k, (values x (S t) k - values x (S 0) k) * (m k z * m k w)) 0 0 := by
    simpa using (HasDerivAt.fun_sum fun k _ =>
      ((hv k).sub_const (values x (S 0) k)).mul_const (m k z * m k w)).const_add (S 0 z w).det
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hS] with t ht
  exact det_eq_add_sum ht hS.self_of_nhds h hfree hx hz hw hn

/-- If three values of the determinant are stationary, then so are the traces along triangles. -/
theorem hasDerivAt_trace_triangle (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t)) (hx : IsTriple ι x m)
    (hv : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hne : (S 0 p r).det ≠ 0)
    (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) (hq : q ∈ upperHalfPlaneSet)
    (hn : ∀ y ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) y ≠ q) :
    HasDerivAt (fun t => Matrix.trace (triangle (S t) p r q)) 0 0 := by
  obtain ⟨T, hT⟩ := exists_trace_eq_add_sum hS.self_of_nhds h hfree hdim hx hp hr hne hbase
  have h1 : HasDerivAt (fun t => Matrix.trace (triangle (S 0) p r q) +
      ∑ k, (values x (S t) k - values x (S 0) k) * T k q) 0 0 := by
    simpa using (HasDerivAt.fun_sum fun k _ =>
      ((hv k).sub_const (values x (S 0) k)).mul_const (T k q)).const_add
        (Matrix.trace (triangle (S 0) p r q))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hS] with t ht
  exact hT _ _ ht q hq hn

/-- The part of a matrix without trace. -/
private def traceless (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M - (Matrix.trace M / 2) • 1

private theorem traceless_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceless M 1 1 = -traceless M 0 0 := by
  simp [traceless, Matrix.trace_fin_two]
  ring

private theorem trace_traceless_mul (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (traceless M * traceless M) = Matrix.trace M ^ 2 / 2 - 2 * M.det := by
  simp [traceless, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.det_fin_two]
  ring

private theorem traceless_commutes {M N : Matrix (Fin 2) (Fin 2) ℂ} :
    N * traceless M - traceless M * N = N * M - M * N := by
  simp only [traceless, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  abel

private theorem traceless_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∃ c : ℂ, traceless M = c • 1) : traceless M = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 := traceless_apply M
  rw [hc, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, self_eq_neg] at h1
  rw [hc, h1, zero_smul]

/-- A matrix that commutes with the triangles of an irreducible representation is a scalar. -/
theorem eq_smul_one_of_triangle {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hirr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (ρ γ).1 * M = M * (ρ γ).1) → ∃ c : ℂ, M = c • 1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      M * triangle S p r q = triangle S p r q * M) : ∃ c : ℂ, M = c • 1 := by
  have hne := det_ne_zero_of_forall_or hS hp hcov
  obtain ⟨c, hc⟩ := hirr _ (mul_eq_mul_of_triangle hS hS h hfree (fun _ _ _ _ => rfl) hp hr hcov hM)
  have h1 := mul_mul_mul_eq hS hS h hfree hp hr rfl M
  rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, mul_swap hS h hfree hp hr, smul_smul] at h1
  refine ⟨((S p r).det * (S p r).det)⁻¹ * (c * -(S p r).det), ?_⟩
  rw [← smul_smul, h1, inv_smul_smul₀ (mul_ne_zero hne hne)]

/-- **If three values of the determinant are stationary at an irreducible representation, then the
triangles change by a commutator.** -/
theorem exists_commutator_triangle (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t))
    (hs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w))
    (hirr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (F 0 γ).1 * M = M * (F 0 γ).1) →
      ∃ c : ℂ, M = c • 1) (hx : IsTriple ι x m)
    (hv : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet)
    (hcov : ∀ q ∈ upperHalfPlaneSet, (S 0 p q).det ≠ 0 ∨ (S 0 q r).det ≠ 0)
    (hbase : ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0) :
    ∃ a, ∀ q ∈ upperHalfPlaneSet, (∀ y ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) y ≠ q) →
      a * triangle (S 0) p r q - triangle (S 0) p r q * a =
        deriv (fun t => S t p q) 0 * S 0 q r * S 0 r p +
          S 0 p q * deriv (fun t => S t q r) 0 * S 0 r p +
            S 0 p q * S 0 q r * deriv (fun t => S t r p) 0 := by
  have hS0 := hS.self_of_nhds
  have hne := det_ne_zero_of_forall_or hS0 hp hcov
  have hpr : ∀ γ, moebius (ι γ) r ≠ p := fun γ he => hne (by simp [← he, hS0.orbit γ r hr])
  have hrp := forall_moebius_ne_comm hp hpr
  set E : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    deriv (fun t => S t p q) 0 * S 0 q r * S 0 r p +
      S 0 p q * deriv (fun t => S t q r) 0 * S 0 r p +
        S 0 p q * S 0 q r * deriv (fun t => S t r p) 0 with hE
  set N : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t q => traceless (triangle (S t) p r q) with hN
  -- three points in general position, off the translates of `p` and `r`
  have hc : ({v ∈ upperHalfPlaneSet | (S 0 p v).det = 0} ∪
      {v ∈ upperHalfPlaneSet | (S 0 r v).det = 0}).Countable :=
    (countable_zeros fun v hv => eventually_det_ne_zero hS0 h hp hv).union
      (countable_zeros fun v hv => eventually_det_ne_zero hS0 h hr hv)
  obtain ⟨y, n, hy, hyN⟩ := exists_isTriple hdim hc
  have hyn : ∀ k, ∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ y k := fun k => by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun γ he => hyN k (Or.inl ⟨hy.mem k, by simp [← he, orbit_right hS0 hp γ]⟩),
      fun γ he => hyN k (Or.inr ⟨hy.mem k, by simp [← he, orbit_right hS0 hr γ]⟩)⟩
  obtain ⟨e, he, f, hf, e1, e2, f1, f2, hef⟩ := exists_dualBasis hdim (hy.eq_zero 0 1 (by decide))
  have hNe : ∀ᶠ t in 𝓝 0, ∀ q ∈ upperHalfPlaneSet,
      (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
        N t q = e q • N t (y 0) + f q • N t (y 1) := by
    filter_upwards [hS] with t ht q hq hn
    obtain ⟨X, hX, -, hXt⟩ := exists_traceFree ht h hfree hp hr hpr
    have h1 : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
        N t q = X q := fun q hq hn => sub_eq_iff_eq_add'.2 ((hXt q hq).2 hn)
    rw [h1 q hq hn, h1 _ (hy.mem 0) (hyn 0), h1 _ (hy.mem 1) (hyn 1)]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      hef _ (hX i j) q]
    ring
  have hk : ∀ {z w}, z ∈ upperHalfPlaneSet → w ∈ upperHalfPlaneSet → (∀ γ, moebius (ι γ) w ≠ z) →
      HasDerivAt (fun t => S t z w) (deriv (fun t => S t z w) 0) 0 := fun {z w} hz hw hn =>
    hasDerivAt_kernel (hs z hz w hw hn)
  have hT : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      HasDerivAt (fun t => triangle (S t) p r q) (E q) 0 := fun q hq hn => by
    have h1 := ((hk hp hq (forall_moebius_ne_comm hq (hn p (by simp)))).mul
      (hk hq hr (hn r (by simp)))).mul (hk hr hp hrp)
    rwa [add_mul] at h1
  have htr : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      HasDerivAt (fun t => Matrix.trace (triangle (S t) p r q)) 0 0 := fun q hq hn =>
    hasDerivAt_trace_triangle h hfree hdim hS hx hv hp hr hne hbase hq hn
  have hNd : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      HasDerivAt (fun t => N t q) (E q) 0 := fun q hq hn => by
    have h1 := (hT q hq hn).sub (((htr q hq hn).div_const 2).smul_const
      (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [zero_div, zero_smul, sub_zero] at h1
    exact h1
  have hEt : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      E q 1 1 = -E q 0 0 := fun q hq hn => by
    have h1 : ∀ i j, HasDerivAt (fun t => N t q i j) (E q i j) 0 := fun i j =>
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        (hNd q hq hn)
    exact (h1 1 1).unique ((h1 0 0).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun t => traceless_apply _))
  have hEe : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      E q = e q • E (y 0) + f q • E (y 1) := fun q hq hn =>
    (hNd q hq hn).unique ((((hNd _ (hy.mem 0) (hyn 0)).const_smul (e q)).add
      ((hNd _ (hy.mem 1) (hyn 1)).const_smul (f q))).congr_of_eventuallyEq
        (hNe.mono fun t ht => ht q hq hn))
  have hsq : ∀ q ∈ upperHalfPlaneSet, (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
      Matrix.trace (N 0 q * E q) = 0 := fun q hq hn => by
    have h1 : HasDerivAt (fun t => Matrix.trace (N t q * N t q))
        (Matrix.trace (E q * N 0 q + N 0 q * E q)) 0 :=
      (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        ((hNd q hq hn).mul (hNd q hq hn))
    have hd : ∀ {z w}, z ∈ upperHalfPlaneSet → w ∈ upperHalfPlaneSet →
        (∀ γ, moebius (ι γ) z ≠ w) → HasDerivAt (fun t => (S t z w).det) 0 0 :=
      fun {z w} hz hw hn => hasDerivAt_det h hfree hS hx hv hz hw hn
    have h2 := (((htr q hq hn).pow 2).div_const 2).sub ((((hd hp hq (hn p (by simp))).mul
      (hd hq hr (forall_moebius_ne_comm hq (hn r (by simp))))).mul (hd hr hp hpr)).const_mul 2)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [hN, trace_traceless_mul, det_triangle, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]))
    rw [Matrix.trace_add, Matrix.trace_mul_comm (E q)] at h3
    simpa [← two_mul] using h3
  have hmix : Matrix.trace (N 0 (y 0) * E (y 1)) + Matrix.trace (N 0 (y 1) * E (y 0)) = 0 := by
    have h1 := hsq _ (hy.mem 2) (hyn 2)
    rw [hNe.self_of_nhds _ (hy.mem 2) (hyn 2), hEe _ (hy.mem 2) (hyn 2)] at h1
    simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
      hsq _ (hy.mem 0) (hyn 0), hsq _ (hy.mem 1) (hyn 1), smul_eq_mul, mul_zero, zero_add,
      add_zero] at h1
    have he2 : e (y 2) ≠ 0 := fun h0 => one_ne_zero (α := ℂ) (by
      rw [← e1, hy.eq_zero 1 2 (by decide) e he e2 h0, Pi.zero_apply])
    have hf2 : f (y 2) ≠ 0 := fun h0 => one_ne_zero (α := ℂ) (by
      rw [← f2, hy.eq_zero 0 2 (by decide) f hf f1 h0, Pi.zero_apply])
    refine (mul_eq_zero.1 (Eq.trans ?_ h1)).resolve_left (mul_ne_zero he2 hf2)
    ring
  have hcomm : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * N 0 (y 0) = N 0 (y 0) * M →
      M * N 0 (y 1) = N 0 (y 1) * M → ∃ c : ℂ, M = c • 1 := fun M h1 h2 =>
    eq_smul_one_of_triangle hS0 h hfree hirr hp hr hcov fun q hq hn => by
      rw [← sub_eq_zero, ← traceless_commutes, sub_eq_zero]
      change M * N 0 q = N 0 q * M
      rw [hNe.self_of_nhds q hq hn, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, h1, h2]
  have hne' : N 0 (y 0) * N 0 (y 1) - N 0 (y 1) * N 0 (y 0) ≠ 0 := fun h0 => by
    have h1 := sub_eq_zero.1 h0
    have h2 : N 0 (y 0) = 0 := traceless_eq_zero (hcomm _ rfl h1)
    have h3 : N 0 (y 1) = 0 := traceless_eq_zero (hcomm _ h1.symm rfl)
    obtain ⟨c, hc⟩ := hcomm (Matrix.single 0 1 1) (by simp [h2]) (by simp [h3])
    simpa using congrFun (congrFun hc 0) 1
  obtain ⟨a, ha, ha'⟩ := exists_commutator (traceless_apply _) (traceless_apply _)
    (hEt _ (hy.mem 0) (hyn 0)) (hEt _ (hy.mem 1) (hyn 1)) hne' (hsq _ (hy.mem 0) (hyn 0))
    (hsq _ (hy.mem 1) (hyn 1)) hmix
  refine ⟨a, fun q hq hn => ?_⟩
  rw [← traceless_commutes]
  change a * N 0 q - N 0 q * a = E q
  rw [hNe.self_of_nhds q hq hn, hEe q hq hn, ← ha, ← ha']
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
  abel

/-- **The determinant of the Szegő kernel is an immersion at irreducible representations**: if three
values are stationary along a curve of representations, then its velocity has a holomorphic
primitive. -/
theorem exists_primitive_of_values (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t))
    (hs : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => S p.1 p.2.1 p.2.2) (0, z, w))
    (hF : ∀ γ, DifferentiableAt ℝ (fun t => (F t γ).1) 0)
    (hirr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ γ, (F 0 γ).1 * M = M * (F 0 γ).1) →
      ∃ c : ℂ, M = c • 1) (hx : IsTriple ι x m)
    (hv : ∀ k, HasDerivAt (fun t => values x (S t) k) 0 0) :
    ∃ H : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ q ∈ upperHalfPlaneSet, ∀ i j, AnalyticAt ℂ (fun q => H q i j) q) ∧
        ∀ γ, ∀ q ∈ upperHalfPlaneSet, H (moebius (ι γ) q) =
          deriv (fun t => (F t γ).1) 0 * star (F 0 γ).1 + (F 0 γ).1 * H q * star (F 0 γ).1 := by
  obtain ⟨p, hp, r, hr, hcov, hbase⟩ := exists_pair hS.self_of_nhds h hdim
  obtain ⟨a, ha⟩ := exists_commutator_triangle h hfree hdim hS hs hirr hx hv hp hr hcov hbase
  exact (isVariation_deriv h hS hs hF).exists_primitive hS.self_of_nhds h hfree hp hr hcov ha

end Values

end FurtherTheory.Faithful.Szego
