import Canon.Lemmas.KZAssociator.Calculus
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Solutions of a formal differential equation with a regular singular point

For a complex algebra `A` with a multiplicative family of finite-dimensional subspaces `𝒜 d`,
an element `a` of degree one and a power series `r(z) = ∑ ρ k z ^ k` with coefficients of degree
one and radius of convergence at least one, this file constructs the solution
`G(z) = P(z) exp (log z a)` of `G' = (a / z + r(z)) G` in the graded completion, where `P` is a
power series in `z` with `P(0) = 1`, and proves that it is the only solution of this form.
The reduced Knizhnik–Zamolodchikov equation `G' = (a / z + b / (z - 1)) G` is the case
`r(z) = b / (z - 1)`; its two normalised solutions, at `0` and at `1`, and their ratio, the
associator `Φ(a, b)`, are studied in the second half of the file.
-/

namespace KZAssociator

open Finset Filter Topology

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}

/-- The coefficients of the formal solution: `coef a ρ d i` is the coefficient of `z ^ i` in
the degree `d` component of the series `P` with `P(0) = 1` and
`z P' = a P - P a + z r(z) P`, where `r(z) = ∑ ρ k z ^ k`. -/
noncomputable def coef (a : 𝒜 1) (ρ : ℕ → 𝒜 1) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | d + 1, i + 1 => ((i : ℂ) + 1)⁻¹ • ((a : A) * coef a ρ d (i + 1) - coef a ρ d (i + 1) * (a : A) +
      ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2)

theorem coef_zero_zero (a : 𝒜 1) (ρ : ℕ → 𝒜 1) : coef a ρ 0 0 = 1 := by
  rw [coef]

theorem coef_zero_succ (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (i : ℕ) : coef a ρ 0 (i + 1) = 0 := by
  rw [coef]

theorem coef_succ_zero (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (d : ℕ) : coef a ρ (d + 1) 0 = 0 := by
  rw [coef]

theorem coef_succ_succ (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (d i : ℕ) :
    coef a ρ (d + 1) (i + 1) = ((i : ℂ) + 1)⁻¹ • ((a : A) * coef a ρ d (i + 1) -
      coef a ρ d (i + 1) * (a : A) + ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2) := by
  rw [coef]

/-- The recursion in the form used for differentiation. -/
theorem succ_smul_coef (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (d i : ℕ) :
    ((i : ℂ) + 1) • coef a ρ (d + 1) (i + 1) = (a : A) * coef a ρ d (i + 1) -
      coef a ρ d (i + 1) * (a : A) + ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2 := by
  have h : ((i : ℂ) + 1) ≠ 0 := by
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)
  rw [coef_succ_succ, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The constant coefficients commute with everything. -/
theorem mul_coef_zero (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (d : ℕ) (x : A) :
    x * coef a ρ d 0 = coef a ρ d 0 * x := by
  rcases d with _ | d
  · rw [coef_zero_zero, mul_one, one_mul]
  · rw [coef_succ_zero, mul_zero, zero_mul]

/-- The power series of each degree has radius of convergence at least one. -/
theorem wConv_coef [∀ d, FiniteDimensional ℂ (𝒜 d)] (a : 𝒜 1) {ρ : ℕ → 𝒜 1}
    (hρ : WConv fun k => (ρ k : A)) (d : ℕ) :
    WConv (coef a ρ d) := by
  induction d with
  | zero => exact WConv.of_eq_zero fun i => coef_zero_succ a ρ i
  | succ d ih =>
    refine WConv.unshift ?_
    have h1 : WConv fun i => (a : A) * coef a ρ d (i + 1) - coef a ρ d (i + 1) * (a : A) +
        ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2 :=
      ((ih.shift.linear (LinearMap.mulLeft ℂ (a : A))).sub
        (ih.shift.linear (LinearMap.mulRight ℂ (a : A)))).add
        (hρ.conv (LinearMap.mul ℂ A) (𝒜 1) (fun k => (ρ k).2) ih)
    have h2 := h1.smul_of_le (s := fun i => ((i : ℂ) + 1)⁻¹) fun i => by
      have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))
    exact fun ℓ => (h2 ℓ).of_le fun i => by
      show ‖ℓ (coef a ρ (d + 1) (i + 1))‖ ≤ _
      rw [coef_succ_succ]

variable [SetLike.GradedMonoid 𝒜]

theorem coef_mem (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (d i : ℕ) : coef a ρ d i ∈ 𝒜 d := by
  induction d generalizing i with
  | zero =>
    rcases i with _ | i
    · rw [coef_zero_zero]
      exact SetLike.GradedOne.one_mem
    · rw [coef_zero_succ]
      exact Submodule.zero_mem _
  | succ d ih =>
    rcases i with _ | i
    · rw [coef_succ_zero]
      exact Submodule.zero_mem _
    · rw [coef_succ_succ]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_)
        (Submodule.sum_mem _ fun p _ => ?_))
      · have h := SetLike.mul_mem_graded a.2 (ih (i + 1))
        rwa [add_comm] at h
      · exact SetLike.mul_mem_graded (ih (i + 1)) a.2
      · have h := SetLike.mul_mem_graded (ρ p.1).2 (ih p.2)
        rwa [add_comm] at h

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The formal solution `P(z) = ∑ coef a ρ d i z ^ i` as a function with values in the graded
completion. -/
noncomputable def solP (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  ofComponents 𝒜 (fun d => psum (coef a ρ d) z) fun d => psum_mem (𝒜 d) (coef_mem a ρ d) z

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_solP (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (z : ℂ) (d : ℕ) :
    GradedCompletion.component 𝒜 d (solP a ρ z) = psum (coef a ρ d) z :=
  component_ofComponents _ _ d

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- `P(0) = 1`. -/
theorem solP_zero (a : 𝒜 1) (ρ : ℕ → 𝒜 1) : solP a ρ 0 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_solP, psum_zero, GradedCompletion.component_one]
  rcases d with _ | d
  · rw [coef_zero_zero, if_pos rfl]
  · rw [coef_succ_zero, if_neg (Nat.succ_ne_zero d)]

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- The constant term of `P(z)` is `1`. -/
theorem component_zero_solP (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (z : ℂ) :
    GradedCompletion.component 𝒜 0 (solP a ρ z) = 1 := by
  rw [component_solP, psum_of_eq_zero (fun i => coef_zero_succ a ρ i), coef_zero_zero]

/-- The value `r(z) = ∑ ρ k z ^ k` of the coefficient series, an element of degree one. -/
noncomputable def res (ρ : ℕ → 𝒜 1) (z : ℂ) : 𝒜 1 :=
  ⟨psum (fun k => (ρ k : A)) z, psum_mem (𝒜 1) (fun k => (ρ k).2) z⟩

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem coe_res (ρ : ℕ → 𝒜 1) (z : ℂ) : (res ρ z : A) = psum (fun k => (ρ k : A)) z := rfl

/-- The differential equation of the formal solution:
`P' = (a P - P a) / z + r(z) P` inside the punctured unit disc. -/
theorem dHasDerivAt_solP (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    DHasDerivAt 𝒜 (solP a ρ)
      (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a ρ z -
          solP a ρ z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * solP a ρ z) z := by
  intro d
  simp only [component_solP]
  rcases d with _ | d
  · have h0 : GradedCompletion.component 𝒜 0
        (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a ρ z -
          solP a ρ z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * solP a ρ z) = 0 := by
      rw [map_add, map_smul, map_sub, component_zero_ofHomogeneous_one_mul,
        component_zero_mul_ofHomogeneous_one, component_zero_ofHomogeneous_one_mul, sub_zero,
        smul_zero, add_zero]
    rw [h0]
    have h1 : psum (coef a ρ 0) = fun _ => (1 : A) := by
      funext w
      rw [psum_of_eq_zero (fun i => coef_zero_succ a ρ i), coef_zero_zero]
    rw [h1]
    exact WHasDerivAt.const _ _
  · have hd := wHasDerivAt_psum (𝒜 (d + 1)) (coef_mem a ρ (d + 1)) (wConv_coef a hρ (d + 1)) hz
    have hc := wConv_coef a hρ d
    have hcm := coef_mem a ρ d
    have h1 : psum (fun i => ((i : ℂ) + 1) • coef a ρ (d + 1) (i + 1)) z =
        (a : A) * psum (fun i => coef a ρ d (i + 1)) z -
          psum (fun i => coef a ρ d (i + 1)) z * (a : A) +
          (res ρ z : A) * psum (coef a ρ d) z := by
      simp only [succ_smul_coef]
      have hA : ∀ i, (a : A) * coef a ρ d (i + 1) - coef a ρ d (i + 1) * (a : A) ∈ 𝒜 (d + 1) :=
        fun i => Submodule.sub_mem _ (by
          have h := SetLike.mul_mem_graded a.2 (hcm (i + 1))
          rwa [add_comm] at h) (SetLike.mul_mem_graded (hcm (i + 1)) a.2)
      have hB : ∀ i, ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2 ∈ 𝒜 (d + 1) :=
        fun i => Submodule.sum_mem _ fun p _ => by
          have h := SetLike.mul_mem_graded (ρ p.1).2 (hcm p.2)
          rwa [add_comm] at h
      have hsub : WConv fun i => (a : A) * coef a ρ d (i + 1) - coef a ρ d (i + 1) * (a : A) :=
        (hc.shift.linear (LinearMap.mulLeft ℂ (a : A))).sub
          (hc.shift.linear (LinearMap.mulRight ℂ (a : A)))
      have hconv : WConv fun i => ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2 :=
        hρ.conv (LinearMap.mul ℂ A) (𝒜 1) (fun k => (ρ k).2) hc
      rw [psum_add (𝒜 (d + 1)) hA hsub hB hconv hz]
      have e1 : psum (fun i => (a : A) * coef a ρ d (i + 1) - coef a ρ d (i + 1) * (a : A)) z =
          (a : A) * psum (fun i => coef a ρ d (i + 1)) z -
            psum (fun i => coef a ρ d (i + 1)) z * (a : A) :=
        psum_linear (𝒜 d) (fun i => hcm (i + 1)) hc.shift hz
          (LinearMap.mulLeft ℂ (a : A) - LinearMap.mulRight ℂ (a : A))
      have e2 : psum (fun i => ∑ p ∈ antidiagonal i, (ρ p.1 : A) * coef a ρ d p.2) z =
          (res ρ z : A) * psum (coef a ρ d) z :=
        psum_conv (𝒜 1) (LinearMap.mul ℂ A) (fun k => (ρ k).2) hρ (𝒜 d) hcm hc hz
      rw [e1, e2]
    have h2 : psum (fun i => coef a ρ d (i + 1)) z =
        z⁻¹ • (psum (coef a ρ d) z - coef a ρ d 0) := by
      rw [psum_shift (𝒜 d) hcm hc hz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz0,
        one_smul]
    have h3 : GradedCompletion.component 𝒜 (d + 1)
        (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a ρ z -
          solP a ρ z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * solP a ρ z) =
        psum (fun i => ((i : ℂ) + 1) • coef a ρ (d + 1) (i + 1)) z := by
      rw [h1, h2, map_add, map_smul, map_sub, component_ofHomogeneous_one_mul,
        component_mul_ofHomogeneous_one, component_ofHomogeneous_one_mul, component_solP,
        mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_coef_zero a ρ d (a : A), smul_sub,
        smul_sub, smul_sub]
      abel
    rw [h3]
    exact hd

/-- `P(z) → 1` as `z → 0`. -/
theorem dTendsto_solP_zero (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) :
    DTendsto 𝒜 (solP a ρ) (𝓝 0) 1 := by
  intro d
  have h := (wHasDerivAt_psum (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d)
    (z := 0) (by simp)).wTendsto
  have h1 : psum (coef a ρ d) 0 = GradedCompletion.component 𝒜 d (1 : GradedCompletion 𝒜) := by
    rw [← solP_zero a ρ, component_solP]
  rw [h1] at h
  simpa only [component_solP] using h

/-- The solution `G(z) = P(z) exp (log z a)` of `G' = (a / z + r(z)) G`, with the principal
branch of the logarithm. -/
noncomputable def solG (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  solP a ρ z * expS a (Complex.log z)

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_zero_solG (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (z : ℂ) :
    GradedCompletion.component 𝒜 0 (solG a ρ z) = 1 := by
  rw [solG, GradedCompletion.component_zero_mul, component_zero_solP, component_zero_expS,
    mul_one]

/-- `G = P exp (log z a)` solves `G' = (a / z + r(z)) G` on the unit disc cut along the
negative real axis. -/
theorem dHasDerivAt_solG (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (hz1 : ‖z‖ < 1) :
    DHasDerivAt 𝒜 (solG a ρ)
      ((z⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z)) * solG a ρ z) z := by
  have hP := dHasDerivAt_solP a hρ (Complex.slitPlane_ne_zero hz) hz1
  have hE := dHasDerivAt_expS (𝒜 := 𝒜) a (Complex.hasDerivAt_log hz)
  have h := hP.mul hE
  have e : (z⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z)) * solG a ρ z =
      (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * solP a ρ z -
          solP a ρ z * GradedCompletion.ofHomogeneous 𝒜 1 a) +
        GradedCompletion.ofHomogeneous 𝒜 1 (res ρ z) * solP a ρ z) * expS a (Complex.log z) +
      solP a ρ z * (z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * expS a (Complex.log z))) := by
    simp only [solG, add_mul, smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, mul_assoc]
    abel
  rw [e]
  exact h

/-- The coefficient `a / z + b / (z - 1)` of the reduced Knizhnik–Zamolodchikov equation. -/
noncomputable def kzOmega (a b : 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  z⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 a + (z - 1)⁻¹ • GradedCompletion.ofHomogeneous 𝒜 1 b

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_zero_kzOmega (a b : 𝒜 1) (z : ℂ) :
    GradedCompletion.component 𝒜 0 (kzOmega a b z) = 0 := by
  rw [kzOmega, map_add, map_smul, map_smul, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous, if_neg (by norm_num), if_neg (by norm_num),
    smul_zero, smul_zero, add_zero]

/-- The solution of the reduced Knizhnik–Zamolodchikov equation
`G' = (a / z + b / (z - 1)) G` of the form `P(z) exp (log z a)` with `P` a power series in `z`
and `P(0) = 1`. -/
noncomputable def kzG0 (a b : 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  solG a (fun _ => -b) z

/-- The solution of the reduced Knizhnik–Zamolodchikov equation of the form
`Q(1 - z) exp (log (1 - z) b)` with `Q` a power series and `Q(0) = 1`. -/
noncomputable def kzG1 (a b : 𝒜 1) (z : ℂ) : GradedCompletion 𝒜 :=
  kzG0 b a (1 - z)

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem wConv_const_neg (b : 𝒜 1) : WConv fun _ : ℕ => ((-b : 𝒜 1) : A) :=
  WConv.const _

omit [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem res_const_neg (b : 𝒜 1) {z : ℂ} (hz : ‖z‖ < 1) :
    res (fun _ => -b) z = (z - 1)⁻¹ • b := by
  apply Subtype.ext
  rw [coe_res, psum_const _ hz, Submodule.coe_smul, Submodule.coe_neg, smul_neg, ← neg_smul,
    ← inv_neg, neg_sub]

/-- `kzG0` solves the reduced Knizhnik–Zamolodchikov equation on the unit disc cut along the
negative real axis. -/
theorem dHasDerivAt_kzG0 (a b : 𝒜 1) {z : ℂ} (hz : z ∈ Complex.slitPlane) (hz1 : ‖z‖ < 1) :
    DHasDerivAt 𝒜 (kzG0 a b) (kzOmega a b z * kzG0 a b z) z := by
  have h := dHasDerivAt_solG a (wConv_const_neg b) hz hz1
  rw [res_const_neg b hz1, map_smul] at h
  exact h

/-- `kzG1` solves the reduced Knizhnik–Zamolodchikov equation on the unit disc around `1` cut
along the real axis from `1` to the right. -/
theorem dHasDerivAt_kzG1 (a b : 𝒜 1) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (hz1 : ‖1 - z‖ < 1) : DHasDerivAt 𝒜 (kzG1 a b) (kzOmega a b z * kzG1 a b z) z := by
  have h := (dHasDerivAt_kzG0 b a hz hz1).scomp (h := fun y : ℂ => 1 - y) (h' := -1) (x := z)
    (by simpa using (hasDerivAt_id z).const_sub 1)
  have e : kzOmega a b z * kzG1 a b z = (-1 : ℂ) • (kzOmega b a (1 - z) * kzG0 b a (1 - z)) := by
    have h1 : (1 - z - 1 : ℂ)⁻¹ = -z⁻¹ := by rw [sub_sub_cancel_left, inv_neg]
    have h2 : (1 - z : ℂ)⁻¹ = -(z - 1)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [kzG1, kzOmega, kzOmega, h1, h2, ← smul_mul_assoc]
    congr 1
    rw [smul_add, smul_smul, smul_smul]
    simp only [mul_neg, neg_mul, one_mul, neg_neg]
    rw [add_comm]
  rw [e]
  exact h

/-- The domain `{z | |z| < 1, |z - 1| < 1}` between the two singular points. -/
def lens : Set ℂ :=
  {z | ‖z‖ < 1 ∧ ‖z - 1‖ < 1}

theorem isOpen_lens : IsOpen lens :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

theorem convex_lens : Convex ℝ lens := by
  have h : lens = Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) 1 := by
    ext z
    simp [lens, dist_eq_norm]
  rw [h]
  exact (convex_ball _ _).inter (convex_ball _ _)

theorem re_pos_of_mem_lens {z : ℂ} (hz : z ∈ lens) : 0 < z.re := by
  have h1 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
  have h2 := (abs_le.1 (h1.trans hz.2.le)).1
  have h3 : |(z - 1).re| < 1 := lt_of_le_of_lt h1 hz.2
  have h4 := (abs_lt.1 h3).1
  simp only [Complex.sub_re, Complex.one_re] at h4
  linarith

theorem mem_slitPlane_of_mem_lens {z : ℂ} (hz : z ∈ lens) : z ∈ Complex.slitPlane :=
  Or.inl (re_pos_of_mem_lens hz)

theorem one_sub_mem_lens {z : ℂ} (hz : z ∈ lens) : 1 - z ∈ lens := by
  refine ⟨?_, ?_⟩
  · rw [← norm_neg, neg_sub]
    exact hz.2
  · rw [sub_sub_cancel_left, norm_neg]
    exact hz.1

theorem half_mem_lens : (2⁻¹ : ℂ) ∈ lens := by
  refine ⟨?_, ?_⟩
  · rw [norm_inv, Complex.norm_ofNat]
    norm_num
  · have : (2⁻¹ : ℂ) - 1 = -2⁻¹ := by norm_num
    rw [this, norm_neg, norm_inv, Complex.norm_ofNat]
    norm_num

/-- Real numbers between `0` and `1` lie in the domain. -/
theorem ofReal_mem_lens {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : (t : ℂ) ∈ lens := by
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact h1
  · have : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- `0` is a limit point of the domain. -/
theorem nhdsWithin_lens_zero_neBot : (𝓝[lens] (0 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto h1 ?_
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  exact h2.mono fun t ht => ofReal_mem_lens ht.1 ht.2

/-- The ratio of the two normalised solutions of the reduced Knizhnik–Zamolodchikov equation:
the associator `Φ(a, b)`. -/
noncomputable def kzPhi (a b : 𝒜 1) : GradedCompletion 𝒜 :=
  Ring.inverse (kzG1 a b 2⁻¹) * kzG0 a b 2⁻¹

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_zero_kzG0 (a b : 𝒜 1) (z : ℂ) :
    GradedCompletion.component 𝒜 0 (kzG0 a b z) = 1 :=
  component_zero_solG _ _ z

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
theorem component_zero_kzG1 (a b : 𝒜 1) (z : ℂ) :
    GradedCompletion.component 𝒜 0 (kzG1 a b z) = 1 :=
  component_zero_solG _ _ _

theorem dHasDerivAt_kzG0_of_mem_lens (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    DHasDerivAt 𝒜 (kzG0 a b) (kzOmega a b z * kzG0 a b z) z :=
  dHasDerivAt_kzG0 a b (mem_slitPlane_of_mem_lens hz) hz.1

theorem dHasDerivAt_kzG1_of_mem_lens (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    DHasDerivAt 𝒜 (kzG1 a b) (kzOmega a b z * kzG1 a b z) z :=
  dHasDerivAt_kzG1 a b (mem_slitPlane_of_mem_lens (one_sub_mem_lens hz)) (one_sub_mem_lens hz).1

/-- On the domain between the singular points the two normalised solutions differ by the
constant right factor `Φ(a, b)`. -/
theorem kzG0_eq_kzG1_mul_kzPhi (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    kzG0 a b z = kzG1 a b z * kzPhi a b :=
  eq_mul_const_of_linear_ode isOpen_lens convex_lens.isPreconnected
    (fun x _ => component_zero_kzOmega a b x)
    (fun x hx => dHasDerivAt_kzG1_of_mem_lens a b hx)
    (fun x hx => dHasDerivAt_kzG0_of_mem_lens a b hx) half_mem_lens
    (by rw [kzPhi, ← mul_assoc, mul_inverse (component_zero_kzG1 a b _), one_mul]) z hz

/-- The ratio of the two normalised solutions does not depend on the point. -/
theorem inverse_kzG1_mul_kzG0 (a b : 𝒜 1) {z : ℂ} (hz : z ∈ lens) :
    Ring.inverse (kzG1 a b z) * kzG0 a b z = kzPhi a b := by
  rw [kzG0_eq_kzG1_mul_kzPhi a b hz, ← mul_assoc, inverse_mul (component_zero_kzG1 a b z),
    one_mul]

/-- Uniqueness of the solution normalised at `0`: a solution of the reduced
Knizhnik–Zamolodchikov equation on the domain `lens` of the form `F(z) exp (log z a)` with
`F(z) → 1` as `z → 0` is `kzG0`. -/
theorem eq_kzG0_of_asymptotics (a b : 𝒜 1) {G F : ℂ → GradedCompletion 𝒜}
    (hG : ∀ z ∈ lens, DHasDerivAt 𝒜 G (kzOmega a b z * G z) z)
    (hF : DTendsto 𝒜 F (𝓝[lens] 0) 1)
    (hGF : ∀ z ∈ lens, G z = F z * expS a (Complex.log z)) :
    ∀ z ∈ lens, G z = kzG0 a b z := by
  have hc := eq_mul_const_of_linear_ode isOpen_lens convex_lens.isPreconnected
    (fun x _ => component_zero_kzOmega a b x)
    (fun x hx => dHasDerivAt_kzG0_of_mem_lens a b hx) hG half_mem_lens
    (c := Ring.inverse (kzG0 a b 2⁻¹) * G 2⁻¹)
    (by rw [← mul_assoc, mul_inverse (component_zero_kzG0 a b _), one_mul])
  have := nhdsWithin_lens_zero_neBot
  have hone : Ring.inverse (kzG0 a b 2⁻¹) * G 2⁻¹ = 1 := by
    refine eq_one_of_conj_tendsto a (P := solP a fun _ => -b) (Q := F) (t := Complex.log)
      (l := 𝓝[lens] 0) ?_ ((dTendsto_solP_zero a (wConv_const_neg b)).mono_left
        nhdsWithin_le_nhds) hF
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    have h1 := hc z hz
    rw [hGF z hz, kzG0, solG] at h1
    calc F z = F z * expS a (Complex.log z) * expS a (-Complex.log z) := by
          rw [mul_assoc, expS_mul_neg, mul_one]
      _ = _ := by rw [h1]
  intro z hz
  rw [hc z hz, hone, mul_one]

/-- Uniqueness of the solution normalised at `1`: a solution of the reduced
Knizhnik–Zamolodchikov equation on the domain `lens` of the form
`F(1 - z) exp (log (1 - z) b)` with `F(w) → 1` as `w → 0` is `kzG1`. -/
theorem eq_kzG1_of_asymptotics (a b : 𝒜 1) {G F : ℂ → GradedCompletion 𝒜}
    (hG : ∀ z ∈ lens, DHasDerivAt 𝒜 G (kzOmega a b z * G z) z)
    (hF : DTendsto 𝒜 F (𝓝[lens] 0) 1)
    (hGF : ∀ z ∈ lens, G z = F (1 - z) * expS b (Complex.log (1 - z))) :
    ∀ z ∈ lens, G z = kzG1 a b z := by
  have key := eq_kzG0_of_asymptotics b a (G := fun w => G (1 - w)) (F := F) (fun w hw => by
    have h := (hG (1 - w) (one_sub_mem_lens hw)).scomp (h := fun y : ℂ => 1 - y) (h' := -1)
      (x := w) (by simpa using (hasDerivAt_id w).const_sub 1)
    have e : kzOmega b a w * G (1 - w) = (-1 : ℂ) • (kzOmega a b (1 - w) * G (1 - w)) := by
      have h1 : (1 - w - 1 : ℂ)⁻¹ = -w⁻¹ := by rw [sub_sub_cancel_left, inv_neg]
      have h2 : (1 - w : ℂ)⁻¹ = -(w - 1)⁻¹ := by rw [← inv_neg, neg_sub]
      rw [kzOmega, kzOmega, h1, h2, ← smul_mul_assoc]
      congr 1
      rw [smul_add, smul_smul, smul_smul]
      simp only [mul_neg, neg_mul, one_mul, neg_neg]
      rw [add_comm]
    rw [e]
    exact h) hF (fun w hw => by
      have := hGF (1 - w) (one_sub_mem_lens hw)
      rwa [sub_sub_cancel] at this)
  intro z hz
  have := key (1 - z) (one_sub_mem_lens hz)
  rwa [sub_sub_cancel] at this

section Naturality

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  {𝒜 : ℕ → Submodule ℂ A} {ℬ : ℕ → Submodule ℂ B}
  (φ : A →ₐ[ℂ] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d)

/-- The image of an element of degree `d` under an algebra map that respects the degrees. -/
def mapPart (d : ℕ) (a : 𝒜 d) : ℬ d :=
  ⟨φ a, hφ d a a.2⟩

theorem coe_mapPart (d : ℕ) (a : 𝒜 d) : (mapPart φ hφ d a : B) = φ a := rfl

/-- The coefficients of the formal solution are natural. -/
theorem map_coef (a : 𝒜 1) (ρ : ℕ → 𝒜 1) (d i : ℕ) :
    φ (coef a ρ d i) = coef (mapPart φ hφ 1 a) (fun k => mapPart φ hφ 1 (ρ k)) d i := by
  induction d generalizing i with
  | zero =>
    rcases i with _ | i
    · rw [coef_zero_zero, coef_zero_zero, map_one]
    · rw [coef_zero_succ, coef_zero_succ, map_zero]
  | succ d ih =>
    rcases i with _ | i
    · rw [coef_succ_zero, coef_succ_zero, map_zero]
    · rw [coef_succ_succ, coef_succ_succ, map_smul, map_add, map_sub, map_mul, map_mul, map_sum,
        ih]
      simp only [map_mul, ih, coe_mapPart]

variable [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

/-- The exponential series is natural. -/
theorem map_expS (a : 𝒜 1) (c : ℂ) :
    GradedCompletion.map φ hφ (expS a c) = expS (mapPart φ hφ 1 a) c := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, component_expS, component_expS, map_smul, map_pow,
    coe_mapPart]

/-- Inverses of series with constant term `1` are natural. -/
theorem map_inverse {S : GradedCompletion 𝒜} (h : GradedCompletion.component 𝒜 0 S = 1) :
    GradedCompletion.map φ hφ (Ring.inverse S) = Ring.inverse (GradedCompletion.map φ hφ S) := by
  have h0 : GradedCompletion.component ℬ 0 (GradedCompletion.map φ hφ S) = 1 := by
    rw [GradedCompletion.component_map, h, map_one]
  have h1 : GradedCompletion.map φ hφ (Ring.inverse S) * GradedCompletion.map φ hφ S = 1 := by
    rw [← map_mul, inverse_mul h, map_one]
  calc GradedCompletion.map φ hφ (Ring.inverse S)
      = GradedCompletion.map φ hφ (Ring.inverse S) * (GradedCompletion.map φ hφ S *
          Ring.inverse (GradedCompletion.map φ hφ S)) := by rw [mul_inverse h0, mul_one]
    _ = Ring.inverse (GradedCompletion.map φ hφ S) := by rw [← mul_assoc, h1, one_mul]

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The formal solution is natural. -/
theorem map_solP (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) {z : ℂ}
    (hz : ‖z‖ < 1) :
    GradedCompletion.map φ hφ (solP a ρ z) =
      solP (mapPart φ hφ 1 a) (fun k => mapPart φ hφ 1 (ρ k)) z := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, component_solP, component_solP]
  have h := psum_linear (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) hz φ.toLinearMap
  rw [AlgHom.toLinearMap_apply] at h
  rw [← h]
  congr 1
  funext i
  exact map_coef φ hφ a ρ d i

/-- The solution normalised at `0` is natural. -/
theorem map_kzG0 (a b : 𝒜 1) {z : ℂ} (hz : ‖z‖ < 1) :
    GradedCompletion.map φ hφ (kzG0 a b z) = kzG0 (mapPart φ hφ 1 a) (mapPart φ hφ 1 b) z := by
  have e : (fun _ : ℕ => mapPart φ hφ 1 (-b)) = fun _ => -mapPart φ hφ 1 b := by
    funext _
    exact Subtype.ext (map_neg φ (b : A))
  rw [kzG0, solG, map_mul, map_solP φ hφ a (wConv_const_neg b) hz, map_expS, kzG0, solG, e]

/-- The solution normalised at `1` is natural. -/
theorem map_kzG1 (a b : 𝒜 1) {z : ℂ} (hz : ‖1 - z‖ < 1) :
    GradedCompletion.map φ hφ (kzG1 a b z) = kzG1 (mapPart φ hφ 1 a) (mapPart φ hφ 1 b) z :=
  map_kzG0 φ hφ b a hz

/-- The associator is natural: an algebra map that respects the degrees carries `Φ(a, b)` to
`Φ(φ a, φ b)`. -/
theorem map_kzPhi (a b : 𝒜 1) :
    GradedCompletion.map φ hφ (kzPhi a b) = kzPhi (mapPart φ hφ 1 a) (mapPart φ hφ 1 b) := by
  have h2 : ‖(2⁻¹ : ℂ)‖ < 1 := half_mem_lens.1
  have h2' : ‖(1 - 2⁻¹ : ℂ)‖ < 1 := (one_sub_mem_lens half_mem_lens).1
  rw [kzPhi, map_mul, map_inverse φ hφ (component_zero_kzG1 a b _), map_kzG0 φ hφ a b h2,
    map_kzG1 φ hφ a b h2', kzPhi]

end Naturality

section Symmetry

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

omit [∀ d, FiniteDimensional ℂ (𝒜 d)] in
/-- Exchanging the two arguments inverts the associator: `Φ(b, a) Φ(a, b) = 1`. -/
theorem kzPhi_swap_mul (a b : 𝒜 1) : kzPhi b a * kzPhi a b = 1 := by
  have h : (1 - 2⁻¹ : ℂ) = 2⁻¹ := by norm_num
  have e1 : kzG1 b a 2⁻¹ = kzG0 a b 2⁻¹ := by rw [kzG1, h]
  have e2 : kzG0 b a 2⁻¹ = kzG1 a b 2⁻¹ := by rw [kzG1, h]
  rw [kzPhi, kzPhi, e1, e2, mul_assoc, ← mul_assoc (kzG1 a b 2⁻¹),
    mul_inverse (component_zero_kzG1 a b _), one_mul, inverse_mul (component_zero_kzG0 a b _)]

/-- For commuting `a` and `b` the associator is trivial: `exp (log z a) exp (log (1 - z) b)` is
a solution of the reduced Knizhnik–Zamolodchikov equation normalised at both singular
points. -/
theorem kzPhi_of_commute (a b : 𝒜 1) (hab : (a : A) * b = b * a) : kzPhi a b = 1 := by
  have hcomm : ∀ c c' : ℂ, expS a c * expS b c' = expS b c' * expS a c := fun c c' =>
    (commute_expS a c fun d => by
      rw [component_expS]
      exact ((Commute.pow_left (show Commute (b : A) a from hab.symm) d).smul_left _)).symm.eq
  have hcb : ∀ c : ℂ, expS a c * GradedCompletion.ofHomogeneous 𝒜 1 b =
      GradedCompletion.ofHomogeneous 𝒜 1 b * expS a c := fun c =>
    (commute_expS a c fun d => by
      rw [GradedCompletion.component_ofHomogeneous]
      split_ifs
      · exact hab.symm
      · exact Commute.zero_left _).symm.eq
  have hG : ∀ z ∈ lens, DHasDerivAt 𝒜
      (fun z => expS a (Complex.log z) * expS b (Complex.log (1 - z)))
      (kzOmega a b z * (expS a (Complex.log z) * expS b (Complex.log (1 - z)))) z := by
    intro z hz
    have h1 := dHasDerivAt_expS (𝒜 := 𝒜) a (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens hz))
    have hl : HasDerivAt (fun y : ℂ => Complex.log (1 - y)) ((z - 1)⁻¹) z := by
      have h3 := (Complex.hasDerivAt_log (mem_slitPlane_of_mem_lens (one_sub_mem_lens hz))).comp z
        ((hasDerivAt_id z).const_sub 1)
      have e : (1 - z)⁻¹ * -1 = (z - 1)⁻¹ := by rw [mul_neg_one, ← inv_neg, neg_sub]
      rw [← e]
      exact h3
    have h2 := dHasDerivAt_expS (𝒜 := 𝒜) b hl
    have h := h1.mul h2
    have e : kzOmega a b z * (expS a (Complex.log z) * expS b (Complex.log (1 - z))) =
        z⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 a * expS a (Complex.log z)) *
          expS b (Complex.log (1 - z)) + expS a (Complex.log z) *
          ((z - 1)⁻¹ • (GradedCompletion.ofHomogeneous 𝒜 1 b * expS b (Complex.log (1 - z)))) := by
      rw [kzOmega, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        mul_assoc, ← mul_assoc (expS a (Complex.log z)), hcb, mul_assoc]
    rw [e]
    exact h
  have hlog : Tendsto (fun w : ℂ => Complex.log (1 - w)) (𝓝[lens] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun w : ℂ => Complex.log (1 - w)) 0 :=
      ContinuousAt.clog (continuousAt_const.sub continuousAt_id) (by simp)
    have h2 := h1.tendsto
    simp only [sub_zero, Complex.log_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hF : ∀ c : 𝒜 1, DTendsto 𝒜 (fun w => expS c (Complex.log (1 - w))) (𝓝[lens] 0) 1 :=
    fun c => by
      have := dTendsto_expS (𝒜 := 𝒜) c hlog
      rwa [expS_zero] at this
  have h0 := eq_kzG0_of_asymptotics a b hG (hF b) (fun z _ => hcomm _ _) 2⁻¹ half_mem_lens
  have h1 := eq_kzG1_of_asymptotics a b hG (hF a) (fun z _ => by rw [sub_sub_cancel]) 2⁻¹
    half_mem_lens
  rw [kzPhi, ← h0, ← h1]
  exact inverse_mul (by
    rw [GradedCompletion.component_zero_mul, component_zero_expS, component_zero_expS, mul_one])

end Symmetry

section CommutativeImage

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The images of the pieces of a family of subspaces under an algebra map. -/
def imageFamily (φ : A →ₐ[ℂ] B) (𝒜 : ℕ → Submodule ℂ A) (d : ℕ) : Submodule ℂ B :=
  (𝒜 d).map φ.toLinearMap

theorem apply_mem_imageFamily (φ : A →ₐ[ℂ] B) (𝒜 : ℕ → Submodule ℂ A) (d : ℕ) (x : A)
    (hx : x ∈ 𝒜 d) : φ x ∈ imageFamily φ 𝒜 d :=
  Submodule.mem_map_of_mem hx

/-- The images of the pieces of a multiplicative family under an algebra map form a
multiplicative family. -/
instance gradedMonoid_imageFamily (φ : A →ₐ[ℂ] B) (𝒜 : ℕ → Submodule ℂ A)
    [SetLike.GradedMonoid 𝒜] : SetLike.GradedMonoid (imageFamily φ 𝒜) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one φ⟩
  mul_mem := by
    rintro i j x y ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩
    exact ⟨x' * y', SetLike.mul_mem_graded hx' hy', map_mul φ x' y'⟩

instance finiteDimensional_imageFamily (φ : A →ₐ[ℂ] B) (𝒜 : ℕ → Submodule ℂ A) (d : ℕ)
    [FiniteDimensional ℂ (𝒜 d)] : FiniteDimensional ℂ (imageFamily φ 𝒜 d) :=
  inferInstanceAs (FiniteDimensional ℂ ((𝒜 d).map φ.toLinearMap))

variable {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜] [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- An algebra map under which `a` and `b` commute carries `Φ(a, b)` to `1`: it sends the
constant term to `1` and every term of positive degree to `0`. -/
theorem apply_component_kzPhi_of_commute (φ : A →ₐ[ℂ] B) (a b : 𝒜 1)
    (h : φ a * φ b = φ b * φ a) (d : ℕ) :
    φ (GradedCompletion.component 𝒜 d (kzPhi a b)) = if d = 0 then 1 else 0 := by
  have h1 := map_kzPhi φ (apply_mem_imageFamily φ 𝒜) a b
  have h3 : kzPhi (mapPart φ (apply_mem_imageFamily φ 𝒜) 1 a)
      (mapPart φ (apply_mem_imageFamily φ 𝒜) 1 b) = 1 :=
    kzPhi_of_commute (mapPart φ (apply_mem_imageFamily φ 𝒜) 1 a)
      (mapPart φ (apply_mem_imageFamily φ 𝒜) 1 b) h
  rw [h3] at h1
  have h2 := congr(GradedCompletion.component (imageFamily φ 𝒜) d $h1)
  rwa [GradedCompletion.component_map, GradedCompletion.component_one] at h2

end CommutativeImage


section Free

variable (X : Type*) [Finite X]

/-- There are finitely many words of a given length in finitely many letters. -/
theorem finite_words (d : ℕ) : {w : FreeMonoid X | w.length = d}.Finite :=
  List.finite_length_eq X d

/-- The homogeneous parts of a free algebra on finitely many letters are finite-dimensional. -/
theorem finiteDimensional_gradedPart (d : ℕ) :
    FiniteDimensional ℂ (FreeAlgebra.gradedPart ℂ X d) := by
  rw [FreeAlgebra.gradedPart_eq_span_basis]
  exact FiniteDimensional.span_of_finite ℂ ((finite_words X d).image _)

variable {X}

/-- A linear functional on a homogeneous noncommutative polynomial is the sum over the words of
its degree of the coefficient times the value on the word. -/
theorem apply_eq_sum_repr {d : ℕ} {x : FreeAlgebra ℂ X} (hx : x ∈ FreeAlgebra.gradedPart ℂ X d)
    (ℓ : FreeAlgebra ℂ X →ₗ[ℂ] ℂ) :
    ℓ x = ∑ w ∈ (finite_words X d).toFinset,
      (FreeAlgebra.basisFreeMonoid ℂ X).repr x w * ℓ (FreeAlgebra.basisFreeMonoid ℂ X w) := by
  classical
  have h1 := (FreeAlgebra.basisFreeMonoid ℂ X).linearCombination_repr x
  have h2 : ((FreeAlgebra.basisFreeMonoid ℂ X).repr x).support ⊆
      (finite_words X d).toFinset := by
    intro w hw
    exact (Set.Finite.mem_toFinset _).2
      ((FreeAlgebra.mem_gradedPart_iff ℂ X).1 hx w (Finsupp.mem_support_iff.1 hw))
  conv_lhs => rw [← h1]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  rw [Finset.sum_subset h2 fun w _ hw => by
    rw [Finsupp.notMem_support_iff.1 hw, zero_smul, map_zero]]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul, smul_eq_mul]

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- A function with values in the completed free algebra is differentiable as soon as all its
word coefficients are. -/
theorem dHasDerivAt_of_repr {S : 𝕜 → GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    {S' : GradedCompletion (FreeAlgebra.gradedPart ℂ X)} {x : 𝕜}
    (h : ∀ w : FreeMonoid X, HasDerivAt
      (fun y => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (S y)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length S') w) x) :
    DHasDerivAt (FreeAlgebra.gradedPart ℂ X) S S' x := by
  intro d ℓ
  have h1 : (fun y => ℓ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) d (S y))) =
      fun y => ∑ w ∈ (finite_words X d).toFinset,
        (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) d (S y)) w *
          ℓ (FreeAlgebra.basisFreeMonoid ℂ X w) :=
    funext fun y => apply_eq_sum_repr (GradedCompletion.component_mem d (S y)) ℓ
  rw [h1, apply_eq_sum_repr (GradedCompletion.component_mem d S') ℓ]
  refine HasDerivAt.fun_sum fun w hw => ?_
  have hw1 : w ∈ {w : FreeMonoid X | w.length = d} := (Set.Finite.mem_toFinset _).1 hw
  have hw' : w.length = d := hw1
  subst hw'
  exact (h w).mul_const _

omit [Finite X] in
/-- The word coefficients of a differentiable function with values in the completed free
algebra are differentiable. -/
theorem DHasDerivAt.repr {S : 𝕜 → GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    {S' : GradedCompletion (FreeAlgebra.gradedPart ℂ X)} {x : 𝕜}
    (h : DHasDerivAt (FreeAlgebra.gradedPart ℂ X) S S' x) (w : FreeMonoid X) :
    HasDerivAt
      (fun y => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (S y)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length S') w) x :=
  h w.length ((FreeAlgebra.basisFreeMonoid ℂ X).coord w)

/-- A function with values in the completed free algebra converges as soon as all its word
coefficients do. -/
theorem dTendsto_of_repr {ι : Type*} {l : Filter ι}
    {S : ι → GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    {S₀ : GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    (h : ∀ w : FreeMonoid X, Tendsto
      (fun i => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (S i)) w) l
      (𝓝 ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length S₀) w))) :
    DTendsto (FreeAlgebra.gradedPart ℂ X) S l S₀ := by
  intro d ℓ
  have h1 : (fun i => ℓ (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) d (S i))) =
      fun i => ∑ w ∈ (finite_words X d).toFinset,
        (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) d (S i)) w *
          ℓ (FreeAlgebra.basisFreeMonoid ℂ X w) :=
    funext fun i => apply_eq_sum_repr (GradedCompletion.component_mem d (S i)) ℓ
  rw [h1, apply_eq_sum_repr (GradedCompletion.component_mem d S₀) ℓ]
  refine tendsto_finsetSum _ fun w hw => ?_
  have hw1 : w ∈ {w : FreeMonoid X | w.length = d} := (Set.Finite.mem_toFinset _).1 hw
  have hw' : w.length = d := hw1
  subst hw'
  exact (h w).mul_const _

end Free

section Bridge

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The series `expS a c` is the exponential of `c a` in the graded completion. -/
theorem expS_eq_exp (a : 𝒜 1) (c : ℂ) :
    expS a c = GradedCompletion.exp (c • GradedCompletion.ofHomogeneous 𝒜 1 a) := by
  refine GradedCompletion.ext fun d => ?_
  rw [← map_smul, GradedCompletion.component_exp_ofHomogeneous_one, component_expS,
    Submodule.coe_smul, smul_pow, smul_smul]
  congr 1
  simp

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- Every linear functional of every component of the formal solution `P` is an analytic
function on the open unit disc. -/
theorem analyticOnNhd_solP (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) (d : ℕ)
    (ℓ : A →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun z => ℓ (GradedCompletion.component 𝒜 d (solP a ρ z)))
      (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) Metric.isOpen_ball
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h := wHasDerivAt_psum (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) hz' ℓ
  simp only [component_solP]
  exact h.differentiableAt.differentiableWithinAt

end Bridge

section FreeKZ

/-- The homogeneous parts of the free algebra on finitely many letters are finite-dimensional. -/
instance instFiniteDimensionalGradedPart (X : Type*) [Finite X] (d : ℕ) :
    FiniteDimensional ℂ (FreeAlgebra.gradedPart ℂ X d) :=
  finiteDimensional_gradedPart X d

/-- A letter of the free algebra, as an element of degree one. -/
noncomputable def letter {X : Type*} (x : X) : FreeAlgebra.gradedPart ℂ X 1 :=
  ⟨FreeAlgebra.ι ℂ x, by
    rw [FreeAlgebra.gradedPart, pow_one]
    exact Submodule.subset_span ⟨x, rfl⟩⟩

variable {X : Type*} [Finite X]

/-- In the completed free algebra, a solution of the reduced Knizhnik–Zamolodchikov equation
on the domain `lens`, given through its word coefficients, of the form `f(z) exp (log z a)`
with `f` analytic near `0` and `f(0) = 1`, is the solution `kzG0`. -/
theorem free_eq_kzG0 (a b : FreeAlgebra.gradedPart ℂ X 1)
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    (hsol : ∀ z ∈ lens, ∀ w : FreeMonoid X, HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (G t)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) * G z))
        w) z)
    (hasym : ∃ f : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X),
      (∃ r > 0, ∀ w : FreeMonoid X, AnalyticOnNhd ℂ
        (fun z => (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (f z)) w)
        (Metric.ball 0 r)) ∧ f 0 = 1 ∧
      ∀ z ∈ lens, G z = f z * GradedCompletion.exp
        (Complex.log z • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a)) :
    ∀ z ∈ lens, G z = kzG0 a b z := by
  obtain ⟨f, ⟨r, hr, han⟩, hf0, hGf⟩ := hasym
  refine eq_kzG0_of_asymptotics a b (G := G) (F := f)
    (fun z hz => dHasDerivAt_of_repr (hsol z hz)) ?_ (fun z hz => by
      rw [expS_eq_exp]
      exact hGf z hz)
  refine dTendsto_of_repr fun w => ?_
  have h1 := (han w 0 (Metric.mem_ball_self hr)).continuousAt.tendsto
  rw [hf0] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- In the completed free algebra, a solution of the reduced Knizhnik–Zamolodchikov equation
on the domain `lens`, given through its word coefficients, of the form
`g(1 - z) exp (log (1 - z) b)` with `g` analytic near `0` and `g(0) = 1`, is the solution
`kzG1`. -/
theorem free_eq_kzG1 (a b : FreeAlgebra.gradedPart ℂ X 1)
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    (hsol : ∀ z ∈ lens, ∀ w : FreeMonoid X, HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (G t)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) * G z))
        w) z)
    (hasym : ∃ g : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X),
      (∃ r > 0, ∀ w : FreeMonoid X, AnalyticOnNhd ℂ
        (fun z => (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (g z)) w)
        (Metric.ball 0 r)) ∧ g 0 = 1 ∧
      ∀ z ∈ lens, G z = g (1 - z) * GradedCompletion.exp
        (Complex.log (1 - z) • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b)) :
    ∀ z ∈ lens, G z = kzG1 a b z := by
  obtain ⟨g, ⟨r, hr, han⟩, hg0, hGg⟩ := hasym
  refine eq_kzG1_of_asymptotics a b (G := G) (F := g)
    (fun z hz => dHasDerivAt_of_repr (hsol z hz)) ?_ (fun z hz => by
      rw [expS_eq_exp]
      exact hGg z hz)
  refine dTendsto_of_repr fun w => ?_
  have h1 := (han w 0 (Metric.mem_ball_self hr)).continuousAt.tendsto
  rw [hg0] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- In the completed free algebra, `kzG0` is a solution of the reduced
Knizhnik–Zamolodchikov equation on the domain `lens`, in terms of word coefficients. -/
theorem free_hasDerivAt_kzG0 (a b : FreeAlgebra.gradedPart ℂ X 1) {z : ℂ} (hz : z ∈ lens)
    (w : FreeMonoid X) : HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (kzG0 a b t)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) *
            kzG0 a b z)) w) z :=
  (dHasDerivAt_kzG0_of_mem_lens a b hz).repr w

/-- In the completed free algebra, `kzG1` is a solution of the reduced
Knizhnik–Zamolodchikov equation on the domain `lens`, in terms of word coefficients. -/
theorem free_hasDerivAt_kzG1 (a b : FreeAlgebra.gradedPart ℂ X 1) {z : ℂ} (hz : z ∈ lens)
    (w : FreeMonoid X) : HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (kzG1 a b t)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) *
            kzG1 a b z)) w) z :=
  (dHasDerivAt_kzG1_of_mem_lens a b hz).repr w

/-- In the completed free algebra, `kzG0 a b z` is `f(z) exp (log z a)` with `f` analytic on
the unit disc and `f(0) = 1`. -/
theorem free_asymptotics_kzG0 (a b : FreeAlgebra.gradedPart ℂ X 1) :
    ∃ f : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X),
      (∃ r > 0, ∀ w : FreeMonoid X, AnalyticOnNhd ℂ
        (fun z => (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (f z)) w)
        (Metric.ball 0 r)) ∧ f 0 = 1 ∧
      ∀ z ∈ lens, kzG0 a b z = f z * GradedCompletion.exp
        (Complex.log z • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a) :=
  ⟨solP a fun _ => -b, ⟨1, one_pos, fun w => analyticOnNhd_solP a (wConv_const_neg b) w.length
    ((FreeAlgebra.basisFreeMonoid ℂ X).coord w)⟩, solP_zero _ _, fun z _ => by
      rw [← expS_eq_exp]
      rfl⟩

/-- In the completed free algebra, `kzG1 a b z` is `g(1 - z) exp (log (1 - z) b)` with `g`
analytic on the unit disc and `g(0) = 1`. -/
theorem free_asymptotics_kzG1 (a b : FreeAlgebra.gradedPart ℂ X 1) :
    ∃ g : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X),
      (∃ r > 0, ∀ w : FreeMonoid X, AnalyticOnNhd ℂ
        (fun z => (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (g z)) w)
        (Metric.ball 0 r)) ∧ g 0 = 1 ∧
      ∀ z ∈ lens, kzG1 a b z = g (1 - z) * GradedCompletion.exp
        (Complex.log (1 - z) • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) :=
  ⟨solP b fun _ => -a, ⟨1, one_pos, fun w => analyticOnNhd_solP b (wConv_const_neg a) w.length
    ((FreeAlgebra.basisFreeMonoid ℂ X).coord w)⟩, solP_zero _ _, fun z _ => by
      rw [← expS_eq_exp]
      rfl⟩

/-- In the completed free algebra, every solution of the reduced Knizhnik–Zamolodchikov
equation on the domain `lens`, given through its word coefficients, is `kzG0` times a constant
on the right. -/
theorem free_exists_eq_kzG0_mul (a b : FreeAlgebra.gradedPart ℂ X 1)
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X)}
    (hsol : ∀ z ∈ lens, ∀ w : FreeMonoid X, HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (G t)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) * G z))
        w) z) :
    ∃ C : GradedCompletion (FreeAlgebra.gradedPart ℂ X), ∀ z ∈ lens, G z = kzG0 a b z * C :=
  ⟨Ring.inverse (kzG0 a b 2⁻¹) * G 2⁻¹,
    eq_mul_const_of_linear_ode isOpen_lens convex_lens.isPreconnected
      (fun x _ => component_zero_kzOmega a b x)
      (fun x hx => dHasDerivAt_kzG0_of_mem_lens a b hx)
      (fun z hz => dHasDerivAt_of_repr (hsol z hz)) half_mem_lens
      (by rw [← mul_assoc, mul_inverse (component_zero_kzG0 a b _), one_mul])⟩

/-- In the completed free algebra, a solution of the reduced Knizhnik–Zamolodchikov equation,
given through its word coefficients, times a constant on the right is again a solution. -/
theorem free_hasDerivAt_mul_const (a b : FreeAlgebra.gradedPart ℂ X 1)
    {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ X)} {z : ℂ}
    (hsol : ∀ w : FreeMonoid X, HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (G t)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) * G z))
        w) z)
    (C : GradedCompletion (FreeAlgebra.gradedPart ℂ X)) (w : FreeMonoid X) : HasDerivAt
      (fun t => (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length (G t * C)) w)
      ((FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) w.length
          ((z⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 a +
            (z - 1)⁻¹ • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 b) *
            (G z * C))) w) z := by
  have h := ((dHasDerivAt_of_repr hsol).mul_const C).repr w
  rwa [mul_assoc] at h

omit [Finite X] in
/-- In the completed free algebra, the coefficient of a one-letter word `u` in the product of
`c x + d y`, for letters `x` and `y`, with a series `S`: the constant term of `S` times `c` if
`u` is the letter `x`, plus the constant term of `S` times `d` if `u` is the letter `y`. -/
theorem free_repr_of_letter_mul [DecidableEq X] (c d : ℂ) (x y u : X)
    (S : GradedCompletion (FreeAlgebra.gradedPart ℂ X)) :
    (FreeAlgebra.basisFreeMonoid ℂ X).repr
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) (FreeMonoid.of u).length
          ((c • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 (letter x) +
            d • GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 (letter y)) * S))
        (FreeMonoid.of u) =
      ((if u = x then c else 0) + if u = y then d else 0) *
        (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) (1 : FreeMonoid X).length S)
          1 := by
  have key : ∀ v : X, (FreeAlgebra.basisFreeMonoid ℂ X).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) 1
        (GradedCompletion.ofHomogeneous (FreeAlgebra.gradedPart ℂ X) 1 (letter v) * S))
      (FreeMonoid.of u) = (if u = v then 1 else 0) *
        (FreeAlgebra.basisFreeMonoid ℂ X).repr
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ X) 0 S) 1 := by
    intro v
    have h1 := component_ofHomogeneous_one_mul (letter v) S 0
    rw [zero_add] at h1
    have hv : ((letter v : FreeAlgebra.gradedPart ℂ X 1) : FreeAlgebra ℂ X) =
        FreeAlgebra.basisFreeMonoid ℂ X (FreeMonoid.of v) := by
      rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of]
      rfl
    have h2 : FreeMonoid.ofList ((FreeMonoid.toList (FreeMonoid.of u)).take 1) =
        FreeMonoid.of u := rfl
    have h3 : FreeMonoid.ofList ((FreeMonoid.toList (FreeMonoid.of u)).drop 1) =
        (1 : FreeMonoid X) := rfl
    rw [h1, FreeAlgebra.repr_mul_of_mem_gradedPart (letter v).2, h2, h3, hv,
      Module.Basis.repr_self]
    classical
    rw [Finsupp.single_apply]
    by_cases huv : u = v
    · rw [if_pos (by rw [huv]), if_pos huv]
    · rw [if_neg (fun e => huv (FreeMonoid.of_injective e).symm), if_neg huv]
  rw [FreeMonoid.length_of, FreeMonoid.length_one, add_mul, smul_mul_assoc, smul_mul_assoc,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, key, key, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

end FreeKZ

end KZAssociator
