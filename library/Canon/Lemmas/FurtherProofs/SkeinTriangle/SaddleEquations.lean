/-
Equations of the changes of a crossing with the angles of the matrices of rank one.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleEquations
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Axis

/-!
# Equations of the changes over the symmetric matrices

The surfaces of the changes of a crossing are given by the symmetric matrices of rank one.  So local
equations of these matrices give local equations of the surfaces.  The matrices do not change where
the pictures of the crossing do not.

## Main results

* `FurtherProofs.SkeinTriangle.IsSaddleRadius.isEquationSystem`: the surfaces have the equations
  of the matrices of rank one.
* `FurtherProofs.SkeinTriangle.IsSaddleRadius.exists_saddleEquations`: equations of the pictures
  and of their changes which are these equations up to factors and conjugation.
-/

open scoped ComplexConjugate ContDiff Manifold Topology
open Function Manifold Set
open InstantonFloer.CubeExample
open FurtherProofs.InstantonKnot.Circuit (coe_root root sum_re_mul_conj_root_mul sum_root)
open FurtherProofs.SingularCube (SaddleEquations)

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- Combinations of two roots of one. -/
private theorem exists_sum_eq {v : Fin 3 → ℝ} {n : Fin 3} (hv : ∀ m ≠ n, v m ≠ 0) (z : ℂ) :
    ∃ w : Fin 3 → ℝ, ∑ k, (2 * v k * w k : ℝ) * (root k : ℂ) = z := by
  refine ⟨fun m => ((z * conj (root m : ℂ)).re - (z * conj (root n : ℂ)).re) / (3 * v m), ?_⟩
  have h1 (k : Fin 3) : 2 * v k * (((z * conj (root k : ℂ)).re - (z * conj (root n : ℂ)).re) /
      (3 * v k)) = 2 / 3 * ((z * conj (root k : ℂ)).re - (z * conj (root n : ℂ)).re) := by
    by_cases hk : k = n
    · simp [hk]
    · have := hv k hk
      field_simp
  simp only [h1]
  have h2 := sum_re_mul_conj_root_mul z
  have h3 := sum_root
  push_cast
  simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, h2, h3]
  push_cast
  ring

/-- Two of three numbers are not zero, or two of them are zero. -/
private theorem exists_forall_ne (v : Fin 3 → ℝ) :
    (∃ n, ∀ m ≠ n, v m ≠ 0) ∨ ∃ n, ∀ m ≠ n, v m = 0 := by
  simp [Fin.exists_fin_succ, Fin.forall_fin_succ]
  tauto

/-- The direction of the diagonal is a cube root of one only in the middle of a change. -/
private theorem saddleTime_eq_zero_of_eq {j k : Fin 3} {t c : ℝ} (hc : 0 < c)
    (h : turnAxis j t = c * root k) : saddleTime t = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j + 2 + m = k := ⟨k - (j + 2), add_sub_cancel _ _⟩
  rw [turnAxis_eq, root_add (j + 2), Circle.coe_mul, mul_left_comm] at h
  have h := mul_left_cancel₀ (Circle.coe_ne_zero _) h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  fin_cases m <;> simp [coe_root] at h1 h2
  · exact h2
  · linarith
  · linarith

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The derivative of the matrix. -/
private theorem IsSaddleRadius.fderiv_saddleMap (hh : IsSaddleRadius h) (j : ZMod 3)
    (x y : ℝ × EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (saddleMap h j) x y =
      (fderiv ℝ h x y • turnAxis j x.1 + (h x * y.1) • deriv (turnAxis j) x.1, √3 • y.2) := by
  have h1 := (hh.contDiff.differentiable (by simp) x).hasFDerivAt.smul
    (((contDiff_turnAxis j).differentiable (by simp) x.1).hasDerivAt.hasFDerivAt.comp x
      hasFDerivAt_fst)
  have h2 : saddleMap h j = fun x => ((h • turnAxis j ∘ Prod.fst) x, (√3 • Prod.snd) x) :=
    funext fun x => Prod.ext Complex.real_smul.symm rfl
  rw [h2, (h1.prodMk (hasFDerivAt_snd.const_smul √3)).fderiv]
  refine Prod.ext ?_ rfl
  simp [add_comm, mul_assoc]

/-- The tangent vector `v wᵀ + w vᵀ` of the matrices of rank one. -/
private def tangent (v w : EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (∑ k, (2 * v k * w k : ℝ) * (root k : ℂ),
    WithLp.toLp 2 fun k => v (k + 1) * w (k + 2) + w (k + 1) * v (k + 2))

private theorem IsSaddleRadius.nonneg (hh : IsSaddleRadius h)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : 0 ≤ h x := by
  rcases lt_or_ge (‖x.2‖ ^ 2) (7 / 8) with hx | hx
  exacts [(hh.pos x.1 hx).le, (hh.eq_zero x.1 hx).ge]

/-- The diagonal decreases with the distance from the centre. -/
private theorem IsSaddleRadius.fderiv_nonpos (hh : IsSaddleRadius h)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : fderiv ℝ h x (0, x.2) ≤ 0 := by
  have h1 : Antitone fun s : ℝ => h (x.1, Real.exp s • x.2) := fun s s' hs => hh.antitone _ (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr)
  have h2 : HasDerivAt (fun s : ℝ => (x.1, Real.exp s • x.2)) (0, x.2) 0 := by
    have h3 := (hasDerivAt_const (0 : ℝ) x.1).prodMk ((Real.hasDerivAt_exp 0).smul_const x.2)
    rwa [Real.exp_zero, one_smul] at h3
  have h3 : HasFDerivAt h (fderiv ℝ h x) (x.1, Real.exp 0 • x.2) := by
    rw [Real.exp_zero, one_smul]
    exact (hh.contDiff.differentiable (by simp) x).hasFDerivAt
  exact (h3.comp_hasDerivAt (0 : ℝ) h2).deriv ▸ h1.deriv_nonpos

/-- Along a change and along the matrices of rank one the diagonal moves in all directions, while
the other entries are fixed. -/
private theorem eq_top (hh : IsSaddleRadius h) {j : Fin 3} {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hx : saddleMap h j x =
      (∑ k, (v k : ℂ) ^ 2 * root k, WithLp.toLp 2 fun k => v (k + 1) * v (k + 2)))
    {Q : Submodule ℝ ℂ} (hQ : ∀ τ w, fderiv ℝ h x (τ, -(√3)⁻¹ • (tangent v w).2) • turnAxis j x.1 +
      (h x * τ) • deriv (turnAxis j) x.1 + (tangent v w).1 ∈ Q) : Q = ⊤ := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
  simp only [saddleMap] at h1 h2
  set e := turnAxis j x.1
  have he (h0 : h x ≠ 0) : e ∈ Q := by
    have h3 : (tangent v v).1 = (2 * h x) • e := by
      rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc, h1, Finset.mul_sum]
      change ∑ k, ((2 * v k * v k : ℝ) * root k : ℂ) = _
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have h4 : -(√3)⁻¹ • (tangent v v).2 = (-2 : ℝ) • x.2 := by
      have h5 : (tangent v v).2 = (2 : ℝ) • √3 • x.2 := by
        rw [h2]
        ext k
        simp [tangent, two_mul]
      rw [h5, smul_comm (2 : ℝ), smul_smul, neg_mul, inv_mul_cancel₀ (by positivity), neg_one_smul,
        neg_smul]
    have h5 := hQ 0 v
    have h6 : ((0 : ℝ), (-2 : ℝ) • x.2) = (-2 : ℝ) • ((0 : ℝ), x.2) := by simp
    rw [h3, h4, h6, map_smul, mul_zero, zero_smul, add_zero, ← add_smul, smul_eq_mul] at h5
    refine (Q.smul_mem_iff ?_).1 h5
    have h7 := (hh.nonneg x).lt_of_ne h0.symm
    nlinarith [hh.fderiv_nonpos x]
  have hT (w : EuclideanSpace ℝ (Fin 3)) : (tangent v w).1 ∈ Q := by
    have h3 := hQ 0 w
    rw [mul_zero, zero_smul, add_zero] at h3
    by_cases h0 : h x = 0
    · have h4 : IsLocalMin h x := .of_forall fun y => h0 ▸ hh.nonneg y
      rwa [h4.fderiv_eq_zero, zero_apply, zero_smul, zero_add] at h3
    · exact (Q.add_mem_iff_right (Q.smul_mem _ (he h0))).1 h3
  rcases exists_forall_ne v with ⟨n, hn⟩ | ⟨n, hn⟩
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, rfl⟩ := exists_sum_eq hn z
    exact hT (WithLp.toLp 2 w)
  · have hn0 : v n ≠ 0 := fun h3 => hv (PiLp.ext fun m => by
      by_cases hm : m = n
      exacts [hm ▸ h3, hn m hm])
    rw [Finset.sum_eq_single n (fun m _ hm => by rw [hn m hm]; simp) (by simp)] at h1
    have h0 : h x ≠ 0 := fun h0 => by simp [h0, hn0] at h1
    have hh0 := (hh.nonneg x).lt_of_ne h0.symm
    have h3 : e = (v n ^ 2 / h x : ℝ) * root n := by
      have h4 : (h x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
      push_cast
      field_simp
      linear_combination h1
    have h4 := saddleTime_eq_zero_of_eq (by positivity) h3
    have h5 : deriv (turnAxis j) x.1 = root (j + 2) * -(√3 * Complex.I) := by
      rw [saddleTime_eq_zero h4, show turnAxis j = _ from funext (turnAxis_eq j)]
      refine ((((hasDerivAt_saddleTime_half.ofReal_comp.mul_const _).mul_const _).const_sub
        1).div_const 2 |>.const_mul _).deriv.trans ?_
      push_cast
      ring
    have h6 : deriv (turnAxis j) x.1 ∈ Q := by
      have h7 := hQ 1 0
      rw [Q.add_mem_iff_left (hT 0), Q.add_mem_iff_right (Q.smul_mem _ (he h0)), mul_one] at h7
      exact (Q.smul_mem_iff h0).1 h7
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨y, rfl⟩ : ∃ y, z = root (j + 2) * y :=
      ⟨(root (j + 2) : ℂ)⁻¹ * z, (mul_inv_cancel_left₀ (Circle.coe_ne_zero _) z).symm⟩
    have h7 : (root (j + 2) * y : ℂ) = (2 * y.re) • e + -(y.im / √3) • deriv (turnAxis j) x.1 := by
      rw [h5, show e = _ from turnAxis_eq j x.1, h4, ← mul_smul_comm, ← mul_smul_comm, ← mul_add]
      congr 1
      apply Complex.ext <;> simp
      field_simp
    exact h7 ▸ Q.add_mem (Q.smul_mem _ (he h0)) (Q.smul_mem _ h6)

variable {ι : Type*} {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))}
  {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}

/-- The derivative of an equation of the matrices of rank one vanishes on their tangent vectors. -/
private theorem fderiv_tangent
    (hf : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f) {i : ι}
    {A : ℂ × EuclideanSpace ℝ (Fin 3)} (hA : A ∈ U i) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hAv : A = (∑ k, (v k : ℂ) ^ 2 * root k, WithLp.toLp 2 fun k => v (k + 1) * v (k + 2)))
    (w : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (f i) A (tangent v w) = 0 := by
  let B (v : EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
    (∑ k, (v k : ℂ) ^ 2 * root k, WithLp.toLp 2 fun k => v (k + 1) * v (k + 2))
  have h1 (s : ℝ) : B (v + s • w) = A + s • tangent v w + s ^ 2 • B w := by
    rw [hAv]
    refine Prod.ext ?_ (PiLp.ext fun k => ?_)
    · simp [B, tangent, Fin.sum_univ_three]
      ring
    · simp [B, tangent]
      ring
  have h2 : HasDerivAt (fun s : ℝ => B (v + s • w)) (tangent v w) 0 := by
    simp only [h1]
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const (tangent v w)).const_add A).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (B w))).congr_deriv (by simp)
  have h3 : B (v + (0 : ℝ) • w) = A := (h1 0).trans (by simp)
  have hf' := (hf.contMDiffOn i).contDiffOn.contDiffAt ((hf.isOpen i).mem_nhds hA)
  have h4 : HasFDerivAt (f i) (fderiv ℝ (f i) A) (B (v + (0 : ℝ) • w)) := by
    rw [h3]
    exact (hf'.differentiableAt (by simp)).hasFDerivAt
  have h5 : ∀ᶠ s : ℝ in 𝓝 0, f i (B (v + s • w)) = 0 := by
    have h6 : ContinuousAt (fun s : ℝ => v + s • w) 0 := by fun_prop
    filter_upwards [h2.continuousAt.eventually_mem (h3.symm ▸ (hf.isOpen i).mem_nhds hA),
      h6.eventually_ne (by simpa using hv)] with s hs hs'
    exact (hf.eq_zero_iff hs).2 ⟨_, hs', rfl⟩
  exact ((h4.comp_hasDerivAt (0 : ℝ) h2).congr_of_eventuallyEq
    (h5.mono fun _ hs => hs.symm)).unique (hasDerivAt_const 0 0)

/-- The equations of the matrices of rank one have simple zeros along the changes. -/
private theorem IsSaddleRadius.surjective_fderiv (hh : IsSaddleRadius h)
    (hf : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f) {i : ι} {j : ZMod 3}
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : saddleMap h j x ∈ U i)
    (hx' : saddleMap h j x ∈ cone) :
    Surjective (fderiv ℝ (f i ∘ saddleMap h j) x) := by
  obtain ⟨v, hv, hA⟩ := hx'
  have hf' := ((hf.contMDiffOn i).contDiffOn.contDiffAt
    ((hf.isOpen i).mem_nhds hx)).differentiableAt (by simp)
  have h1 := fderiv_comp x hf' ((contDiff_saddleMap hh j).differentiable (by simp) x)
  have hD := hf.surjective hx ⟨v, hv, hA⟩
  rw [mfderiv_eq_fderiv] at hD
  set D := fderiv ℝ (f i) (saddleMap h j x)
  let R : Submodule ℝ ℂ := LinearMap.range (fderiv ℝ (f i ∘ saddleMap h j) x).toLinearMap
  have hR (y : ℝ × EuclideanSpace ℝ (Fin 3)) : D (fderiv ℝ h x y • turnAxis j x.1 +
      (h x * y.1) • deriv (turnAxis j) x.1, √3 • y.2) ∈ R :=
    ⟨y, by rw [← hh.fderiv_saddleMap, h1]; rfl⟩
  have hQ : R.comap (D.toLinearMap ∘ₗ LinearMap.inl ℝ ℂ (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    eq_top hh hv hA fun τ w => by
      have h2 := hR (τ, -(√3)⁻¹ • (tangent v w).2)
      rw [← add_zero (D _), ← fderiv_tangent hf hx hv hA w, ← map_add, smul_smul, mul_neg,
        mul_inv_cancel₀ (by positivity), neg_one_smul] at h2
      rwa [show ((_, -(tangent v w).2) : ℂ × _) + tangent v w = (_ + (tangent v w).1, 0) from
        Prod.ext rfl (neg_add_cancel _)] at h2
  intro c
  obtain ⟨⟨z, r⟩, rfl⟩ := hD c
  have h2 := hR (0, (√3)⁻¹ • r)
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, mul_zero, zero_smul, add_zero] at h2
  have h3 : D (z - fderiv ℝ h x (0, (√3)⁻¹ • r) • turnAxis j x.1, 0) ∈ R := hQ.ge trivial
  have h4 := R.add_mem h2 h3
  rwa [← map_add, Prod.mk_add_mk, add_sub_cancel, add_zero] at h4

/-- The equations of the matrices of rank one are equations of the surfaces of the changes. -/
theorem IsSaddleRadius.isEquationSystem (hh : IsSaddleRadius h)
    (hf : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f) (j : ZMod 3) :
    IsEquationSystem 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) {x | saddleMap h j x ∈ cone}
      (fun i => saddleMap h j ⁻¹' U i) fun i => f i ∘ saddleMap h j where
  isOpen i := (hf.isOpen i).preimage (contDiff_saddleMap hh j).continuous
  contMDiffOn i :=
    (hf.contMDiffOn i).comp (contDiff_saddleMap hh j).contMDiff.contMDiffOn subset_rfl
  eq_zero_iff hx := hf.eq_zero_iff hx
  surjective hx hx' := by
    rw [mfderiv_eq_fderiv]
    exact hh.surjective_fderiv hf hx hx'
  isConformalAt hx hx' := (hf.isConformalAt hx hx').comp (contDiff_saddleMap hh j).contMDiff

/-- Before a change the matrices rest. -/
theorem IsSaddleRadius.saddleMap_of_le (hh : IsSaddleRadius h) (j : ZMod 3)
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : x.1 ≤ 1 / 8) :
    saddleMap h j x = saddleMap h j (0, x.2) := by
  have h1 := hh.eq_of_rest x.2 (.inl hx)
  rw [saddleMap, saddleMap, h1, turnAxis_of_le j hx, turnAxis_of_le j (t := 0) (by norm_num)]

/-- After a change the matrices are those of the next picture. -/
theorem IsSaddleRadius.saddleMap_of_ge (hh : IsSaddleRadius h) (j : ZMod 3)
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 7 / 8 ≤ x.1) :
    saddleMap h j x = saddleMap h (j - 1) (0, x.2) := by
  have h1 := hh.eq_of_rest x.2 (.inr hx)
  rw [saddleMap, saddleMap, h1, turnAxis_of_ge j hx, turnAxis_of_le (j - 1) (by norm_num),
    sub_add_cancel]

/-- Near the boundary of the ball and outside the matrices do not change. -/
theorem IsSaddleRadius.saddleMap_of_far (hh : IsSaddleRadius h) (j k : ZMod 3) (t : ℝ)
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 7 / 8 ≤ ‖x.2‖ ^ 2) :
    saddleMap h j x = saddleMap h k (t, x.2) := by
  have h1 := hh.eq_zero x.1 hx
  have h2 := hh.eq_zero t hx
  rw [saddleMap, saddleMap, h1, h2, Complex.ofReal_zero, zero_mul, zero_mul]

/-- The equations of the matrices of rank one are equations of the pictures. -/
private theorem IsSaddleRadius.isEquationSystem_still (hh : IsSaddleRadius h)
    (hf : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f) (j : ZMod 3) :
    IsEquationSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) {q | turnEquation j (0, q) = 0}
      (fun i => {q | saddleMap h j (0, q) ∈ U i}) fun i q => f i (saddleMap h j (0, q)) := by
  have hs : ContDiff ℝ ∞ fun q => saddleMap h j (0, q) :=
    (contDiff_saddleMap hh j).comp (contDiff_prodMk_right 0)
  have h0 (q : EuclideanSpace ℝ (Fin 3)) := hh.turnEquation_eq_zero_iff j (0, q)
  refine ⟨fun i => (hf.isOpen i).preimage hs.continuous,
    fun i => (hf.contMDiffOn i).comp hs.contMDiff.contMDiffOn subset_rfl,
    fun {i q} hq => (hf.eq_zero_iff hq).trans (h0 q).symm, fun {i q} hq hq' c => ?_,
    fun hq hq' => (hf.isConformalAt hq hq').comp hs.contMDiff⟩
  obtain ⟨⟨τ, p⟩, rfl⟩ := hh.surjective_fderiv hf hq ((h0 q).1 hq') c
  have h1 : HasFDerivAt (f i ∘ saddleMap h j) (fderiv ℝ (f i ∘ saddleMap h j) (0, q)) (0, q) :=
    ((((hf.contMDiffOn i).contDiffOn.contDiffAt ((hf.isOpen i).mem_nhds hq)).comp (0, q)
      (contDiff_saddleMap hh j).contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (f i ∘ saddleMap h j) (0, q) (τ, 0) = 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (s * τ, q)) (τ, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const τ).prodMk (hasDerivAt_const (0 : ℝ) q)
    refine ((HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rwa [zero_mul]) h3).congr_of_eventuallyEq
      (f₁ := fun _ => f i (saddleMap h j (0, q))) ?_).unique (hasDerivAt_const 0 _)
    have h4 : ∀ᶠ s : ℝ in 𝓝 0, s * τ < 1 / 8 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
    filter_upwards [h4] with s hs
    exact congrArg (f i) (hh.saddleMap_of_le j (x := (s * τ, q)) hs.le).symm
  refine ⟨p, ?_⟩
  rw [mfderiv_eq_fderiv]
  refine (congrArg (fun L => L p) (h1.comp q (hasFDerivAt_prodMk_right 0 q)).fderiv).trans ?_
  rw [ContinuousLinearMap.comp_apply, ← zero_add (fderiv ℝ _ _ (ContinuousLinearMap.inr ℝ _ _ p)),
    ← h2, ← map_add]
  simp

/-- Two equations which come from the same map to the matrices agree. -/
private theorem isConformalAt_of_eventuallyEq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A A' : V → ℂ × EuclideanSpace ℝ (Fin 3)} {e e' : V → ℂ} {x : V} (hU : cone ⊆ ⋃ i, U i)
    (he : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ e) (he' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ e')
    (h0 : e x = 0 → A x ∈ cone) (h0' : e' x = 0 → A' x ∈ cone)
    (h1 : ∀ i, A x ∈ U i → IsConformalAt 𝓘(ℝ, V) e (f i ∘ A) x)
    (h1' : ∀ i, A' x ∈ U i → IsConformalAt 𝓘(ℝ, V) e' (f i ∘ A') x) (hA : A =ᶠ[𝓝 x] A') :
    IsConformalAt 𝓘(ℝ, V) e e' x := by
  by_cases hx : A x ∈ cone
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hx)
    exact (h1 i hi).trans
      ((h1' i (hA.self_of_nhds ▸ hi)).congr .rfl (hA.fun_comp (f i))).symm
  · exact .of_ne_zero (.of_forall he) (.of_forall he') (mt h0 hx)
      (mt h0' (hA.self_of_nhds ▸ hx))

/-- **Equations of the changes with the angles of the matrices of rank one.** -/
theorem IsSaddleRadius.exists_saddleEquations (hh : IsSaddleRadius h)
    (hf : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f) (hU : cone ⊆ ⋃ i, U i) :
    ∃ T : SaddleEquations, ∀ i j,
      (∀ x, saddleMap h j x ∈ U i → IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (T.moving j)
        (f i ∘ saddleMap h j) x) ∧
      ∀ q, saddleMap h j (0, q) ∈ U i → IsConformalAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (T.still j)
        (fun q => f i (saddleMap h j (0, q))) q := by
  have h0 := hh.turnEquation_eq_zero_iff
  have hS (j : ZMod 3) : {x | saddleMap h j x ∈ cone} = {x | turnEquation j x = 0} :=
    ext fun x => (h0 j x).symm
  choose m hm hm' using fun j => (SingularCube.isEquation_turnEquation j).exists_isConformalAt
    isClosed_univ (hS j ▸ hh.isEquationSystem hf j) fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ((h0 j x).1 hx.1))
      exact mem_iUnion.2 ⟨i, hi⟩
  choose s hs hs' using fun j => (SingularCube.isEquation_first j).exists_isConformalAt
    isClosed_univ (hh.isEquationSystem_still hf j) fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ((h0 j (0, q)).1 hq.1))
      exact mem_iUnion.2 ⟨i, hi⟩
  have h1 {q : EuclideanSpace ℝ (Fin 3)} (hq : 1 ≤ ‖q‖) : ∀ᶠ q' in 𝓝 q, 7 / 8 < ‖q'‖ ^ 2 :=
    continuousAt_const.eventually_lt (by fun_prop) (by nlinarith)
  have h2 (j k : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
      (hx : saddleMap h j =ᶠ[𝓝 x] fun x => saddleMap h k (0, x.2)) :
      IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (m j) (s k ∘ Prod.snd) x :=
    isConformalAt_of_eventuallyEq hU (hm j).contMDiff
      ((hs k).contMDiff.comp contDiff_snd.contMDiff)
      (fun h3 => (h0 j x).1 (((hm j).eq_zero_iff x).1 h3))
      (fun h3 => (h0 k (0, x.2)).1 (((hs k).eq_zero_iff x.2).1 h3))
      (fun i hi => hm' j i x ⟨hi, trivial⟩)
      (fun i hi => (hs' k i x.2 ⟨hi, trivial⟩).comp contDiff_snd.contMDiff) hx
  have h3 (j k : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 1 ≤ ‖x.2‖) :
      saddleMap h j =ᶠ[𝓝 x] fun x => saddleMap h k (0, x.2) :=
    (continuousAt_snd.eventually (h1 hx)).mono fun y hy => hh.saddleMap_of_far j k 0 hy.le
  exact ⟨{
    still := s
    moving := m
    isEquation_still := hs
    isEquation_moving := hm
    isConformalAt_still := fun j k q hq => isConformalAt_of_eventuallyEq hU (hs j).contMDiff
      (hs k).contMDiff (fun h3 => (h0 j (0, q)).1 (((hs j).eq_zero_iff q).1 h3))
      (fun h3 => (h0 k (0, q)).1 (((hs k).eq_zero_iff q).1 h3))
      (fun i hi => hs' j i q ⟨hi, trivial⟩) (fun i hi => hs' k i q ⟨hi, trivial⟩)
      ((h1 hq).mono fun q hq => hh.saddleMap_of_far j k 0 (x := (0, q)) hq.le)
    isConformalAt_early := fun j x hx => h2 j j (hx.elim (fun hx => by
      have h4 : ∀ᶠ y in 𝓝 x, y.1 < 1 / 8 := continuousAt_fst.eventually_lt continuousAt_const
        (by linarith)
      exact h4.mono fun y hy => hh.saddleMap_of_le j hy.le) (h3 j j))
    isConformalAt_late := fun j x hx => h2 j (j - 1) (hx.elim (fun hx => by
      have h4 : ∀ᶠ y in 𝓝 x, 7 / 8 < y.1 := continuousAt_const.eventually_lt continuousAt_fst
        (by linarith)
      exact h4.mono fun y hy => hh.saddleMap_of_ge j hy.le) (h3 j (j - 1))) },
    fun i j => ⟨fun x hx => hm' j i x ⟨hx, trivial⟩, fun q hq => hs' j i q ⟨hq, trivial⟩⟩⟩

end FurtherProofs.SkeinTriangle
