/-
Multiples of a complex function which are close to another function with the same zeros.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Multiples of a function close to another one

Two complex functions `z` and `v` on a manifold vanish on a compact set `K` and are submersions
there, with the same kernel.  So the derivative of `v` is a real linear function of that of `z`, and
near each point of `K` its complex linear part is larger than the other one, or the other way
round.  A multiple of `z`, or of its conjugate, can then be joined to `v` by a segment of
submersions, and it can be chosen equal to `v` on a curve which is not tangent to `K`.

## Main results

* `FurtherProofs.Orbifold.exists_contMDiffAt_mul_eq`: quotients along a curve.
* `FurtherProofs.Orbifold.exists_multiples`: the multiples.
* `FurtherProofs.Orbifold.surjective_mfderiv_smul_add_smul`: the segment.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- A real linear map of the complex numbers whose complex linear part is larger than the other one
takes all values. -/
theorem exists_mul_add_mul_conj_eq {A B : ℂ} (h : ‖B‖ < ‖A‖) (c : ℂ) :
    ∃ z, A * z + B * conj z = c := by
  have h1 : ((Complex.normSq A - Complex.normSq B : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_ne_zero.2 (sub_pos.2 (by gcongr)).ne'
  have h2 : ((Complex.normSq A - Complex.normSq B : ℝ) : ℂ) = A * conj A - B * conj B := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_sub]
  refine ⟨(conj A * c - B * conj c) / (Complex.normSq A - Complex.normSq B : ℝ), ?_⟩
  rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h1, h2]
  simp only [map_sub, map_mul, Complex.conj_conj]
  ring

/-- The convex combinations of the derivatives `a * L` and `L'` are onto, if `L` is onto, the
complex linear part `C` of `L'` over `L` is larger than the other one, `D`, and `a` is in the half
plane around `C`. -/
theorem exists_smul_add_smul_eq {V : Type*} {L L' : V → ℂ} (hL : Surjective L) {a C D : ℂ} {r s : ℝ}
    (hr : 0 < r) (h : ∀ u, r * L' u = C * L u + D * conj (L u)) (hCD : ‖D‖ < ‖C‖)
    (ha : 0 < (a * conj C).re) (hs : s ∈ Icc (0 : ℝ) 1) (c : ℂ) :
    ∃ u, (1 - s) • (a * L u) + s • L' u = c := by
  have h1 : ‖s * D‖ < ‖(r * (1 - s) : ℝ) * a + s * C‖ := by
    have h2 (k : ℝ) : Complex.normSq (k * a + s * C) = k ^ 2 * Complex.normSq a +
        s ^ 2 * Complex.normSq C + 2 * (k * s) * (a * conj C).re := by
      rw [Complex.normSq_add]
      simp
      ring
    have h3 : 0 < Complex.normSq a := Complex.normSq_pos.2 fun h => by simp [h] at ha
    have h4 : Complex.normSq D < Complex.normSq C := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      gcongr
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, h2, Complex.normSq_mul,
      Complex.normSq_ofReal, ← pow_two]
    have h5 : 0 ≤ r * (1 - s) * s := mul_nonneg (mul_nonneg hr.le (sub_nonneg.2 hs.2)) hs.1
    rcases hs.2.lt_or_eq with h6 | rfl
    · have h7 : 0 < (r * (1 - s)) ^ 2 * Complex.normSq a :=
        mul_pos (pow_pos (mul_pos hr (sub_pos.2 h6)) 2) h3
      have h8 := mul_le_mul_of_nonneg_left h4.le (sq_nonneg s)
      have h9 := mul_nonneg h5 ha.le
      linarith
    · linarith
  obtain ⟨z, hz⟩ := exists_mul_add_mul_conj_eq h1 (r * c)
  obtain ⟨u, rfl⟩ := hL z
  refine ⟨u, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') ?_⟩
  rw [← hz, Complex.real_smul, Complex.real_smul, mul_add, mul_left_comm (r : ℂ) s, h u]
  push_cast
  ring

/-- The quotient of a value `q` of a real linear map by its argument `p` is in the half plane around
the complex linear part `C`, if this is larger than the other one. -/
theorem re_div_mul_conj_pos {p q C D : ℂ} {r : ℝ} (hr : 0 < r) (h : r * q = C * p + D * conj p)
    (hp : p ≠ 0) (hCD : ‖D‖ < ‖C‖) : 0 < (q / p * conj C).re := by
  have h1 : (r : ℂ) * (q / p * conj C) = (Complex.normSq C : ℂ) + D * (conj p / p) * conj C := by
    rw [← Complex.mul_conj, ← mul_assoc, mul_div_assoc', h]
    field_simp
  have h2 : ‖D * (conj p / p) * conj C‖ = ‖D‖ * ‖C‖ := by
    rw [norm_mul, norm_mul, norm_div, RCLike.norm_conj, RCLike.norm_conj,
      div_self (norm_ne_zero_iff.2 hp), mul_one]
  have h3 := (abs_le.1 (Complex.abs_re_le_norm (D * (conj p / p) * conj C))).1
  have h4 := congrArg Complex.re h1
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h4
  refine pos_of_mul_pos_right (a := r) ?_ hr.le
  rw [h4]
  rw [h2] at h3
  nlinarith [norm_nonneg D]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Quotients along a curve**: if `w` and `v` vanish at the point `γ 0` of a curve and `w` does
not vanish to the second order along it, then `v` is on the curve near `γ 0` the product of `w` and
a smooth function, which is constant on the zeros of `w`. -/
theorem exists_contMDiffAt_mul_eq {w v : M → ℂ} (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w) {γ : ℝ → M}
    (hp : ContDiff ℝ ∞ (w ∘ γ)) (hq : ContDiff ℝ ∞ (v ∘ γ)) (hw0 : w (γ 0) = 0)
    (hv0 : v (γ 0) = 0) (hd : deriv (w ∘ γ) 0 ≠ 0) :
    ∃ a : M → ℂ, (∀ᶠ y in 𝓝 (γ 0), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y) ∧
      (∀ y, w y = 0 → a y = deriv (v ∘ γ) 0 / deriv (w ∘ γ) 0) ∧
      ∀ᶠ s in 𝓝 0, a (γ s) * w (γ s) = v (γ s) := by
  have key {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (h0 : p 0 = 0) :
      ContDiff ℝ ∞ (fun s => Hadamard.meanFDeriv p s 1) ∧ Hadamard.meanFDeriv p 0 1 = deriv p 0 ∧
        ∀ s, p s = s * Hadamard.meanFDeriv p s 1 := by
    refine ⟨(Hadamard.contDiff_meanFDeriv hp).clm_apply contDiff_const, ?_, fun s => ?_⟩
    · rw [Hadamard.meanFDeriv_zero, fderiv_apply_one_eq_deriv]
    · have h := Hadamard.meanFDeriv_apply hp s
      rw [h0, sub_zero] at h
      rw [← h, ← Complex.real_smul, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨hp1, hp2, hp3⟩ := key hp hw0
  obtain ⟨hq1, hq2, hq3⟩ := key hq hv0
  set c := deriv (w ∘ γ) 0
  let ρ (s : ℝ) : ℝ := (conj c * w (γ s)).re
  have hρ : ContDiff ℝ ∞ ρ := Complex.reCLM.contDiff.comp (contDiff_const.mul hp)
  have hc : Complex.normSq c ≠ 0 := Complex.normSq_eq_zero.not.2 hd
  have hρ' : HasDerivAt ρ (Complex.normSq c) 0 := by
    have h1 : HasDerivAt (w ∘ γ) c 0 := (hp.differentiable (by simp) 0).hasDerivAt
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.const_mul (conj c))
    have h3 : Complex.reCLM (conj c * c) = Complex.normSq c := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.reCLM_apply, Complex.ofReal_re]
    rwa [h3] at h2
  have hρ0 : ρ 0 = 0 := by simp [ρ, hw0]
  -- the inverse function of the real function `ρ`
  let e := hρ.contDiffAt.toOpenPartialHomeomorph ρ (hρ'.hasFDerivAt_equiv hc) (by simp)
  have he : ∀ s ∈ e.source, e.symm (ρ s) = s := fun s hs => e.left_inv hs
  have h0 : (0 : ℝ) ∈ e.source := hρ.contDiffAt.mem_toOpenPartialHomeomorph_source _ _
  have h0' : (0 : ℝ) ∈ e.target := hρ0 ▸ e.map_source h0
  have he0 : e.symm 0 = 0 := by simpa only [hρ0] using he 0 h0
  let h (s : ℝ) : ℂ := Hadamard.meanFDeriv (v ∘ γ) s 1 * (Hadamard.meanFDeriv (w ∘ γ) s 1)⁻¹
  have hp0 : ∀ᶠ s in 𝓝 (0 : ℝ), Hadamard.meanFDeriv (w ∘ γ) s 1 ≠ 0 :=
    hp1.continuous.continuousAt.eventually_ne (by rwa [hp2])
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (h ∘ e.symm) r := by
    have h1 : ∀ᶠ s in 𝓝 (e.symm 0), Hadamard.meanFDeriv (w ∘ γ) s 1 ≠ 0 ∧ deriv ρ s ≠ 0 := by
      rw [he0]
      exact hp0.and
        ((hρ.continuous_deriv (by simp)).continuousAt.eventually_ne (by rwa [hρ'.deriv]))
    filter_upwards [e.open_target.mem_nhds h0', (e.continuousAt_symm h0').eventually h1]
      with r hr ⟨hr1, hr2⟩
    exact (hq1.contDiffAt.mul (hp1.contDiffAt.inv hr1)).comp r
      (e.contDiffAt_symm_deriv hr2 hr (hρ.differentiable (by simp) _).hasDerivAt hρ.contDiffAt)
  have hr : ContMDiff I 𝓘(ℝ) ∞ fun y => (conj c * w y).re :=
    (Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hw
  refine ⟨fun y => h (e.symm (conj c * w y).re), ?_, fun y hy => ?_, ?_⟩
  · have h1 : ∀ᶠ r in 𝓝 ((conj c * w (γ 0)).re), ContDiffAt ℝ ∞ (h ∘ e.symm) r := by
      rwa [hw0, mul_zero, Complex.zero_re]
    filter_upwards [hr.continuous.continuousAt.eventually h1] with y hy
    exact ContMDiffAt.comp (g := h ∘ e.symm) y hy.contMDiffAt hr.contMDiffAt
  · simp only [hy, mul_zero, Complex.zero_re, he0, h, hp2, hq2]
    rfl
  · filter_upwards [e.open_source.mem_nhds h0, hp0] with s hs hs'
    change h (e.symm (ρ s)) * (w ∘ γ) s = (v ∘ γ) s
    rw [he s hs, hp3 s, hq3 s]
    simp only [h]
    field_simp

/-- **The multiple near a point**: the functions `w` and `v` vanish on `K`, and at the point `x` of
`K` the complex linear part of the derivative of `v` over that of `w` is larger than the other one.
Then there is a function `a`, smooth near `x` and in the half plane around this part on `K`, such
that `a * w` is `v` on `S` near `x`, if there `S` is a curve along which `w` does not vanish to the
second order. -/
theorem exists_multiple_near {w v : M → ℂ} (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) {K S : Set M} (hS : IsClosed S) (hwK : ∀ y ∈ K, w y = 0)
    (hvK : ∀ y ∈ K, v y = 0) {C : M → ℂ} {D : ℂ} {x : M} (hx : x ∈ K) (hC : ContinuousAt C x)
    (hCD : ‖D‖ < ‖C x‖) {L L' : TangentSpace I x →L[ℝ] ℂ} (hL : HasMFDerivAt I 𝓘(ℝ, ℂ) w x L)
    (hL' : HasMFDerivAt I 𝓘(ℝ, ℂ) v x L') {r : ℝ} (hr : 0 < r)
    (h : ∀ u, r * L' u = C x * L u + D * conj (L u))
    (hxγ : x ∈ S → ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ γ ∧ γ 0 = x ∧ deriv (w ∘ γ) 0 ≠ 0 ∧
      ∀ P : M → Prop, (∀ᶠ s in 𝓝 0, P (γ s)) → ∀ᶠ y in 𝓝 x, y ∈ S → P y) :
    ∃ a : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y ∧
      (y ∈ K → 0 < (a y * conj (C y)).re) ∧ (y ∈ S → a y * w y = v y) := by
  have hpos {b : ℂ} (hb : 0 < (b * conj (C x)).re) : ∀ᶠ y in 𝓝 x, 0 < (b * conj (C y)).re :=
    (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_conj.continuousAt.comp hC))).eventually_const_lt hb
  by_cases hxS : x ∈ S
  · obtain ⟨γ, hγ, rfl, hd, hP⟩ := hxγ hxS
    obtain ⟨a, ha, haK, haS⟩ := exists_contMDiffAt_mul_eq hw (hw.comp hγ).contDiff
      (hv.comp hγ).contDiff (hwK _ hx) (hvK _ hx) hd
    have hderiv {f : M → ℂ} {T : TangentSpace I (γ 0) →L[ℝ] ℂ}
        (hf : HasMFDerivAt I 𝓘(ℝ, ℂ) f (γ 0) T) :
        deriv (f ∘ γ) 0 = T (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ)) := by
      have h2 : HasFDerivAt (f ∘ γ) (T.comp (mfderiv 𝓘(ℝ) I γ 0) : ℝ →L[ℝ] ℂ) 0 :=
        (hf.comp 0 (hγ.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
      exact h2.hasDerivAt.deriv
    have h1 := h (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ))
    rw [← hderiv hL, ← hderiv hL'] at h1
    refine ⟨a, ?_⟩
    filter_upwards [ha, hpos (re_div_mul_conj_pos hr h1 hd hCD), hP (fun y => a y * w y = v y) haS]
      with y h3 h4 h5
    exact ⟨h3, fun hy => by rwa [haK y (hwK y hy)], h5⟩
  · refine ⟨fun _ => C x, ?_⟩
    have hC0 : 0 < Complex.normSq (C x) := Complex.normSq_pos.2 fun h0 => by
      rw [h0, norm_zero] at hCD
      exact hCD.not_ge (norm_nonneg D)
    filter_upwards [hS.isOpen_compl.mem_nhds hxS, hpos (b := C x) (by
      rwa [Complex.mul_conj, Complex.ofReal_re])] with y h1 h2
    exact ⟨contMDiffAt_const, fun _ => h2, fun h3 => (h1 h3).elim⟩

/-- The convex combinations of `a * w` and `v` are submersions at a common zero of `w` and `v`, if
`w` is one, the complex linear part of the derivative of `v` over that of `w` is larger than the
other one, and `a` is in the half plane around it. -/
theorem surjective_mfderiv_smul_add_smul {f w v a : M → ℂ} {x : M}
    {L L' : TangentSpace I x →L[ℝ] ℂ} (hL : HasMFDerivAt I 𝓘(ℝ, ℂ) w x L)
    (hL' : HasMFDerivAt I 𝓘(ℝ, ℂ) v x L') (ha : MDifferentiableAt I 𝓘(ℝ, ℂ) a x)
    (hf : ∀ᶠ y in 𝓝 x, f y = a y * w y) (hw : w x = 0) (hLs : Surjective L) {r : ℝ} (hr : 0 < r)
    {C D : ℂ} (h : ∀ u, r * L' u = C * L u + D * conj (L u)) (hCD : ‖D‖ < ‖C‖)
    (haC : 0 < (a x * conj C).re) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => (1 - s) • f y + s • v y) x) := by
  have h1 := (ha.hasMFDerivAt.mul hL).congr_of_eventuallyEq hf
  have h2 := (h1.const_smul (1 - s)).add (hL'.const_smul s)
  intro c
  obtain ⟨u, hu⟩ := exists_smul_add_smul_eq hLs hr h hCD haC hs c
  refine ⟨u, ?_⟩
  refine (DFunLike.congr_fun h2.mfderiv u).trans (Eq.trans ?_ hu)
  change (1 - s) • (a x * L u + w x * _) + s • L' u = _
  rw [hw, zero_mul, add_zero]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The multiples**: the functions `z` and `v` vanish on the compact set `K`, `z` only there.  At
the points of `K` a positive multiple of the derivative of `v` is the sum of `A` times that of `z`
and `B` times its conjugate, and the coefficients `A` and `B` have different sizes.  Then there are
smooth functions `a` and `b` such that `a * z + b * conj z` is `v` on `S`, if near `K` the set `S`
is a curve along which `z` does not vanish to the second order.  Near each point of `K` the one with
the smaller coefficient is zero, and there the other one is in the half plane around its
coefficient. -/
theorem exists_multiples {z v : M → ℂ} (hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ z)
    (hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v) {K S : Set M} (hK : IsCompact K) (hS : IsClosed S)
    (hzK : ∀ y, z y = 0 ↔ y ∈ K) (hvK : ∀ y ∈ K, v y = 0) {A B : M → ℂ} (hA : Continuous A)
    (hB : Continuous B) (hAB : ∀ x ∈ K, ‖A x‖ ≠ ‖B x‖)
    (h : ∀ x ∈ K, ∃ L L' : TangentSpace I x →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) z x L ∧
      HasMFDerivAt I 𝓘(ℝ, ℂ) v x L' ∧ ∃ r : ℝ, 0 < r ∧
        ∀ u, r * L' u = A x * L u + B x * conj (L u))
    (hγ : ∀ x ∈ K, x ∈ S → ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ γ ∧ γ 0 = x ∧ deriv (z ∘ γ) 0 ≠ 0 ∧
      ∀ P : M → Prop, (∀ᶠ s in 𝓝 0, P (γ s)) → ∀ᶠ y in 𝓝 x, y ∈ S → P y) :
    ∃ a b : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ x ∈ S, a x * z x + b x * conj (z x) = v x) ∧ ∀ x ∈ K,
        ‖B x‖ < ‖A x‖ ∧ (∀ᶠ y in 𝓝 x, b y = 0) ∧ 0 < (a x * conj (A x)).re ∨
          ‖A x‖ < ‖B x‖ ∧ (∀ᶠ y in 𝓝 x, a y = 0) ∧ 0 < (b x * conj (B x)).re := by
  obtain ⟨ε, hε, hK'⟩ := hK.exists_forall_le' (f := fun x => |‖A x‖ - ‖B x‖|) (a := 0)
    (hA.norm.sub hB.norm).abs.continuousOn fun x hx => abs_pos.2 (sub_ne_zero.2 (hAB x hx))
  have hδ : Continuous fun x => ‖A x‖ - ‖B x‖ := hA.norm.sub hB.norm
  let t (x : M) : Set (ℂ × ℂ) := {p | (‖A x‖ - ‖B x‖ ≤ -(ε / 2) → p.1 = 0) ∧
    (ε / 2 ≤ ‖A x‖ - ‖B x‖ → p.2 = 0) ∧ (x ∈ K → 0 < (p.1 * conj (A x) + p.2 * conj (B x)).re) ∧
      (x ∈ S → p.1 * z x + p.2 * conj (z x) = v x)}
  have ht (x : M) : Convex ℝ (t x) := by
    intro p ⟨hp1, hp2, hp3, hp4⟩ q ⟨hq1, hq2, hq3, hq4⟩ c d hc hd hcd
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
    · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hp1 hx, hq1 hx, smul_zero, smul_zero,
        add_zero]
    · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hp2 hx, hq2 hx, smul_zero, smul_zero,
        add_zero]
    · have h1 : ((c • p + d • q).1 * conj (A x) + (c • p + d • q).2 * conj (B x)).re =
          c • (p.1 * conj (A x) + p.2 * conj (B x)).re +
            d • (q.1 * conj (A x) + q.2 * conj (B x)).re := by
        simp
        ring
      rw [h1]
      exact (convex_Ioi (0 : ℝ)) (hp3 hx) (hq3 hx) hc hd hcd
    · have h1 : (c • p + d • q).1 * z x + (c • p + d • q).2 * conj (z x) =
          c • (p.1 * z x + p.2 * conj (z x)) + d • (q.1 * z x + q.2 * conj (z x)) := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
        ring
      rw [h1, hp4 hx, hq4 hx, ← add_smul, hcd, one_smul]
  have hloc (x : M) : ∃ a b : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y ∧
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ b y ∧ (a y, b y) ∈ t y := by
    have hz' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => conj (z y) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp hz
    have hquot {w : M → ℂ} {y : M} (h0 : w y ≠ 0) (hw : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ w y) :
        ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => v y * (w y)⁻¹) y :=
      ContDiffAt.comp_contMDiffAt (g := fun p : ℂ × ℂ => p.1 * p.2⁻¹)
        (contDiffAt_fst.mul (contDiffAt_snd.inv h0)) ((hv y).prodMk_space hw)
    by_cases hx : x ∈ K
    · have h1 := hK' x hx
      obtain ⟨L, L', hL, hL', r, hr, hLL'⟩ := h x hx
      rcases le_abs.1 h1 with h1 | h1
      · obtain ⟨a, ha⟩ := exists_multiple_near hz hv hS (fun y => (hzK y).2) hvK hx hA.continuousAt
          (sub_pos.1 (hε.trans_le h1) : ‖B x‖ < ‖A x‖) hL hL' hr hLL' (hγ x hx)
        refine ⟨a, fun _ => 0, ?_⟩
        filter_upwards [ha, hδ.continuousAt.eventually_const_lt (show -(ε / 2) < _ from
            neg_lt_iff_pos_add.2 (add_pos (hε.trans_le h1) (div_pos hε zero_lt_two)))]
          with y ⟨h2, h3, h4⟩ h5
        exact ⟨h2, contMDiffAt_const, fun h => (h5.not_ge h).elim, fun _ => rfl,
          fun hy => by simpa using h3 hy, fun hy => by simpa using h4 hy⟩
      · obtain ⟨b, hb⟩ := exists_multiple_near hz' hv hS
          (fun y hy => by rw [(hzK y).2 hy, map_zero]) hvK hx hB.continuousAt
          (by linarith : ‖A x‖ < ‖B x‖) (L := Complex.conjCLE.toContinuousLinearMap.comp L)
          (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp x hL) hL' hr
          (fun u => by simpa [add_comm] using hLL' u) fun hxS => by
            obtain ⟨γ, h2, h3, h4, h5⟩ := hγ x hx hxS
            exact ⟨γ, h2, h3, (deriv.star (f := z ∘ γ)).trans_ne (star_ne_zero.2 h4), h5⟩
        refine ⟨fun _ => 0, b, ?_⟩
        filter_upwards [hb, hδ.continuousAt.eventually_lt_const (show _ < ε / 2 by linarith)]
          with y ⟨h2, h3, h4⟩ h5
        exact ⟨contMDiffAt_const, h2, fun _ => rfl, fun h => (h5.not_ge h).elim,
          fun hy => by simpa using h3 hy, fun hy => by simpa using h4 hy⟩
    · have hx' : ∀ᶠ y in 𝓝 x, y ∉ K := hK.isClosed.isOpen_compl.mem_nhds hx
      rcases lt_or_ge (-(ε / 2)) (‖A x‖ - ‖B x‖) with h1 | h1
      · refine ⟨fun y => v y * (z y)⁻¹, fun _ => 0, ?_⟩
        filter_upwards [hx', hδ.continuousAt.eventually_const_lt h1] with y hy h2
        have h3 : z y ≠ 0 := (hzK y).not.2 hy
        exact ⟨hquot h3 (hz y), contMDiffAt_const, fun h => (h2.not_ge h).elim, fun _ => rfl,
          fun h => (hy h).elim, fun _ => by simp [h3]⟩
      · refine ⟨fun _ => 0, fun y => v y * (conj (z y))⁻¹, ?_⟩
        filter_upwards [hx', hδ.continuousAt.eventually_lt_const (show _ < ε / 2 from h1.trans_lt
            (neg_lt_self (div_pos hε zero_lt_two)))]
          with y hy h2
        have h3 : conj (z y) ≠ 0 := (map_ne_zero _).2 ((hzK y).not.2 hy)
        exact ⟨contMDiffAt_const, hquot h3 (hz' y), fun _ => rfl, fun h => (h2.not_ge h).elim,
          fun h => (hy h).elim, fun _ => by simp [(hzK y).not.2 hy]⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (F := ℂ × ℂ) I ht
    fun x => by
      obtain ⟨a, b, hab⟩ := hloc x
      exact ⟨_, hab, fun y => (a y, b y), fun y hy => (hy.1.prodMk_space hy.2.1).contMDiffWithinAt,
        fun y hy => hy.2.2⟩
  refine ⟨fun x => (g x).1, fun x => (g x).2, contDiff_fst.contMDiff.comp g.contMDiff,
    contDiff_snd.contMDiff.comp g.contMDiff, fun x => (hg x).2.2.2, fun x hx => ?_⟩
  have h1 := hK' x hx
  have h2 := (hg x).2.2.1 hx
  rcases le_abs.1 h1 with h1 | h1
  · have h3 : ∀ᶠ y in 𝓝 x, ε / 2 ≤ ‖A y‖ - ‖B y‖ :=
      (hδ.continuousAt.eventually_const_lt (show ε / 2 < _ from (half_lt_self hε).trans_le h1)).mono
          fun _ => le_of_lt
    have h4 : ∀ᶠ y in 𝓝 x, (g y).2 = 0 := h3.mono fun y => (hg y).2.1
    rw [h4.self_of_nhds, zero_mul, add_zero] at h2
    exact .inl ⟨sub_pos.1 (hε.trans_le h1), h4, h2⟩
  · have h3 : ∀ᶠ y in 𝓝 x, ‖A y‖ - ‖B y‖ ≤ -(ε / 2) :=
      (hδ.continuousAt.eventually_lt_const (show _ < -(ε / 2) from lt_neg.2
          ((half_lt_self hε).trans_le h1))).mono fun _ => le_of_lt
    have h4 : ∀ᶠ y in 𝓝 x, (g y).1 = 0 := h3.mono fun y => (hg y).1
    rw [h4.self_of_nhds, zero_mul, zero_add] at h2
    exact .inr ⟨by linarith, h4, h2⟩

end FurtherProofs.Orbifold
