/-
Harmonic forms on the slices of a product of surfaces are real parts of holomorphic forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantCommutator
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.AdjointKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ConformalFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveLift

/-!
# Harmonic forms on a complex curve

Let `S` be a complex curve with a stable frame on which the multiplication by `i` is a quarter turn.
A one-form on `S` with values in the quaternions is a self-dual form on the product of `S` and a
flat surface.  If the formal adjoint of the deformation operator vanishes on it, then the one-form
is closed and has no divergence, so that its components are real parts of holomorphic one-forms.

## Main definitions

* `FurtherProofs.PropertyP.IsHarmonicAt u c a r`: the form with the components `a` is closed and
  has no divergence at `r`.
* `FurtherProofs.PropertyP.IsRealPart u a`: it is the real part of a holomorphic form.

## Main results

* `FurtherProofs.PropertyP.isHarmonicAt_of_deformationAdjointAt`: forms in the kernel of the
  adjoint are harmonic.
* `FurtherProofs.PropertyP.mdifferentiableAt_complexCoeff`: the coefficient of a harmonic form
  with respect to a coordinate is holomorphic.
* `FurtherProofs.PropertyP.isRealPart_of_deformationAdjointAt`: their components are real parts of
  holomorphic forms.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter
open FurtherProofs.InstantonKnot (frameDeriv_frameDeriv_sub_of_contMDiffAt
  mdifferentiableAt_frameDeriv)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Quarter turns -/

/-- The coefficient of the form with the real part `a` with respect to the form `X`. -/
def complexCoeff (a : Fin 3 → ℝ) (X : Fin 3 → ℂ) : ℂ :=
  (2 / ∑ j, Complex.normSq (X j)) • ∑ j, a j • conj (X j)

theorem sum_normSq_ne_zero {X : Fin 3 → ℂ} (hX : X ≠ 0) :
    ∑ j, Complex.normSq (X j) ≠ 0 := fun h => hX (funext fun k => Complex.normSq_eq_zero.1
  ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 h k (Finset.mem_univ k)))

/-- The coefficient is a smooth function of the two forms. -/
theorem differentiableAt_complexCoeff {q₀ : (Fin 3 → ℝ) × (Fin 3 → ℂ)} (h : q₀.2 ≠ 0) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × (Fin 3 → ℂ) => complexCoeff q.1 q.2) q₀ := by
  have h1 : ∀ j, DifferentiableAt ℝ
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℂ) => conj (q.2 j)) q₀ := fun j =>
    Complex.conjCLE.differentiableAt.comp q₀ (by fun_prop)
  have h2 : ∀ j, DifferentiableAt ℝ
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℂ) => Complex.normSq (q.2 j)) q₀ := fun j => by
    simp only [Complex.normSq_eq_norm_sq]
    exact DifferentiableAt.norm_sq ℝ (by fun_prop)
  unfold complexCoeff
  fun_prop (disch := exact sum_normSq_ne_zero h)

section Turn

variable {n : Fin 3 → ℝ} {X : Fin 3 → ℂ} (hX : IsQuarterTurn n X)
include hX

/-- The square of a vector on which the multiplication by `i` is a quarter turn is zero. -/
theorem IsQuarterTurn.sum_mul_self : ∑ i, X i * X i = 0 := by
  refine (mul_eq_zero.1 ?_).resolve_left Complex.I_ne_zero
  have a0 := hX 0
  have a1 := hX 1
  have a2 := hX 2
  simp only [Fin.sum_univ_three, Fin.reduceAdd, zero_add, Complex.real_smul] at *
  linear_combination X 0 * a0 + X 1 * a1 + X 2 * a2

/-- Such a vector is perpendicular to the axis. -/
theorem IsQuarterTurn.sum_smul : ∑ i, n i • X i = 0 := by
  refine (mul_eq_zero.1 ?_).resolve_left Complex.I_ne_zero
  have a0 := hX 0
  have a1 := hX 1
  have a2 := hX 2
  simp only [Fin.sum_univ_three, Fin.reduceAdd, zero_add, Complex.real_smul] at *
  linear_combination n 0 * a0 + n 1 * a1 + n 2 * a2

/-- The equations of Cauchy and Riemann. -/
theorem IsQuarterTurn.eq_mul_of_re_eq_zero (hX0 : X ≠ 0) {M : ℂ →L[ℝ] ℂ}
    (h1 : (∑ k, M (X k) * X k).re = 0) (h2 : ∀ i j, (M (X i) * X j - M (X j) * X i).re = 0)
    (z : ℂ) : M z = M 1 * z := by
  have hM : ∀ z, M z = (M 1 - Complex.I * M Complex.I) / 2 * z +
      (M 1 + Complex.I * M Complex.I) / 2 * conj z := fun z => by
    have h3 : M z = z.re • M 1 + z.im • M Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [h3]
    apply Complex.ext <;> simp <;> ring
  set α := (M 1 - Complex.I * M Complex.I) / 2
  set β := (M 1 + Complex.I * M Complex.I) / 2
  set N := ∑ k, Complex.normSq (X k) with hN
  have hN0 : N ≠ 0 := sum_normSq_ne_zero hX0
  have hN' : ∑ k, conj (X k) * X k = N := by
    rw [hN, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.normSq_eq_conj_mul_self.symm
  have e1 : β.re * N = 0 := by
    have e2 : ∑ k, M (X k) * X k = α * ∑ k, X k * X k + β * ∑ k, conj (X k) * X k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hM]; ring
    rwa [e2, hX.sum_mul_self, mul_zero, zero_add, hN', Complex.re_mul_ofReal] at h1
  have e3 : β.im * N = 0 := by
    have e4 : ∑ m, (n m : ℂ) * (M (X (m + 1)) * X (m + 2) - M (X (m + 2)) * X (m + 1)) =
        Complex.I * β * ∑ k, conj (X k) * X k := by
      have a0 := hX 0
      have a1 := hX 1
      have a2 := hX 2
      simp only [hM, Fin.sum_univ_three, Fin.reduceAdd, zero_add, Complex.real_smul] at *
      linear_combination -β * (conj (X 0) * a0 + conj (X 1) * a1 + conj (X 2) * a2)
    have e5 := congrArg Complex.re e4
    rw [hN', Complex.re_sum, Complex.re_mul_ofReal,
      Finset.sum_eq_zero fun m _ => by rw [Complex.re_ofReal_mul, h2, mul_zero]] at e5
    simpa using e5.symm
  have hβ : β = 0 := Complex.ext ((mul_eq_zero.1 e1).resolve_right hN0)
    ((mul_eq_zero.1 e3).resolve_right hN0)
  rw [hM z, hM 1, hβ]
  simp

/-- A real vector perpendicular to the axis is the real part of a multiple of `X`. -/
theorem IsQuarterTurn.eq_re_mul (hs : ∀ c : Fin 3 → ℝ, ∑ i, c i * n i = 0 → ∑ i, c i • X i = 0 →
    c = 0) (hX0 : X ≠ 0) {a : Fin 3 → ℝ} (ha : ∑ i, n i * a i = 0) (m : Fin 3) :
    a m = (complexCoeff a X * X m).re := by
  set N := ∑ k, Complex.normSq (X k) with hN
  have hN0 : N ≠ 0 := sum_normSq_ne_zero hX0
  have hN' : ∑ k, conj (X k) * X k = N := by
    rw [hN, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.normSq_eq_conj_mul_self.symm
  set A := ∑ j, a j • conj (X j) with hA
  have h1 := congrFun (hs (fun m => a m * N - 2 * (A * X m).re) (by
    have h2 : ∑ i, (A * X i).re * n i = 0 := by
      have h3 := congrArg (fun z => (A * z).re) hX.sum_smul
      simp only [Finset.mul_sum, Complex.re_sum, mul_zero, Complex.zero_re] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_smul_comm, Complex.smul_re, smul_eq_mul, mul_comm]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h2]
    simp only [mul_comm N, ← mul_assoc, ← Finset.sum_mul]
    simp only [mul_comm (a _), ha]
    simp) (by
    have h2 : ∀ m, ((2 * (A * X m).re : ℝ) : ℂ) * X m =
        A * (X m * X m) + conj A * (conj (X m) * X m) := fun m => by
      rw [← Complex.add_conj, map_mul]
      ring
    have h3 : conj A = ∑ j, a j * X j := by simp [A]
    simp only [Complex.real_smul, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h2,
      Finset.sum_add_distrib, ← Finset.mul_sum, hN', hX.sum_mul_self, h3]
    rw [mul_zero, zero_add, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => by push_cast; ring)) m
  rw [complexCoeff, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
  have h3 : a m * N - 2 * (A * X m).re = 0 := h1
  rw [← hN, ← hA]
  field_simp
  linarith

/-- Complex multiples. -/
theorem IsQuarterTurn.const_mul (t : ℂ) : IsQuarterTurn n fun i => t * X i := fun i => by
  rw [mul_left_comm, hX i, mul_sub, mul_smul_comm, mul_smul_comm]

end Turn

/-- The algebra of the divergence: a closed form on which the multiplication by `i` is a quarter
turn has no divergence. -/
private theorem coclosed_of_closed {c : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j k, c i j k = -c j i k) {n : Fin 3 → ℝ} {dn : Fin 3 → Fin 3 → ℝ}
    (hcn : ∀ i j, ∑ k, c i j k * n k = dn i j - dn j i) {X : Fin 3 → ℂ} (hX : IsQuarterTurn n X)
    {DX : Fin 3 → Fin 3 → ℂ} (hDX : ∀ k i, Complex.I * DX k i =
      n (i + 2) • DX k (i + 1) + dn k (i + 2) • X (i + 1) -
        (n (i + 1) • DX k (i + 2) + dn k (i + 1) • X (i + 2)))
    (h : ∀ i j, DX i j - DX j i = ∑ k, c i j k • X k) :
    ∑ k, (DX k k + (∑ j, c j k j) • X k) = 0 := by
  have hc0 : ∀ i k, c i i k = 0 := fun i k => by linarith [hc i i k]
  have hcn' : ∀ i j, ∑ k, (c i j k * n k : ℂ) = dn i j - dn j i := fun i j => by
    have := congrArg (fun x : ℝ => (x : ℂ)) (hcn i j)
    push_cast at this
    exact this
  refine (mul_eq_zero.1 ?_).resolve_left Complex.I_ne_zero
  have a0 := hX 0
  have a1 := hX 1
  have a2 := hX 2
  have b0 := hDX 0 0
  have b1 := hDX 1 1
  have b2 := hDX 2 2
  have d0 := hcn' 1 2
  have d1 := hcn' 0 2
  have d2 := hcn' 0 1
  have e0 := h 1 2
  have e1 := h 0 2
  have e2 := h 0 1
  simp only [Fin.sum_univ_three, Fin.reduceAdd, zero_add, Complex.real_smul, hc0, hc 1 0, hc 2 0,
    hc 2 1] at *
  push_cast
  linear_combination b0 + b1 + b2 + (X 0 * d0 - X 1 * d1 + X 2 * d2) +
    (n 0 * e0 - n 1 * e1 + n 2 * e2) + (-c 0 1 1 - c 0 2 2 : ℂ) * a0 +
    (c 0 1 0 - c 1 2 2 : ℂ) * a1 + (c 0 2 0 + c 1 2 1 : ℂ) * a2

/-- The derivatives of the coefficient of a harmonic form. -/
private theorem re_eq_zero_of_harmonic {c : Fin 3 → Fin 3 → Fin 3 → ℝ} {F : ℂ} {Y X : Fin 3 → ℂ}
    {DX : Fin 3 → Fin 3 → ℂ} (h1 : ∀ i j, DX i j - DX j i = ∑ k, c i j k • X k)
    (h2 : ∑ k, (DX k k + (∑ j, c j k j) • X k) = 0)
    (h3 : ∀ i j, (F * DX i j + Y i * X j).re - (F * DX j i + Y j * X i).re =
      ∑ k, c i j k • (F * X k).re)
    (h4 : ∑ k, ((F * DX k k + Y k * X k).re + (∑ j, c j k j) • (F * X k).re) = 0) :
    (∑ k, Y k * X k).re = 0 ∧ ∀ i j, (Y i * X j - Y j * X i).re = 0 := by
  refine ⟨?_, fun i j => ?_⟩
  · have h5 := congrArg (fun w => (F * w).re) h2
    simp only [Fin.sum_univ_three, Complex.real_smul, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul,
      Complex.zero_re, Complex.zero_im] at h4 h5 ⊢
    linarith
  · have h5 := congrArg (fun w => (F * w).re) (h1 i j)
    have h6 := h3 i j
    simp only [Fin.sum_univ_three, Complex.real_smul, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul,
      Complex.sub_re, Complex.sub_im] at h5 h6 ⊢
    linarith

/-! ### Harmonic forms -/

/-- The derivatives of functions which agree near a point. -/
private theorem frameDeriv_congr {E H M V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {e : ι → (x : M) → TangentSpace I x} {f g : M → V}
    {x : M} (h : f =ᶠ[𝓝 x] g) (i : ι) : frameDeriv e i f x = frameDeriv e i g x := by
  unfold frameDeriv
  rw [h.mfderiv_eq]
  rfl

/-- The algebra of the adjoint on a product with a flat surface. -/
private theorem eqs_of_selfDualTwoForm {F : Type*} [AddCommGroup F] [Module ℝ F]
    {c : Fin 4 → Fin 4 → Fin 4 → ℝ} (hc : ∀ i j k, c i j k = -c j i k)
    (h0 : ∀ (i : Fin 3) k, c 0 i.succ k = 0) (h1 : ∀ i j : Fin 3, c i.succ j.succ 0 = 0)
    {a : Fin 3 → F} {b : Fin 4 → Fin 3 → F} (hb : b 0 = 0)
    (h : ∀ m, ∑ k, (selfDualTwoForm (b k) k m + (∑ j, c j k j) • selfDualTwoForm a k m) +
      ∑ i : Fin 3, selfDual (fun j l => c j l m) i • a i = 0) :
    (∀ i j : Fin 3, b i.succ j - b j.succ i = ∑ k : Fin 3, c i.succ j.succ k.succ • a k) ∧
      ∑ k : Fin 3, (b k.succ k + (∑ j : Fin 3, c j.succ k.succ j.succ) • a k) = 0 := by
  have hc0 : ∀ i k, c i i k = 0 := fun i k => by linarith [hc i i k]
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have z1 : ∀ k, c 0 1 k = 0 := h0 0
  have z2 : ∀ k, c 0 2 k = 0 := h0 1
  have z3 : ∀ k, c 0 3 k = 0 := h0 2
  have y1 : c 1 2 0 = 0 := h1 0 1
  have y2 : c 2 3 0 = 0 := h1 1 2
  have y3 : c 1 3 0 = 0 := h1 0 2
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, selfDual, selfDualTwoForm, hc0, hc 1 0, hc 2 0,
    hc 3 0, hc 2 1, hc 3 1, hc 3 2, Fin.reduceSucc, Fin.reduceAdd, zero_add, hb, z1, z2,
    z3, y1, y2, y3, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e0 e1 e2 e3 ⊢
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    smul_zero, Pi.zero_apply, neg_zero, smul_neg, add_zero, zero_add, neg_smul,
    Matrix.cons_val_fin_one] at e0 e1 e2 e3
  have k1 : b 2 2 - b 3 1 = c 2 3 1 • a 0 + c 2 3 2 • a 1 + c 2 3 3 • a 2 := by
    linear_combination (norm := module) -e1
  have k2 : b 1 2 - b 3 0 = c 1 3 1 • a 0 + c 1 3 2 • a 1 + c 1 3 3 • a 2 := by
    linear_combination (norm := module) e2
  have k3 : b 1 1 - b 2 0 = c 1 2 1 • a 0 + c 1 2 2 • a 1 + c 1 2 3 • a 2 := by
    linear_combination (norm := module) -e3
  refine ⟨fun i j => ?_, by linear_combination (norm := module) -e0⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hc0, hc 2 1, hc 3 1, hc 3 2] <;>
    first
    | module | exact k1 | exact k2 | exact k3 | linear_combination (norm := module) -k1
    | linear_combination (norm := module) -k2 | linear_combination (norm := module) -k3

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
  (hpf : ∀ k z, structureFunction hp 0 1 k z = 0)

/-- The one-form on a surface with the components `a` is closed and has no divergence at the point
`r`, for a stable frame with the structure functions `c`. -/
structure IsHarmonicAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Fin 3 → (r : R) → TangentSpace J r) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (a : Fin 3 → R → F)
    (r : R) : Prop where
  closed (i j : Fin 3) :
    frameDeriv u i (a j) r - frameDeriv u j (a i) r = ∑ k, c i j k • a k r
  coclosed : ∑ k, (frameDeriv u k (a k) r + (∑ j, c j k j) • a k r) = 0

/-- The structure functions of the second factor. -/
def sliceStructure (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u) (x : P × R)
    (i j k : Fin 3) : ℝ :=
  structureFunction (isLocalFrameOn_stableFrame hp hn) i.succ j.succ k.succ x

include hφ hφ' hψ hψ' hpf in
/-- Forms of the second factor in the kernel of the adjoint are harmonic. -/
theorem isHarmonicAt_of_deformationAdjointAt {W : R → FormSpace} {z : P} {r : R}
    (hW : MDifferentiableAt J 𝓘(ℝ, FormSpace) W r) (hW0 : ∀ r, W r 0 = 0)
    (h0 : deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0 (fun x : P × R => W x.2)
      (z, r) = 0) :
    IsHarmonicAt u (sliceStructure hp hn (z, r)) (fun i r => W r i.succ) r := by
  set he := isLocalFrameOn_stableFrame hp hn
  have hWi : ∀ i, MDifferentiableAt J 𝓘(ℝ, ℍ[ℝ]) (fun r => W r i) r := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contMDiff.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).comp r hW
  have hW' : MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) (fun x : P × R => W x.2) (z, r) :=
    MDifferentiableAt.comp (z, r) hW mdifferentiableAt_snd
  have h2 : ∀ (k : Fin 4) (i : Fin 3), frameDeriv (stableFrame p n u) k
      (fun x : P × R => W x.2 i.succ) (z, r) =
        (Fin.cons 0 fun k => frameDeriv u k (fun r => W r i.succ) r : Fin 4 → ℍ[ℝ]) k :=
    fun k i => frameDeriv_stableFrame_comp_snd (w := (z, r)) (hWi i.succ) k
  have h1 := eqs_of_selfDualTwoForm (c := fun i j k => structureFunction he i j k (z, r))
    (fun i j k => structureFunction_neg he j i k _) (fun i k => by
      rw [structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ']
      refine Fin.cases ?_ (fun j => ?_) k <;> simp [hpf])
    (fun i j => (structureFunction_stableFrame_succ hp hn hφ hφ' _ i j).1)
    (a := fun i => W r i.succ)
    (b := fun k i => frameDeriv (stableFrame p n u) k (fun x : P × R => W x.2 i.succ) (z, r))
    (funext fun i => h2 0 i) fun m => by
      have h2 := congrArg (fun w : FormSpace => w m) h0
      dsimp only at h2
      rw [deformationAdjointAt_zero_apply he hW'] at h2
      simp only [hW0, frameDeriv_fun_const, neg_zero, zero_sub, PiLp.zero_apply, neg_eq_zero] at h2
      exact h2
  simp only [h2, Fin.cons_succ] at h1
  exact ⟨h1.1, h1.2⟩

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ R] [BoundarylessManifold J R] in
/-- The components of a harmonic form. -/
theorem IsHarmonicAt.clm_apply {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {c : Fin 3 → Fin 3 → Fin 3 → ℝ} {a : Fin 3 → R → F}
    {r : R} (h : IsHarmonicAt u c a r) (ha : ∀ i, MDifferentiableAt J 𝓘(ℝ, F) (a i) r)
    (l : F →L[ℝ] F') : IsHarmonicAt u c (fun i r => l (a i r)) r where
  closed i j := by
    simp only [frameDeriv_clm_apply u _ l (ha _), ← map_sub, h.closed, map_sum, map_smul]
  coclosed := by
    simp only [frameDeriv_clm_apply u _ l (ha _), ← map_smul, ← map_add, ← map_sum, h.coclosed,
      map_zero]

end Product

/-! ### Holomorphic functions -/

section General

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {x : R → ℂ} {r : R}

/-- Holomorphic functions are differentiable over the reals. -/
theorem hasMFDerivAt_restrictScalars (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x r
      ((mfderiv 𝓘(ℂ) 𝓘(ℂ) x r : ℂ →L[ℂ] ℂ).restrictScalars ℝ) :=
  ⟨hx.hasMFDerivAt.1, hx.hasMFDerivAt.2.restrictScalars ℝ⟩

/-- The derivatives of a holomorphic function along the fields. -/
theorem frameDeriv_eq_mfderiv (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) (m : Fin 3) :
    frameDeriv u m x r = (mfderiv 𝓘(ℂ) 𝓘(ℂ) x r : ℂ →L[ℂ] ℂ) (u m r) := by
  rw [frameDeriv, (hasMFDerivAt_restrictScalars hx).mfderiv]
  rfl

/-- The derivatives of a holomorphic function along the fields are multiples of the fields. -/
theorem exists_frameDeriv_eq_mul (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) :
    ∃ t : ℂ, (mfderiv 𝓘(ℂ) 𝓘(ℂ) x r ≠ 0 → t ≠ 0) ∧
      ∀ m, frameDeriv u m x r = t * (show ℂ from u m r) := by
  let T : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) x r
  refine ⟨T 1, fun h h0 => h (ContinuousLinearMap.ext_ring h0), fun m => ?_⟩
  have h : ∀ z, T z = T 1 * z := fun z => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact (frameDeriv_eq_mfderiv hx m).trans (h _)

private theorem sum_smul_mul (c : Fin 3 → ℝ) (t : ℂ) (v : Fin 3 → ℂ) :
    ∑ i, c i • (t * v i) = t * ∑ i, c i • v i := by
  simp only [← mul_smul_comm, ← Finset.mul_sum]

/-- The derivatives of a coordinate along the fields span the plane. -/
theorem exists_sum_smul_frameDeriv_eq
    (hu : ∀ v : TangentSpace 𝓘(ℝ, ℂ) r, ∃ c : Fin 3 → ℝ, ∑ i, c i • u i r = v)
    (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) (hx0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) x r ≠ 0) (z : ℂ) :
    ∃ c : Fin 3 → ℝ, ∑ m, c m • frameDeriv u m x r = z := by
  obtain ⟨t, ht0, ht⟩ := exists_frameDeriv_eq_mul hx
  obtain ⟨c, hc⟩ := hu (t⁻¹ * z : ℂ)
  refine ⟨c, (Finset.sum_congr rfl fun m _ => congrArg (c m • ·) (ht m)).trans ?_⟩
  exact (sum_smul_mul c t _).trans
    ((congrArg (t * ·) hc).trans (mul_inv_cancel_left₀ (ht0 hx0) z))

/-- A complex number is determined by the real parts of its products with numbers which span the
plane. -/
theorem eq_of_re_mul_eq {X : Fin 3 → ℂ} (hX : ∀ z, ∃ c : Fin 3 → ℝ, ∑ m, c m • X m = z) {a b : ℂ}
    (h : ∀ m, (a * X m).re = (b * X m).re) : a = b := by
  have h1 : ∀ z, ((a - b) * z).re = 0 := fun z => by
    obtain ⟨c, rfl⟩ := hX z
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [mul_smul_comm, Complex.smul_re, sub_mul, Complex.sub_re, h, sub_self, smul_zero]
  have h2 := h1 1
  have h3 := h1 Complex.I
  rw [← sub_eq_zero]
  simp at h2 h3
  exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- The derivative of a function of a coordinate. -/
theorem frameDeriv_comp_holomorphic {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g (x r))
    (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) (m : Fin 3) :
    frameDeriv u m (fun r => g (x r)) r = deriv g (x r) * frameDeriv u m x r := by
  have h1 := hg.mdifferentiableAt.hasMFDerivAt.comp r hx.hasMFDerivAt
  have h2 := frameDeriv_eq_mfderiv (u := u) h1.mdifferentiableAt m
  refine h2.trans ?_
  rw [h1.mfderiv, frameDeriv_eq_mfderiv hx, mfderiv_eq_fderiv]
  exact (fderiv_eq_smul_deriv _).trans (mul_comm _ _)

/-- A function with a section is a coordinate. -/
theorem mfderiv_ne_zero_of_section {c : ℂ → R} {z : ℂ} (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x (c z))
    (hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c z) (h : ∀ᶠ w in 𝓝 z, x (c w) = w) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) x (c z) ≠ 0 := fun h0 => by
  have h1 := hx.hasMFDerivAt.comp z hc.hasMFDerivAt
  rw [h0] at h1
  have h2 : HasFDerivAt (fun w => x (c w)) (0 : ℂ →L[ℂ] ℂ) z :=
    (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv (ContinuousLinearMap.zero_comp _)
  exact zero_ne_one (α := ℂ) (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1)
    (h2.unique ((hasFDerivAt_id z).congr_of_eventuallyEq h)))

end General

/-- The real one-form with the components `a` is the real part of a holomorphic one-form. -/
def IsRealPart {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R]
    (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) (a : Fin 3 → R → ℝ) : Prop :=
  ∀ ⦃x : R → ℂ⦄ ⦃r₀ : R⦄, (∀ᶠ r in 𝓝 r₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) →
    mfderiv 𝓘(ℂ) 𝓘(ℂ) x r₀ ≠ 0 → ∃ h : R → ℂ, ∀ᶠ r in 𝓝 r₀,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h r ∧ ∀ m, a m r = (h r * frameDeriv u m x r).re

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [BoundarylessManifold I P] {p : Fin 2 → (z : P) → TangentSpace I z}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {n : Fin 3 → S → ℝ}
  {u : Fin 3 → (r : S) → TangentSpace 𝓘(ℝ, ℂ) r}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
  {s : ℝ} (hJ : ∀ r, IsQuarterTurn (fun i => s * n i r) fun i => u i r) {x : S → ℂ} {r₀ : S}

omit [IsManifold 𝓘(ℂ) ω S] in
/-- The derivatives of a holomorphic function inherit the quarter turn. -/
theorem isQuarterTurn_frameDeriv {r : S} (hJ : IsQuarterTurn (fun i => s * n i r) fun i => u i r)
    (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) :
    IsQuarterTurn (fun i => s * n i r) fun i => frameDeriv u i x r := by
  obtain ⟨t, -, ht⟩ := exists_frameDeriv_eq_mul (u := u) hx
  simp only [ht]
  exact hJ.const_mul t

include hφ hφ' hJ in
/-- The derivatives of holomorphic functions are harmonic. -/
theorem isHarmonicAt_frameDeriv (hx : ∀ᶠ r in 𝓝 r₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) (z : P) :
    IsHarmonicAt u (sliceStructure hp hn (z, r₀)) (fun i => frameDeriv u i x) r₀ := by
  set he := isLocalFrameOn_stableFrame hp hn
  have hxs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 x r₀ :=
    (contMDiffAt_restrictScalars (contMDiffAt_of_eventually_mdifferentiableAt hx)).of_le
      ENat.LEInfty.out
  have hXd : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (frameDeriv u i x) r₀ := fun i =>
    mdifferentiableAt_frameDeriv (hn.contMDiff_tangent i r₀) hxs
  have h1 : ∀ i j : Fin 3, frameDeriv u i (frameDeriv u j x) r₀ -
      frameDeriv u j (frameDeriv u i x) r₀ =
        ∑ k, sliceStructure hp hn (z, r₀) i j k • frameDeriv u k x r₀ := fun i j => by
    have h2 : ∀ i, frameDeriv (stableFrame p n u) i (fun y : P × S => x y.2) =ᶠ[𝓝 (z, r₀)]
        fun y => (Fin.cons 0 fun i => frameDeriv u i x y.2 : Fin 4 → ℂ) i := fun i => by
      filter_upwards [continuousAt_snd.eventually hx] with y hy
      exact frameDeriv_stableFrame_comp_snd (hasMFDerivAt_restrictScalars hy).mdifferentiableAt i
    have h3 := frameDeriv_frameDeriv_sub_of_contMDiffAt he (f := fun y : P × S => x y.2)
      (x := (z, r₀)) (hxs.comp (z, r₀) contMDiffAt_snd) i.succ j.succ
    have h4 : ∀ i j : Fin 3, frameDeriv (stableFrame p n u) i.succ
        (frameDeriv (stableFrame p n u) j.succ fun y : P × S => x y.2) (z, r₀) =
          frameDeriv u i (frameDeriv u j x) r₀ := fun i j =>
      (frameDeriv_congr (h2 j.succ) i.succ).trans
        (frameDeriv_stableFrame_comp_snd (w := (z, r₀)) (hXd j) i.succ)
    have h5 : frameDeriv (stableFrame p n u) 0 (fun y : P × S => x y.2) (z, r₀) = 0 :=
      (h2 0).self_of_nhds
    rw [h4, h4, Fin.sum_univ_succ, h5, smul_zero, zero_add] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (h2 k.succ).self_of_nhds
  have hnd : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (n i) r₀ := fun i =>
    (hn.contMDiff_normal i r₀).mdifferentiableAt (by simp)
  refine ⟨h1, coclosed_of_closed (n := fun i => s * n i r₀)
    (dn := fun k i => s * frameDeriv u k (n i) r₀) ?_ ?_ (isQuarterTurn_frameDeriv (hJ r₀)
      hx.self_of_nhds) ?_ h1⟩
  · exact fun i j k => structureFunction_neg he j.succ i.succ k.succ _
  · intro i j
    have h2 := (structureFunction_stableFrame_succ hp hn hφ hφ' (z, r₀) i j).2
    rw [← mul_sub, ← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  · intro k i
    have h2 : (fun r => Complex.I * frameDeriv u i x r +
        (s * n (i + 1) r) • frameDeriv u (i + 2) x r) =ᶠ[𝓝 r₀] fun r =>
          (s * n (i + 2) r) • frameDeriv u (i + 1) x r := by
      filter_upwards [hx] with r hr
      exact eq_sub_iff_add_eq.1 (isQuarterTurn_frameDeriv (hJ r) hr i)
    have h3 := frameDeriv_congr (e := u) h2 k
    have hsn : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun r => s * n i r) r₀ := fun i =>
      (hnd i).const_smul s
    have h4 : ∀ i, frameDeriv u k (fun r => s * n i r) r₀ = s * frameDeriv u k (n i) r₀ := fun i =>
      frameDeriv_clm_apply u k (s • ContinuousLinearMap.id ℝ ℝ) (hnd i)
    have h5 := frameDeriv_clm_apply u k (ContinuousLinearMap.mul ℝ ℂ Complex.I) (hXd i)
    have h6 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun r => Complex.I * frameDeriv u i x r) r₀ :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).differentiableAt.comp_mdifferentiableAt (hXd i)
    have h7 := frameDeriv_fun_add u k h6
      (g := fun r => (s * n (i + 1) r) • frameDeriv u (i + 2) x r) ((hsn _).smul (hXd _))
    rw [h7, frameDeriv_fun_smul u k (hsn _) (hXd _), frameDeriv_fun_smul u k (hsn _) (hXd _), h4,
      h4] at h3
    exact eq_sub_iff_add_eq.2 ((congrArg (· + _) h5.symm).trans h3)

include hn in
/-- The derivatives of a coordinate do not all vanish. -/
theorem frameDeriv_ne_zero {r : S} (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r)
    (hx0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) x r ≠ 0) : (fun i => frameDeriv u i x r) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := exists_sum_smul_frameDeriv_eq (hn.exists_eq r) hx hx0 1
  rw [Finset.sum_eq_zero fun m _ => by rw [show frameDeriv u m x r = 0 from congrFun h m,
    smul_zero]] at hc
  exact zero_ne_one hc

include hn in
/-- The derivatives of a holomorphic function are differentiable. -/
private theorem mdifferentiableAt_frameDeriv_of_eventually
    (hx : ∀ᶠ r in 𝓝 r₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) (i : Fin 3) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (frameDeriv u i x) r₀ :=
  mdifferentiableAt_frameDeriv (hn.contMDiff_tangent i r₀)
    ((contMDiffAt_restrictScalars (contMDiffAt_of_eventually_mdifferentiableAt hx)).of_le
      ENat.LEInfty.out)

include hn in
/-- A coordinate at a point is one near the point. -/
private theorem eventually_mfderiv_ne_zero (hx : ∀ᶠ r in 𝓝 r₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r)
    (hx0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) x r₀ ≠ 0) : ∀ᶠ r in 𝓝 r₀, mfderiv 𝓘(ℂ) 𝓘(ℂ) x r ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (frameDeriv_ne_zero hn hx.self_of_nhds hx0)
  have h1 := (mdifferentiableAt_frameDeriv_of_eventually hn hx i).continuousAt
  filter_upwards [hx, h1.eventually_ne hi] with r hr hi h0
  exact hi ((frameDeriv_eq_mfderiv hr i).trans (by rw [h0]; rfl))

include hn hJ in
/-- A form perpendicular to the axis is the real part of a multiple of the derivatives of a
coordinate. -/
theorem eq_re_complexCoeff_mul {r : S} (hx : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r)
    (hx0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) x r ≠ 0) {a : Fin 3 → ℝ} (ha : ∑ i, n i r * a i = 0) (m : Fin 3) :
    a m = (complexCoeff a (fun j => frameDeriv u j x r) * frameDeriv u m x r).re := by
  have hr0 := frameDeriv_ne_zero hn hx hx0
  have h1 := isQuarterTurn_frameDeriv (hJ r) hx
  refine h1.eq_re_mul (fun c hc hc' => ?_) hr0 ?_ m
  · have hs : s ≠ 0 := fun hs => hr0 (funext fun i => by
      have h2 := h1 i
      simpa [hs] using h2)
    refine hn.eq_zero r c ?_ ?_
    · refine (mul_eq_zero.1 ?_).resolve_left hs
      rw [← hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · obtain ⟨t, ht0, ht⟩ := exists_frameDeriv_eq_mul (u := u) hx
      simp only [ht] at hc'
      exact (mul_eq_zero.1 ((sum_smul_mul c t _).symm.trans hc')).resolve_left (ht0 hx0)
  · simp only [mul_assoc, ← Finset.mul_sum, ha, mul_zero]

include hφ hφ' hJ in
/-- **The coefficients of harmonic forms** with respect to a coordinate are holomorphic. -/
theorem mdifferentiableAt_complexCoeff {a : Fin 3 → S → ℝ}
    (ha : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) (a i) r₀) (han : ∀ r, ∑ i, n i r * a i r = 0) (z : P)
    (h : IsHarmonicAt u (sliceStructure hp hn (z, r₀)) a r₀)
    (hx : ∀ᶠ r in 𝓝 r₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) x r) (hx0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) x r₀ ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun r => complexCoeff (fun j => a j r) fun j => frameDeriv u j x r) r₀ := by
  set X : Fin 3 → S → ℂ := fun i => frameDeriv u i x
  have hXd := mdifferentiableAt_frameDeriv_of_eventually hn hx
  have hX0 : (fun i => X i r₀) ≠ 0 := frameDeriv_ne_zero hn hx.self_of_nhds hx0
  set F : S → ℂ := fun r => complexCoeff (fun j => a j r) fun j => X j r
  have hF : ∀ᶠ r in 𝓝 r₀, ∀ m, a m r = (F r * X m r).re := by
    filter_upwards [hx, eventually_mfderiv_ne_zero hn hx hx0] with r h1 h2
    exact eq_re_complexCoeff_mul hn hJ h1 h2 (han r)
  have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F r₀ := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) (fun r j => X j r) r₀ :=
      (mdifferentiableAt_iff _ _).2 ⟨continuousAt_pi.2 fun j => (hXd j).continuousAt,
        differentiableWithinAt_pi.2 fun j => ((mdifferentiableAt_iff _ _).1 (hXd j)).2⟩
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) (fun r j => a j r) r₀ :=
      (mdifferentiableAt_iff _ _).2 ⟨continuousAt_pi.2 fun j => (ha j).continuousAt,
        differentiableWithinAt_pi.2 fun j => ((mdifferentiableAt_iff _ _).1 (ha j)).2⟩
    exact DifferentiableAt.comp_mdifferentiableAt (f := fun r => (fun j => a j r, fun j => X j r))
      (differentiableAt_complexCoeff hX0) (h2.prodMk_space h1)
  obtain ⟨t, ht0, ht⟩ := exists_frameDeriv_eq_mul (u := u) hx.self_of_nhds
  replace ht0 := ht0 hx0
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F r₀
  let M : ℂ →L[ℝ] ℂ := D.comp (ContinuousLinearMap.mul ℝ ℂ t⁻¹)
  have hM : ∀ k, M (X k r₀) = frameDeriv u k F r₀ := fun k => by
    show D (t⁻¹ * frameDeriv u k x r₀) = _
    rw [ht, inv_mul_cancel_left₀ ht0]
    rfl
  have hd : ∀ k m, frameDeriv u k (a m) r₀ =
      (F r₀ * frameDeriv u k (X m) r₀ + frameDeriv u k F r₀ * X m r₀).re := fun k m => by
    rw [frameDeriv_congr (hF.mono fun r hr => hr m) k, ← frameDeriv_fun_mul u k hFd (hXd m)]
    exact frameDeriv_clm_apply u k Complex.reCLM
      (hFd.hasMFDerivAt.mul' (hXd m).hasMFDerivAt).mdifferentiableAt
  have hX := isHarmonicAt_frameDeriv hφ hφ' hp hn hJ hx z
  have h6 := re_eq_zero_of_harmonic hX.closed hX.coclosed (F := F r₀) (Y := fun k => M (X k r₀))
    (fun i j => by
      have e := h.closed i j
      simp only [hd, hF.self_of_nhds _] at e
      simp only [hM]
      exact e) (by
      have e := h.coclosed
      simp only [hd, hF.self_of_nhds _] at e
      simp only [hM]
      exact e)
  have h7 := (isQuarterTurn_frameDeriv (hJ r₀) hx.self_of_nhds).eq_mul_of_re_eq_zero hX0 (M := M)
    h6.1 h6.2
  have h8 : (ContinuousLinearMap.mul ℂ ℂ (M 1 * t)).restrictScalars ℝ = D := by
    ext1 v
    show M 1 * t * v = D v
    rw [mul_assoc, ← h7]
    show D (t⁻¹ * (t * v)) = D v
    rw [inv_mul_cancel_left₀ ht0]
  exact HasMFDerivAt.mdifferentiableAt (f' := ContinuousLinearMap.mul ℂ ℂ (M 1 * t))
    ⟨hFd.continuousAt, hFd.hasMFDerivAt.2.of_restrictScalars ℝ h8⟩

include hφ hφ' hJ in
/-- **Harmonic forms are real parts of holomorphic forms.** -/
theorem isRealPart_of_isHarmonicAt {a : Fin 3 → S → ℝ} (ha : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (a i))
    (han : ∀ r, ∑ i, n i r * a i r = 0) (z : P)
    (h : ∀ r, IsHarmonicAt u (sliceStructure hp hn (z, r)) a r) : IsRealPart u a := by
  refine fun x r₀ hx hx0 => ⟨fun r => complexCoeff (fun j => a j r) fun j => frameDeriv u j x r, ?_⟩
  filter_upwards [hx.eventually_nhds, eventually_mfderiv_ne_zero hn hx hx0] with r h1 h2
  exact ⟨mdifferentiableAt_complexCoeff hφ hφ' hp hn hJ
    (fun i => (ha i r).mdifferentiableAt (by simp)) han z (h r) h1 h2,
      eq_re_complexCoeff_mul hn hJ h1.self_of_nhds h2 (han r)⟩

include hφ hφ' hJ in
/-- **Self-dual forms in the kernel of the adjoint** which come from the second factor are real
parts of holomorphic forms. -/
theorem isRealPart_of_deformationAdjointAt {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {ψ : S → V'} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V') ∞ ψ)
    (hψ' : ∀ r, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V') ψ r))
    (hpf : ∀ k z, structureFunction hp 0 1 k z = 0) {W : S → FormSpace}
    (hW : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, FormSpace) ∞ W) (hW0 : ∀ r, W r 0 = 0)
    (hWn : ∀ r, ∑ i, n i r • W r i.succ = 0) (z : P)
    (h0 : ∀ r, deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0 (fun x : P × S => W x.2)
      (z, r) = 0) (l : ℍ[ℝ] →L[ℝ] ℝ) : IsRealPart u fun m r => l (W r m.succ) := by
  have hWi : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun r => W r i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contMDiff.comp hW
  refine isRealPart_of_isHarmonicAt hφ hφ' hp hn hJ (fun i => l.contMDiff.comp (hWi i.succ))
    (fun r => ?_) z fun r => ?_
  · rw [← map_zero l, ← hWn r, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul l _ _).symm
  · exact (isHarmonicAt_of_deformationAdjointAt hφ hφ' hψ hψ' hp hn hpf
      ((hW r).mdifferentiableAt (by simp)) hW0 (h0 r)).clm_apply
        (fun i => (hWi i.succ r).mdifferentiableAt (by simp)) l

end Harmonic

end FurtherProofs.PropertyP
