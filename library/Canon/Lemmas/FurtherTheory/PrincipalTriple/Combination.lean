/-
Complex combinations of a triple with the relations of `su(2)` and their centralisers.
-/
import Canon.Gauge.PrincipalTriple
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# All combinations of a principal triple are regular

Let `t₁, t₂, t₃` lie in the Lie algebra of a group of matrices and satisfy `[t₁, t₂] = t₃` with its
cyclic permutations.  After a rotation if need be, conjugation by `exp (s t₃)`, with `s` a complex
number, moves a non-zero complex combination of them as close as we like to the line of `t₁ + i t₂`,
and in a limit a centraliser can only grow.

## Main results

* `FurtherTheory.PrincipalTriple.finrank_combination_le`: the centraliser of a non-zero complex
  combination of `t₁, t₂, t₃` in the complexified Lie algebra has at most the dimension of that of
  `t₁ + i t₂`.
-/

open Filter Matrix Module Topology Gauge
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace FurtherTheory.PrincipalTriple

/-- If a linear map depends continuously on a parameter near `0` and its kernel has dimension at
least `k` for parameters arbitrarily close to `0`, so has its kernel at `0`. -/
theorem le_finrank_ker_of_frequently {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {T : ℂ → V →ₗ[ℂ] W}
    (hT : ∀ v, ContinuousAt (fun z => T z v) 0) {k : ℕ}
    (h : ∃ᶠ z in 𝓝[≠] (0 : ℂ), k ≤ finrank ℂ (LinearMap.ker (T z))) :
    k ≤ finrank ℂ (LinearMap.ker (T 0)) := by
  let b := finBasis ℂ (LinearMap.range (T 0))
  choose v hv using fun i => (b i).2
  have hli : LinearIndependent ℂ fun i => T 0 (v i) := by
    have := b.linearIndependent.map' (LinearMap.range (T 0)).subtype (Submodule.ker_subtype _)
    exact (funext hv : (fun i => T 0 (v i)) = _) ▸ this
  have hcont : ContinuousAt (fun z i => T z (v i)) 0 := continuousAt_pi.2 fun i => hT (v i)
  obtain ⟨z, hk, hz⟩ := (h.and_eventually
    ((hcont.eventually hli.eventually).filter_mono nhdsWithin_le_nhds)).exists
  have hr : finrank ℂ (LinearMap.range (T 0)) ≤ finrank ℂ (LinearMap.range (T z)) := by
    have h1 : LinearIndependent ℂ fun i => (⟨T z (v i), v i, rfl⟩ : LinearMap.range (T z)) :=
      LinearIndependent.of_comp (LinearMap.range (T z)).subtype hz
    simpa using h1.fintype_card_le_finrank
  have h0 := (T 0).finrank_range_add_finrank_ker
  have h1 := (T z).finrank_range_add_finrank_ker
  omega

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}

theorem mem_complexCentralizer_iff {x y : Matrix n n ℂ} :
    y ∈ complexCentralizer G x ↔ y ∈ Submodule.span ℂ (lieAlgebra G) ∧ x * y = y * x := by
  rw [complexCentralizer, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The dimension of a centraliser in a limit: if a matrix `x z` depends continuously on `z` near
`0` and has a centraliser of dimension at least `k` for `z` arbitrarily close to `0`, so has
`x 0`. -/
theorem le_finrank_complexCentralizer_of_frequently {x : ℂ → Matrix n n ℂ}
    (hx : ContinuousAt x 0) {k : ℕ}
    (h : ∃ᶠ z in 𝓝[≠] (0 : ℂ), k ≤ finrank ℂ (complexCentralizer G (x z))) :
    k ≤ finrank ℂ (complexCentralizer G (x 0)) := by
  set H := Submodule.span ℂ (lieAlgebra G)
  have hker : ∀ a : Matrix n n ℂ, finrank ℂ (complexCentralizer G a) = finrank ℂ (LinearMap.ker
      ((LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a).comp H.subtype)) := fun a => by
    rw [LinearMap.ker_comp, complexCentralizer, ← Submodule.map_comap_subtype]
    exact ((Submodule.equivMapOfInjective H.subtype H.injective_subtype _).finrank_eq).symm
  rw [hker]
  simp only [hker] at h
  exact le_finrank_ker_of_frequently (T := fun z =>
    (LinearMap.mulLeft ℂ (x z) - LinearMap.mulRight ℂ (x z)).comp H.subtype)
    (fun v => (hx.mul continuousAt_const).sub (continuousAt_const.mul hx)) h

/-- The exponentials of a matrix and its negative are inverse to one another. -/
theorem exp_mul_exp_neg (A : Matrix n n ℂ) : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- The exponential of a matrix as an invertible matrix. -/
def expUnit (A : Matrix n n ℂ) : (Matrix n n ℂ)ˣ where
  val := NormedSpace.exp A
  inv := NormedSpace.exp (-A)
  val_inv := exp_mul_exp_neg A
  inv_val := by simpa using exp_mul_exp_neg (-A)

/-- Conjugation by `exp (s X)`, with `X` in the Lie algebra of a group of matrices and `s` a complex
number, preserves the complexified Lie algebra. -/
theorem expUnit_conj_mem_span_lieAlgebra {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) (s : ℂ)
    {Y : Matrix n n ℂ} (hY : Y ∈ Submodule.span ℂ (lieAlgebra G)) :
    expUnit (s • X) * Y * ((expUnit (s • X))⁻¹ : (Matrix n n ℂ)ˣ) ∈
      Submodule.span ℂ (lieAlgebra G) := by
  set H := Submodule.span ℂ (lieAlgebra G)
  -- real parameters
  have hreal : ∀ r : ℝ, expUnit ((r : ℂ) • X) * Y *
      ((expUnit ((r : ℂ) • X))⁻¹ : (Matrix n n ℂ)ˣ) ∈ H := fun r => by
    have h1 : ((expUnit ((r : ℂ) • X) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ G := hX r
    have h2 : (((expUnit ((r : ℂ) • X))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ G := by
      have := hX (-r)
      rwa [neg_smul] at this
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      refine Submodule.subset_span fun t => ?_
      rw [← smul_mul_assoc, ← mul_smul_comm]
      exact (Matrix.exp_units_conj (expUnit ((r : ℂ) • X)) (t • Y)).symm ▸
        G.mul_mem (G.mul_mem h1 (hY t)) h2
    | zero => simp
    | add Y Z _ _ hY hZ => rw [mul_add, add_mul]; exact H.add_mem hY hZ
    | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc]; exact H.smul_mem c hY
  obtain ⟨K, hK⟩ := H.exists_isCompl
  let f : ℂ → Matrix n n ℂ := fun s => K.projection H hK.symm
    (NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • -X))
  have hf : Differentiable ℂ f := by
    have h1 : Differentiable ℂ fun s : ℂ => NormedSpace.exp (s • X) := fun s =>
      (hasDerivAt_exp_smul_const X s).differentiableAt
    have h2 : Differentiable ℂ fun s : ℂ => NormedSpace.exp (s • -X) := fun s =>
      (hasDerivAt_exp_smul_const (-X) s).differentiableAt
    exact (K.projection H hK.symm).toContinuousLinearMap.differentiable.comp
      ((h1.mul_const Y).mul h2)
  have h0 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), f s = 0 := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun r hr => by simpa using hr⟩
    refine htend.frequently (Eventually.frequently (Eventually.of_forall fun r => ?_))
    have := hreal r
    refine (Submodule.projection_apply_eq_zero_iff hK.symm).2 ?_
    rwa [smul_neg]
  have := (hf.differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) h0 (Set.mem_univ s)
  have h3 := (Submodule.projection_apply_eq_zero_iff hK.symm).1 this
  rwa [smul_neg] at h3

/-- If `[r, e] = c e`, conjugation by `exp (s r)` multiplies `e` by `exp (s c)`. -/
theorem expUnit_conj_eq_smul {r e : Matrix n n ℂ} {c : ℂ} (h : r * e - e * r = c • e) (s : ℂ) :
    expUnit (s • r) * e * ((expUnit (s • r))⁻¹ : (Matrix n n ℂ)ˣ) = Complex.exp (s * c) • e := by
  have h1 : SemiconjBy e (s • r + algebraMap ℂ _ (s * c)) (s • r) := by
    rw [SemiconjBy, mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
      sub_eq_iff_eq_add.1 h, smul_add, smul_smul, add_comm]
  have h2 : e * NormedSpace.exp (s • r + algebraMap ℂ _ (s * c)) = NormedSpace.exp (s • r) * e :=
    h1.exp_right
  have h3 : NormedSpace.exp (s • r + algebraMap ℂ (Matrix n n ℂ) (s * c)) =
      Complex.exp (s * c) • NormedSpace.exp (s • r) := by
    have h4 : NormedSpace.exp (algebraMap ℂ (Matrix n n ℂ) (s * c)) =
        algebraMap ℂ _ (Complex.exp (s * c)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.algebraMap_exp_comm (s * c)).symm
    rw [Matrix.exp_add_of_commute _ _ (Algebra.commutes (s * c) (s • r)).symm, h4,
      ← Algebra.commutes, ← Algebra.smul_def]
  change NormedSpace.exp (s • r) * e * NormedSpace.exp (-(s • r)) = _
  rw [← h2, h3, mul_smul_comm, smul_mul_assoc, mul_assoc, exp_mul_exp_neg, mul_one]

/-- A centraliser does not become smaller under a conjugation by `exp (s X)`, with `X` in the Lie
algebra and `s` a complex number. -/
theorem finrank_le_expUnit_conj {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra G) (s : ℂ)
    (x : Matrix n n ℂ) : finrank ℂ (complexCentralizer G x) ≤ finrank ℂ (complexCentralizer G
      (expUnit (s • X) * x * ((expUnit (s • X))⁻¹ : (Matrix n n ℂ)ˣ))) := by
  have hu := fun {y} => expUnit_conj_mem_span_lieAlgebra (G := G) hX s (Y := y)
  generalize expUnit (s • X) = u at hu ⊢
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    (LinearMap.mulRight ℂ ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).comp
      (LinearMap.mulLeft ℂ (u : Matrix n n ℂ))
  have hφ : Function.Injective φ := fun a b h => u.mul_right_inj.1 ((u⁻¹).mul_left_inj.1 h)
  refine ((Submodule.equivMapOfInjective φ hφ _).finrank_eq.trans_le (Submodule.finrank_mono ?_))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hy, hc⟩ := mem_complexCentralizer_iff.1 hy
  refine mem_complexCentralizer_iff.2 ⟨hu hy, ?_⟩
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  calc u * x * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (u * y * (u⁻¹ : (Matrix n n ℂ)ˣ))
      = u * (x * y) * (u⁻¹ : (Matrix n n ℂ)ˣ) := by simp [mul_assoc]
    _ = u * y * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (u * x * (u⁻¹ : (Matrix n n ℂ)ˣ)) := by
      rw [hc]; simp [mul_assoc]

/-- A matrix and its non-zero multiples have the same centraliser. -/
theorem complexCentralizer_smul {z : ℂ} (hz : z ≠ 0) (x : Matrix n n ℂ) :
    complexCentralizer G (z • x) = complexCentralizer G x := by
  ext y
  rw [mem_complexCentralizer_iff, mem_complexCentralizer_iff, smul_mul_assoc, mul_smul_comm]
  exact and_congr_right fun _ => (smul_right_injective _ hz).eq_iff

variable {A B C : Matrix n n ℂ}

/-- If `[C, A] = B` and `[B, C] = A`, conjugation by `exp (s C)` preserves the line of `A + i B`. -/
theorem expUnit_conj_add (hA : C * A - A * C = B) (hB : B * C - C * B = A) (s : ℂ) :
    expUnit (s • C) * (A + Complex.I • B) * ((expUnit (s • C))⁻¹ : (Matrix n n ℂ)ˣ) =
      Complex.exp (-(s * Complex.I)) • (A + Complex.I • B) := by
  rw [expUnit_conj_eq_smul (c := -Complex.I), mul_neg]
  have hB' : C * B - B * C = -A := by rw [← hB, neg_sub]
  calc C * (A + Complex.I • B) - (A + Complex.I • B) * C
      = (C * A - A * C) + Complex.I • (C * B - B * C) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    _ = -Complex.I • (A + Complex.I • B) := by
        rw [hA, hB', smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg,
          neg_smul, add_comm]

/-- The same for the conjugate combination. -/
theorem expUnit_conj_sub (hA : C * A - A * C = B) (hB : B * C - C * B = A) (s : ℂ) :
    expUnit (s • C) * (A - Complex.I • B) * ((expUnit (s • C))⁻¹ : (Matrix n n ℂ)ˣ) =
      Complex.exp (s * Complex.I) • (A - Complex.I • B) := by
  rw [expUnit_conj_eq_smul (c := Complex.I)]
  have hB' : C * B - B * C = -A := by rw [← hB, neg_sub]
  calc C * (A - Complex.I • B) - (A - Complex.I • B) * C
      = (C * A - A * C) - Complex.I • (C * B - B * C) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    _ = Complex.I • (A - Complex.I • B) := by
        rw [hA, hB', smul_sub, smul_smul, Complex.I_mul_I, smul_neg, neg_smul, one_smul,
          sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- Conjugation by `exp (s C)` fixes `C`. -/
theorem expUnit_conj_self (C : Matrix n n ℂ) (s : ℂ) :
    expUnit (s • C) * C * ((expUnit (s • C))⁻¹ : (Matrix n n ℂ)ˣ) = C := by
  rw [expUnit_conj_eq_smul (c := 0) (by simp), mul_zero, Complex.exp_zero, one_smul]

/-- Conjugation by `exp (s C)` rotates `A` and `B` by the angle `s`. -/
theorem expUnit_conj_rotate (hA : C * A - A * C = B) (hB : B * C - C * B = A) (s a b : ℂ) :
    expUnit (s • C) * (a • A + b • B) * ((expUnit (s • C))⁻¹ : (Matrix n n ℂ)ˣ) =
      (a * Complex.cos s - b * Complex.sin s) • A +
        (a * Complex.sin s + b * Complex.cos s) • B := by
  have h1 : a • A + b • B = ((a - Complex.I * b) / 2) • (A + Complex.I • B) +
      ((a + Complex.I * b) / 2) • (A - Complex.I • B) := by
    match_scalars
    · ring
    · linear_combination b * Complex.I_mul_I
  have hlin : ∀ (x y : ℂ) (u v P Q : Matrix n n ℂ),
      u * (x • P + y • Q) * v = x • (u * P * v) + y • (u * Q * v) := by
    intros
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [h1, hlin, expUnit_conj_add hA hB, expUnit_conj_sub hA hB, Complex.cos, Complex.sin, ← neg_mul]
  match_scalars
  · ring
  · linear_combination (-b / 2 * (Complex.exp (-s * Complex.I) + Complex.exp (s * Complex.I))) *
      Complex.I_mul_I

/-- A combination with a part along `A + i B` degenerates to `A + i B`, whose centraliser is
therefore at least as large. -/
theorem finrank_le_of_ne_zero (hC : C ∈ lieAlgebra G) (hA : C * A - A * C = B)
    (hB : B * C - C * B = A) {α : ℂ} (hα : α ≠ 0) (β γ : ℂ) :
    finrank ℂ (complexCentralizer G
      (α • (A + Complex.I • B) + β • (A - Complex.I • B) + γ • C)) ≤
      finrank ℂ (complexCentralizer G (A + Complex.I • B)) := by
  set x := α • (A + Complex.I • B) + β • (A - Complex.I • B) + γ • C with hx
  have hlim := le_finrank_complexCentralizer_of_frequently (G := G)
    (x := fun z => α • (A + Complex.I • B) + (β * z ^ 2) • (A - Complex.I • B) + (γ * z) • C)
    (k := finrank ℂ (complexCentralizer G x)) (by fun_prop) (Eventually.frequently ?_)
  · rwa [zero_pow two_ne_zero, mul_zero, mul_zero, zero_smul, zero_smul, add_zero, add_zero,
      complexCentralizer_smul hα] at hlim
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : z ≠ 0 := hz
  refine (finrank_le_expUnit_conj hC (-Complex.I * Complex.log z) x).trans_eq ?_
  rw [← complexCentralizer_smul hz]
  have hs : -Complex.I * Complex.log z * Complex.I = Complex.log z := by
    linear_combination (-Complex.log z) * Complex.I_mul_I
  have hexp : Complex.exp (-Complex.I * Complex.log z * Complex.I) = z := by
    rw [hs, Complex.exp_log hz]
  have hexp' : Complex.exp (-(-Complex.I * Complex.log z * Complex.I)) = z⁻¹ := by
    rw [Complex.exp_neg, hexp]
  have hlin : ∀ (u v : Matrix n n ℂ) (P Q R : Matrix n n ℂ),
      u * (α • P + β • Q + γ • R) * v = α • (u * P * v) + β • (u * Q * v) + γ • (u * R * v) := by
    intros
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hx, hlin, expUnit_conj_add hA hB, expUnit_conj_sub hA hB, expUnit_conj_self, hexp, hexp',
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, mul_right_comm,
    mul_inv_cancel₀ hz, one_mul, mul_comm z β, mul_assoc, ← pow_two, mul_comm z γ]

/-- The centraliser of a non-zero complex combination of a triple with the relations of `su(2)` in
the complexified Lie algebra has at most the dimension of the centraliser of `t₁ + i t₂`. -/
theorem finrank_combination_le {t : Fin 3 → Matrix n n ℂ} (ht : ∀ a, t a ∈ lieAlgebra G)
    (h2 : t 0 * t 1 - t 1 * t 0 = t 2) (h0 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h1 : t 2 * t 0 - t 0 * t 2 = t 1) {c : Fin 3 → ℂ} (hc : c ≠ 0) :
    finrank ℂ (complexCentralizer G (∑ a, c a • t a)) ≤
      finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) := by
  -- combinations with a part along `t₁ + i t₂`
  have key : ∀ c : Fin 3 → ℂ, c 0 - Complex.I * c 1 ≠ 0 →
      finrank ℂ (complexCentralizer G (∑ a, c a • t a)) ≤
        finrank ℂ (complexCentralizer G (t 0 + Complex.I • t 1)) := fun c hc => by
    have h3 : ∑ a, c a • t a = ((c 0 - Complex.I * c 1) / 2) • (t 0 + Complex.I • t 1) +
        ((c 0 + Complex.I * c 1) / 2) • (t 0 - Complex.I • t 1) + c 2 • t 2 := by
      rw [Fin.sum_univ_three]
      match_scalars
      · ring
      · linear_combination c 1 * Complex.I_mul_I
      · ring
    rw [h3]
    exact finrank_le_of_ne_zero (ht 2) h1 h0 (div_ne_zero hc two_ne_zero) _ _
  by_cases h : c 0 - Complex.I * c 1 = 0
  · -- a rotation about the first axis produces such a part
    have hrot : ∀ s : ℂ, expUnit (s • t 0) * (∑ a, c a • t a) *
        ((expUnit (s • t 0))⁻¹ : (Matrix n n ℂ)ˣ) =
        ∑ a, (![c 0, c 1 * Complex.cos s - c 2 * Complex.sin s,
          c 1 * Complex.sin s + c 2 * Complex.cos s] : Fin 3 → ℂ) a • t a := fun s => by
      rw [Fin.sum_univ_three, Fin.sum_univ_three, add_assoc, mul_add, add_mul,
        expUnit_conj_rotate h2 h1, mul_smul_comm, smul_mul_assoc, expUnit_conj_self, add_assoc]
      rfl
    have hle := fun s => (finrank_le_expUnit_conj (ht 0) s (∑ a, c a • t a)).trans_eq (by rw [hrot])
    by_cases h3 : c 1 = 0
    · have h4 : c 0 = 0 := by rwa [h3, mul_zero, sub_zero] at h
      have h5 : c 2 ≠ 0 := fun h5 => hc (funext fun a => by fin_cases a <;> assumption)
      refine (hle (Real.pi / 2)).trans (key _ ?_)
      simp [h4, h3, h5]
    · refine (hle Real.pi).trans (key _ ?_)
      have : c 0 = Complex.I * c 1 := sub_eq_zero.1 h
      simp [this, h3]
  · exact key c h

end FurtherTheory.PrincipalTriple

end
