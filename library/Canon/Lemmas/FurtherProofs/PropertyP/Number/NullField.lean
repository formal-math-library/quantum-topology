/-
The squares of elements of the cokernel on a product of surfaces are holomorphic.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.HolomorphicField
import Canon.Lemmas.StateIntegral.PeriodicLiouville
import Mathlib.Analysis.Complex.Conformal

/-!
# The square of a field

A self-dual form on the product of a flat surface `P` and a surface `R` without component along the
Kähler form is a one-form along `R`, the real part of a complex one.  If it is in the kernel of the
formal adjoint of the deformation operator, then the square of the complex form is a holomorphic
function on `P`, at each point of `R`.  If the square is periodic and the form grows slowly, then the
square is constant by Liouville's theorem.

## Main definition

* `FurtherProofs.PropertyP.formSquare n v a`: the square of the value `a` on the vector `v`.

## Main results

* `FurtherProofs.PropertyP.IsNormalFree.differentiable_formSquare`: the square is holomorphic.
* `FurtherProofs.PropertyP.IsNormalFree.formSquare_eq`: the square is constant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The component of a form with values in the quaternions along the vector `v`. -/
def formAlong (v : Fin 3 → ℝ) : FormSpace →L[ℝ] ℍ[ℝ] :=
  ∑ i : Fin 3, v i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ

theorem formAlong_apply (v : Fin 3 → ℝ) (a : FormSpace) :
    formAlong v a = ∑ i : Fin 3, v i • a i.succ := by
  simp only [formAlong, FunLike.coe_sum, Finset.sum_apply, smul_apply]
  rfl

/-- The product of the vectors `n` and `v`. -/
def turnedVector (n v : Fin 3 → ℝ) (i : Fin 3) : ℝ := n (i + 1) * v (i + 2) - n (i + 2) * v (i + 1)

/-- The square of the complex form with the real part `a`, on the vector `v`: the quarter turn about
`n` belongs to the multiplication by `i`. -/
def formSquare (n v : Fin 3 → ℝ) (a : FormSpace) : ℂ :=
  ⟨⟪formAlong v a, formAlong v a⟫ - ⟪formAlong (turnedVector n v) a,
    formAlong (turnedVector n v) a⟫, -(2 * ⟪formAlong v a, formAlong (turnedVector n v) a⟫)⟩

theorem norm_formSquare_le (n v : Fin 3 → ℝ) (a : FormSpace) :
    ‖formSquare n v a‖ ≤ (‖formAlong v‖ + ‖formAlong (turnedVector n v)‖) ^ 2 * ‖a‖ ^ 2 := by
  have h1 : ∀ v v', |⟪formAlong v a, formAlong v' a⟫| ≤ ‖formAlong v‖ * ‖formAlong v'‖ * ‖a‖ ^ 2 :=
    fun v v' => (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((formAlong v).le_opNorm a)
      ((formAlong v').le_opNorm a) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 := Complex.norm_le_abs_re_add_abs_im (formSquare n v a)
  simp only [formSquare] at h2 ⊢
  rw [abs_neg, abs_mul, abs_two] at h2
  have h3 := abs_sub ⟪formAlong v a, formAlong v a⟫
    ⟪formAlong (turnedVector n v) a, formAlong (turnedVector n v) a⟫
  linarith [h1 v v, h1 v (turnedVector n v), h1 (turnedVector n v) (turnedVector n v)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r} {c : ℂ → P}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E']
  [IsManifold J ∞ R] [BoundarylessManifold J R] in
/-- Derivatives along a map from the plane which takes the coordinate fields to the frame. -/
theorem exists_hasFDerivAt_comp_plane (hn : ∀ r, ∑ i, n i r * n i r = 1)
    (hn' : ∀ r, ∑ i, n i r • u i r = 0) {ζ : ℂ} (hc : MDifferentiableAt 𝓘(ℝ, ℂ) I c ζ)
    (hc0 : mfderiv 𝓘(ℝ, ℂ) I c ζ (1 : ℂ) = p 0 (c ζ))
    (hc1 : mfderiv 𝓘(ℝ, ℂ) I c ζ Complex.I = p 1 (c ζ)) (r : R)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : P × R → V}
    (hΦ : MDifferentiableAt (I.prod J) 𝓘(ℝ, V) Φ (c ζ, r)) :
    ∃ L : ℂ →L[ℝ] V, HasFDerivAt (fun ζ => Φ (c ζ, r)) L ζ ∧
      L 1 = frameDeriv (stableFrame p n u) 0 Φ (c ζ, r) ∧
      L Complex.I = ∑ k : Fin 3, n k r • frameDeriv (stableFrame p n u) k.succ Φ (c ζ, r) := by
  have h1 := hc.hasMFDerivAt.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := J) r ζ)
  have h2 := hΦ.hasMFDerivAt.comp ζ h1
  refine ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 h2, ?_, ?_⟩
  · exact congrArg (mfderiv (I.prod J) 𝓘(ℝ, V) Φ (c ζ, r)) (Prod.ext hc0 rfl)
  · have h3 := sum_smul_stableFrame (p := p) (n := n) (u := u) (Fin.cons 0 fun k => n k r) (c ζ, r)
    rw [Fin.sum_univ_succ] at h3
    simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add, hn, one_smul] at h3
    have h4 := congrArg (mfderiv (I.prod J) 𝓘(ℝ, V) Φ (c ζ, r)) h3
    rw [map_sum] at h4
    simp only [map_smul] at h4
    refine Eq.trans ?_ h4.symm
    exact congrArg (mfderiv (I.prod J) 𝓘(ℝ, V) Φ (c ζ, r)) (Prod.ext hc1 (hn' r).symm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))
  {w : P × R → FormSpace} (h : IsNormalFree n w) {A : Fin 4 → P × R → ℍ[ℝ]}
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
  (hpf : ∀ k z, structureFunction hp 0 1 k z = 0)

include h hφ hφ' hψ hψ' hpf in
/-- **The square is holomorphic** on the flat surface. -/
theorem IsNormalFree.differentiable_formSquare (hA : ∀ k x, (A k x).re = 0)
    (hw : ContMDiff (I.prod J) 𝓘(ℝ, FormSpace) ∞ w)
    (h0 : ∀ x, deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) A w x = 0)
    (hc : ContMDiff 𝓘(ℝ, ℂ) I ∞ c) (hc0 : ∀ ζ, mfderiv 𝓘(ℝ, ℂ) I c ζ (1 : ℂ) = p 0 (c ζ))
    (hc1 : ∀ ζ, mfderiv 𝓘(ℝ, ℂ) I c ζ Complex.I = p 1 (c ζ)) (r : R) (v : Fin 3 → ℝ) :
    Differentiable ℂ fun ζ => formSquare (fun i => n i r) v (w (c ζ, r)) := by
  set e := stableFrame p n u
  set v' := turnedVector (fun i => n i r) v with hv'
  have hLm : ∀ v (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a, formAlong v (mapForm T a) = T (formAlong v a) :=
    fun v T a => by simp only [formAlong_apply, mapForm_apply, map_sum, map_smul]
  let Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → FormSpace → ℝ := fun v v' a =>
    ⟪formAlong v a, formAlong v' a⟫
  have hwd : ∀ x, MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) w x := fun x =>
    (hw x).mdifferentiableAt (by simp)
  have hQd : ∀ v v' x, MDifferentiableAt (I.prod J) 𝓘(ℝ) (fun x => Q v v' (w x)) x :=
    fun v v' x => ((contDiff_inner (𝕜 := ℝ)).comp_contMDiff
      (((formAlong v).contMDiff.comp hw).prodMk_space ((formAlong v').contMDiff.comp hw))
        x).mdifferentiableAt (by simp)
  have hQ : ∀ v v' k x, frameDeriv e k (fun x => Q v v' (w x)) x =
      ⟪formAlong v (formCovDeriv e A w k x), formAlong v' (w x)⟫ +
        ⟪formAlong v (w x), formAlong v' (formCovDeriv e A w k x)⟫ :=
    fun v v' k x => by
      have h1 := frameDeriv_fun_bilin e k (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ)
        (((formAlong v).contMDiff.comp hw x).mdifferentiableAt (by simp))
        (((formAlong v').contMDiff.comp hw x).mdifferentiableAt (by simp))
      refine h1.trans ?_
      have h2 : ∀ v, frameDeriv e k (formAlong v ∘ w) x = formAlong v (frameDeriv e k w x) :=
        fun v => frameDeriv_clm_apply e k (formAlong v) (hwd x)
      have h3 := inner_lie_left (hA k x) (formAlong v (w x)) (formAlong v' (w x))
      have h4 : ∀ a b : ℍ[ℝ], innerSL ℝ a b = ⟪a, b⟫ := fun _ _ => rfl
      rw [h2, h2, formCovDeriv, map_add, map_add, hLm, hLm, inner_add_left, inner_add_right]
      simp only [Function.comp_apply, h4]
      rw [show bracketWith (A k x) (formAlong v (w x)) = ⁅A k x, formAlong v (w x)⁆ from rfl, h3,
        show bracketWith (A k x) (formAlong v' (w x)) = ⁅A k x, formAlong v' (w x)⁆ from rfl]
      ring
  -- the equation of Cauchy and Riemann
  set D : P × R → FormSpace := fun x => ∑ k : Fin 3, n k x.2 • formCovDeriv e A w k.succ x
  have hD : ∀ x i, D x i = ∑ k : Fin 3, n k x.2 • formCovDeriv e A w k.succ x i := fun x i => by
    simp only [D, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  have hD0 : ∀ z (i : Fin 3), formCovDeriv e A w 0 (z, r) i.succ =
      n (i + 1) r • D (z, r) (i + 2).succ - n (i + 2) r • D (z, r) (i + 1).succ := fun z i => by
    rw [hD, hD]
    exact h.formCovDeriv_zero_eq hφ hφ' hψ hψ' hp hn hpf (fun k => hA k _) (hwd _) (h0 _) i
  have hDn : ∀ z, ∑ i : Fin 3, n i r • D (z, r) i.succ = 0 := fun z => by
    simp only [hD]
    exact h.sum_smul_formCovDeriv hφ hφ' hψ hψ' hp hn hpf (hwd (z, r))
  have hD1 : ∀ z, formAlong v (formCovDeriv e A w 0 (z, r)) = -formAlong v' (D (z, r)) :=
    fun z => by
      simp only [formAlong_apply, hD0, Fin.sum_univ_three, hv', turnedVector, Fin.reduceAdd]
      module
  have hD2 : ∀ z, formAlong v' (formCovDeriv e A w 0 (z, r)) = formAlong v (D (z, r)) := fun z => by
    have h2 := hDn z
    have h3 := hn.sum_mul_self r
    simp only [formAlong_apply, hD0, Fin.sum_univ_three, hv', turnedVector, Fin.reduceAdd]
      at h2 h3 ⊢
    linear_combination (norm := module)
      h3 • (v 0 • D (z, r) (Fin.succ 0) + v 1 • D (z, r) (Fin.succ 1) +
        v 2 • D (z, r) (Fin.succ 2)) - (n 0 r * v 0 + n 1 r * v 1 + n 2 r * v 2) • h2
  -- the holomorphic function
  have hLd : ∀ v v' ζ, ∃ T : ℂ →L[ℝ] ℝ, HasFDerivAt (fun ζ => Q v v' (w (c ζ, r))) T ζ ∧
      T 1 = ⟪formAlong v (formCovDeriv e A w 0 (c ζ, r)), formAlong v' (w (c ζ, r))⟫ +
        ⟪formAlong v (w (c ζ, r)), formAlong v' (formCovDeriv e A w 0 (c ζ, r))⟫ ∧
      T Complex.I = ⟪formAlong v (D (c ζ, r)), formAlong v' (w (c ζ, r))⟫ +
        ⟪formAlong v (w (c ζ, r)), formAlong v' (D (c ζ, r))⟫ := fun v v' ζ => by
    obtain ⟨T, hT, hT0, hT1⟩ := exists_hasFDerivAt_comp_plane (n := n) (u := u) hn.sum_mul_self
      hn.sum_smul ((hc ζ).mdifferentiableAt (by simp)) (hc0 ζ) (hc1 ζ) r (hQd v v' (c ζ, r))
    refine ⟨T, hT, hT0.trans (hQ ..), hT1.trans ((Finset.sum_congr rfl fun k _ =>
      congrArg (n k r • ·) (hQ v v' k.succ (c ζ, r))).trans ?_)⟩
    simp only [D, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  intro ζ
  obtain ⟨T₁, h1, a1, b1⟩ := hLd v v ζ
  obtain ⟨T₂, h2, a2, b2⟩ := hLd v' v' ζ
  obtain ⟨T₃, h3, a3, b3⟩ := hLd v v' ζ
  have h4 := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp ζ
    ((h1.sub h2).prodMk (h3.const_mul 2).neg)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4.differentiableAt, ?_⟩
  rw [HasFDerivAt.fderiv (f := fun ζ => formSquare (fun i => n i r) v (w (c ζ, r))) h4]
  simp only [hD1, hD2, inner_neg_left, inner_neg_right] at a1 a2 a3
  refine Complex.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply,
      smul_apply, neg_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.equivRealProdCLM_symm_apply_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.equivRealProdCLM_symm_apply_im, one_mul, zero_sub]
    rw [b1, b2, a3, real_inner_comm (formAlong v (w (c ζ, r))) (formAlong v (D (c ζ, r))),
      real_inner_comm (formAlong v' (w (c ζ, r))) (formAlong v' (D (c ζ, r)))]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sub_apply,
      smul_apply, neg_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.equivRealProdCLM_symm_apply_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.equivRealProdCLM_symm_apply_re, one_mul, zero_add]
    rw [a1, a2, b3, real_inner_comm (formAlong v (w (c ζ, r))) (formAlong v' (D (c ζ, r))),
      real_inner_comm (formAlong v' (w (c ζ, r))) (formAlong v (D (c ζ, r)))]
    ring

include h hφ hφ' hψ hψ' hpf in
/-- **The square is constant** if it is periodic and grows slowly. -/
theorem IsNormalFree.formSquare_eq (hA : ∀ k x, (A k x).re = 0)
    (hw : ContMDiff (I.prod J) 𝓘(ℝ, FormSpace) ∞ w)
    (h0 : ∀ x, deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) A w x = 0)
    (hc : ContMDiff 𝓘(ℝ, ℂ) I ∞ c) (hc0 : ∀ ζ, mfderiv 𝓘(ℝ, ℂ) I c ζ (1 : ℂ) = p 0 (c ζ))
    (hc1 : ∀ ζ, mfderiv 𝓘(ℝ, ℂ) I c ζ Complex.I = p 1 (c ζ)) {r : R} {v : Fin 3 → ℝ} {l : ℝ}
    (hl : 0 < l) (hper : ∀ ζ, formSquare (fun i => n i r) v (w (c (ζ + l * Complex.I), r)) =
      formSquare (fun i => n i r) v (w (c ζ, r))) {b K : ℝ} (hb : b < Real.pi / l)
    (hK : ∀ ζ : ℂ, ‖w (c ζ, r)‖ ≤ K * Real.exp (b * |ζ.re|)) (ζ ζ' : ℂ) :
    formSquare (fun i => n i r) v (w (c ζ, r)) = formSquare (fun i => n i r) v (w (c ζ', r)) := by
  refine StateIntegral.eq_of_periodic_of_growth
    (F := fun ζ => formSquare (fun i => n i r) v (w (c ζ, r))) (τ := 2 * max b 0) hl (by positivity)
    ?_ (h.differentiable_formSquare hφ hφ' hψ hψ' hp hn hpf hA hw h0 hc hc0 hc1 r v) hper
    (K := (‖formAlong v‖ + ‖formAlong (turnedVector (fun i => n i r) v)‖) ^ 2 * K ^ 2)
    (fun ζ => (norm_formSquare_le _ _ _).trans ?_) ζ ζ'
  · rw [mul_div_assoc]
    have h1 : 0 < Real.pi / l := by positivity
    linarith [max_lt hb h1]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hK ζ) 2).trans ?_)
      (by positivity)
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg K)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left b 0) (abs_nonneg ζ.re)
    push_cast
    linarith

end FurtherProofs.PropertyP
