/-
A closed surface group bent along a curve: quasi-Fuchsian and not Fuchsian.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Hyperbolic
import Canon.Lemmas.Hyperbolic.FuchsianSurfaceExample
import Canon.Lemmas.Hyperbolic.QuasiFuchsianExamples
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.QuasiFuchsian
import Canon.Hyperbolic.QuasiFuchsian

/-!
# A bent surface group

The Fuchsian group of the closed surface of genus two is bent along the curve that cuts the
surface into two one-holed tori: the generators of one torus are conjugated by a matrix near the
identity that commutes with the matrix of the curve.  A small bending keeps the group a nearly
isometric image of the Fuchsian one, hence quasi-Fuchsian and faithful, and some trace becomes
non-real up to sign, so that the group keeps no circle of the sphere.

## Main results

* `Hyperbolic.BentSurface.im_trace_sq_eq_zero`: a matrix that keeps the real circle has a real
  squared trace.
* `Hyperbolic.BentSurface.exists_isQuasiFuchsian_nonreal`: the bent group.

This file contains examples and lemmas only.
-/

open Filter Topology Matrix Set Hyperbolic
open scoped MatrixGroups OnePoint Matrix.Norms.Frobenius

noncomputable section

namespace Hyperbolic.BentSurface

open QuasiFuchsianExamples SurfaceSubgroups.NearlyFuchsian
open scoped ComplexConjugate

/-- A matrix whose Möbius transformation carries the extended real line to itself has a real
squared trace. -/
theorem im_trace_sq_eq_zero (g : SL(2, ℂ))
    (h : ∀ p ∈ realCircle, moebiusAtInfinity g p ∈ realCircle) :
    ((g 0 0 + g 1 1) ^ 2).im = 0 := by
  have hdiv : ∀ a c : ℂ, c ≠ 0 → (a / c).im = 0 → conj a * c = a * conj c := by
    intro a c hc him
    have h1 : conj (a / c) = a / c := Complex.conj_eq_iff_im.2 him
    rw [map_div₀, div_eq_div_iff (by simpa using hc) hc] at h1
    linear_combination h1
  have hreal : ∀ x : ℝ, conj (g 0 0 * x + g 0 1) * (g 1 0 * x + g 1 1) =
      (g 0 0 * x + g 0 1) * conj (g 1 0 * x + g 1 1) := by
    intro x
    by_cases hd : g 1 0 * x + g 1 1 = 0
    · simp [hd]
    refine hdiv _ _ hd ?_
    have := h ((x : ℂ) : OnePoint ℂ) (coe_mem_realCircle.2 (Complex.ofReal_im x))
    rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite] at this
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at this
    erw [if_neg hd] at this
    exact coe_mem_realCircle.1 this
  have e1 : conj (g 0 0) * g 1 0 = g 0 0 * conj (g 1 0) := by
    by_cases hc : g 1 0 = 0
    · simp [hc]
    refine hdiv _ _ hc ?_
    have := h ∞ ⟨∞, rfl⟩
    rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite] at this
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at this
    erw [if_neg hc] at this
    exact coe_mem_realCircle.1 this
  have e2 : conj (g 0 1) * g 1 1 = g 0 1 * conj (g 1 1) := by simpa using hreal 0
  have e3 : conj (g 0 0) * g 1 1 + conj (g 0 1) * g 1 0 =
      g 0 0 * conj (g 1 1) + g 0 1 * conj (g 1 0) := by
    have := hreal 1
    simp only [Complex.ofReal_one, mul_one, map_add] at this
    linear_combination this - e1 - e2
  have hdet := det_eq_one g
  set ε := g 0 0 * conj (g 1 1) - conj (g 0 1) * g 1 0
  have ha : conj (g 0 0) = ε * g 0 0 := by
    linear_combination -conj (g 0 0) * hdet + g 0 0 * e3 - g 0 1 * e1
  have hd : conj (g 1 1) = ε * g 1 1 := by
    linear_combination -conj (g 1 1) * hdet + g 1 0 * e2
  have hε : conj ε = ε := by
    simp only [ε, map_sub, map_mul, Complex.conj_conj]
    linear_combination e3
  have h1 : conj (g 0 0 + g 1 1) = ε * (g 0 0 + g 1 1) := by
    rw [map_add, ha, hd]
    ring
  have h2 : g 0 0 + g 1 1 = ε * (ε * (g 0 0 + g 1 1)) := by
    have := congrArg conj h1
    rwa [Complex.conj_conj, map_mul, hε, h1] at this
  refine Complex.conj_eq_iff_im.1 ?_
  rw [map_pow, h1]
  linear_combination -(g 0 0 + g 1 1) * h2

/-- The traceless matrices `M` with `tr (X M) = 0` for `X` one of `A`, `B`, `A B` vanish unless
the commutator of `A` and `B` has trace `2`. -/
theorem exists_trace_mul_ne_zero (A B : SL(2, ℝ)) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 2)
    (h0 : M.trace = 0) (hM : M ≠ 0) :
    ((A : Matrix (Fin 2) (Fin 2) ℝ) * M).trace ≠ 0 ∨
      ((B : Matrix (Fin 2) (Fin 2) ℝ) * M).trace ≠ 0 ∨
      (((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * M).trace ≠ 0 := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨hA, hB, hAB⟩ := hcon
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![A 0 0 - A 1 1, A 1 0, A 0 1;
       B 0 0 - B 1 1, B 1 0, B 0 1;
       (A * B) 0 0 - (A * B) 1 1, (A * B) 1 0, (A * B) 0 1]
  have hdA := det_eq_one A
  have hdB := det_eq_one B
  have hdet : T.det = 2 - ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    simp [T, Matrix.det_fin_three, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (2 : ℝ) * (B 0 0 * B 1 1 - B 0 1 * B 1 0) * hdA + (2 : ℝ) * hdB
  rw [Matrix.trace_fin_two] at h0
  have hv : T *ᵥ ![M 0 0, M 0 1, M 1 0] = 0 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hA hB hAB
    ext i
    fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two] at *
    · linear_combination hA - A 1 1 * h0
    · linear_combination hB - B 1 1 * h0
    · linear_combination hAB - (A 1 0 * B 0 1 + A 1 1 * B 1 1) * h0
  have hz := Matrix.eq_zero_of_mulVec_eq_zero
    (by rw [hdet]; exact sub_ne_zero.2 (Ne.symm hC)) hv
  refine hM ?_
  have z0 : M 0 0 = 0 := by simpa using congrFun hz 0
  have z1 : M 0 1 = 0 := by simpa using congrFun hz 1
  have z2 : M 1 0 = 0 := by simpa using congrFun hz 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z0, z1, z2]
  linarith

/-- The bending matrices of a hyperbolic `C`: they commute with `C`, start at `1`, and are the
multiples of `1 + i t N` for the traceless part `N` of `C`. -/
theorem exists_bending (C : SL(2, ℝ)) (hC : 4 < (C 0 0 + C 1 1) ^ 2) :
    ∃ (E : ℝ → SL(2, ℂ)) (s : ℝ → ℝ), Continuous E ∧ E 0 = 1 ∧
      (∀ t, E t * complexify C = complexify C * E t) ∧
      ∀ t, 0 < s t ∧ (E t 0 0 = s t * (1 + Complex.I * t * ((C 0 0 - C 1 1) / 2))) ∧
        E t 0 1 = s t * (Complex.I * t * C 0 1) ∧ E t 1 0 = s t * (Complex.I * t * C 1 0) ∧
        E t 1 1 = s t * (1 - Complex.I * t * ((C 0 0 - C 1 1) / 2)) := by
  set δ := (C 0 0 + C 1 1) ^ 2 / 4 - 1 with hδ
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 * δ := fun t => by
    nlinarith [mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ δ by rw [hδ]; linarith)]
  let s : ℝ → ℝ := fun t => (Real.sqrt (1 + t ^ 2 * δ))⁻¹
  have hs2 : ∀ t, s t ^ 2 * (1 + t ^ 2 * δ) = 1 := fun t => by
    simp only [s]
    rw [inv_pow, Real.sq_sqrt (hpos t).le, inv_mul_cancel₀ (hpos t).ne']
  let E : ℝ → SL(2, ℂ) := fun t =>
    ⟨!![s t * (1 + Complex.I * t * ((C 0 0 - C 1 1) / 2)), s t * (Complex.I * t * C 0 1);
        s t * (Complex.I * t * C 1 0), s t * (1 - Complex.I * t * ((C 0 0 - C 1 1) / 2))], by
      rw [Matrix.det_fin_two_of]
      have hd := congrArg (fun x : ℝ => (x : ℂ)) (det_eq_one C)
      have h2 := congrArg (fun x : ℝ => (x : ℂ)) (hs2 t)
      simp only [hδ] at h2
      push_cast at hd h2
      linear_combination h2 - (s t : ℂ) ^ 2 * t ^ 2 * hd +
        (-(((C 0 0 : ℂ) - C 1 1) / 2) ^ 2 - C 0 1 * C 1 0) * (s t : ℂ) ^ 2 * t ^ 2 *
          Complex.I_sq⟩
  have hs : Continuous s := (continuous_const.add ((continuous_id.pow 2).mul
    continuous_const)).sqrt.inv₀ fun t => (Real.sqrt_pos.2 (hpos t)).ne'
  refine ⟨E, s, ?_, ?_, fun t => ?_, fun t => ⟨inv_pos.2 (Real.sqrt_pos.2 (hpos t)), ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, s]
  · have hE : ((E t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![s t * (1 + Complex.I * t * ((C 0 0 - C 1 1) / 2)), s t * (Complex.I * t * C 0 1);
          s t * (Complex.I * t * C 1 0), s t * (1 - Complex.I * t * ((C 0 0 - C 1 1) / 2))] := rfl
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hE]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A discrete group of real matrices has only finitely many elements of bounded size. -/
theorem finite_setOf_size_le (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (B : ℝ) :
    {k ∈ (Γ : Set SL(2, ℝ)) | size k ≤ B}.Finite := by
  have hcl : IsClosedEmbedding (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    (isClosed_eq (continuous_id.matrix_det) continuous_const).isClosedEmbedding_subtypeVal
  have hK : IsCompact {k : SL(2, ℝ) | size k ≤ B} := by
    have e : {k : SL(2, ℝ) | size k ≤ B} = Subtype.val ⁻¹'
        Metric.closedBall (0 : Matrix (Fin 2) (Fin 2) ℝ) B :=
      Set.ext fun _ => mem_closedBall_zero_iff.symm
    rw [e]
    exact hcl.isCompact_preimage (isCompact_closedBall _ _)
  have hd : IsDiscrete (Γ : Set SL(2, ℝ)) := ⟨inferInstance⟩
  exact (hK.inter_left Subgroup.isClosed_of_discrete).finite (hd.mono inter_subset_left)

/-- **Nearly Fuchsian images are quasi-Fuchsian.**  Let a discrete group `Γ` of real matrices have
every frame within size `D`, and let `ρ` respect its products up to sign and move its finitely many
matrices of size at most `10 D ^ 2` little.  The group of the matrices `ρ k` is quasi-Fuchsian and
only `±1` in `Γ` acts trivially. -/
theorem isQuasiFuchsian_of_signNear (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] {D : ℝ}
    (hcov : ∀ e : SL(2, ℝ), ∃ k ∈ Γ, size (k⁻¹ * e) ≤ D) {ρ : SL(2, ℝ) → SL(2, ℂ)}
    (hmul : ∀ a ∈ Γ, ∀ b ∈ Γ, moebius (ρ (a⁻¹ * b)) = (moebius (ρ a))⁻¹ * moebius (ρ b))
    (hnear : ∀ k ∈ Γ, size k ≤ D * 10 * D →
      SignNear (ρ k) (complexify k) ((1 / 1000) / D ^ 2))
    (H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hH : (H : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) =
      (fun k => moebius (ρ k)) '' (Γ : Set SL(2, ℝ))) :
    IsQuasiFuchsian H ∧ ∀ k ∈ Γ, moebius (ρ k) = 1 → k = 1 ∨ k = -1 := by
  choose kf hkf hkD using hcov
  have hD1 : 1 ≤ D := (one_le_size _).trans (hkD 1)
  let Φ : SL(2, ℝ) → SL(2, ℂ) := fun e => ρ (kf e) * complexify ((kf e)⁻¹ * e)
  have hkey : ∀ e e' : SL(2, ℝ), ∀ (k' : SL(2, ℝ)) (U : SL(2, ℂ)), k' ∈ Γ →
      size k' ≤ D * 10 * D → moebius U = moebius (ρ k') →
      SignNear ((complexify ((kf e)⁻¹ * e))⁻¹ * U * complexify ((kf e')⁻¹ * e'))
        (complexify (((kf e)⁻¹ * e)⁻¹ * k' * ((kf e')⁻¹ * e'))) (1 / 1000) := by
    intro e e' k' U hk' hs hU
    have h1 : SignNear U (complexify k') ((1 / 1000) / D ^ 2) := by
      rcases eq_or_eq_neg hU with rfl | rfl
      · exact hnear k' hk' hs
      · exact (hnear k' hk' hs).neg_left
    rw [map_mul complexify (((kf e)⁻¹ * e)⁻¹ * k'), map_mul complexify ((kf e)⁻¹ * e)⁻¹, map_inv]
    refine ((h1.mul_left _).mul_right _).mono ?_
    rw [size_inv, size_complexify, size_complexify]
    calc size ((kf e)⁻¹ * e) * ((1 / 1000) / D ^ 2) * size ((kf e')⁻¹ * e')
        ≤ D * ((1 / 1000) / D ^ 2) * D := mul_le_mul
          (mul_le_mul_of_nonneg_right (hkD e) (by positivity)) (hkD e') (size_nonneg _)
          (by positivity)
      _ = 1 / 1000 := by field_simp
  have hΦ : IsNearlyFrameMap Φ (1 / 1000) := by
    intro m n hmn
    have hkeq : (kf m)⁻¹ * kf n = ((kf m)⁻¹ * m) * (m⁻¹ * n) * ((kf n)⁻¹ * n)⁻¹ := by group
    have hs : size ((kf m)⁻¹ * kf n) ≤ D * 10 * D := by
      rw [hkeq]
      refine (size_mul_le _ _).trans (mul_le_mul ((size_mul_le _ _).trans (mul_le_mul (hkD m) hmn
        (size_nonneg _) (by linarith))) (by rw [size_inv]; exact hkD n) (size_nonneg _)
        (by positivity))
    have := hkey m n _ ((ρ (kf m))⁻¹ * ρ (kf n)) (Γ.mul_mem (Γ.inv_mem (hkf m)) (hkf n)) hs
      (by rw [map_mul, map_inv, hmul _ (hkf m) _ (hkf n)])
    rw [show ((kf m)⁻¹ * m)⁻¹ * ((kf m)⁻¹ * kf n) * ((kf n)⁻¹ * n) = m⁻¹ * n by group] at this
    rwa [show (Φ m)⁻¹ * Φ n = (complexify ((kf m)⁻¹ * m))⁻¹ * ((ρ (kf m))⁻¹ * ρ (kf n)) *
      complexify ((kf n)⁻¹ * n) by simp [Φ, mul_assoc]]
  have hρ : ∀ k ∈ (Γ : Set SL(2, ℝ)), ∀ n,
      SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 (1 / 1000) := by
    intro k hk n
    set a := kf (k * n)
    have hkeq : a⁻¹ * k * kf n = (a⁻¹ * (k * n)) * ((kf n)⁻¹ * n)⁻¹ := by group
    have hmem : a⁻¹ * k ∈ Γ := Γ.mul_mem (Γ.inv_mem (hkf _)) hk
    have hs : size (a⁻¹ * k * kf n) ≤ D * 10 * D := by
      rw [hkeq]
      refine (size_mul_le _ _).trans ?_
      rw [size_inv]
      nlinarith [mul_le_mul (hkD (k * n)) (hkD n) (size_nonneg _) (by linarith : (0 : ℝ) ≤ D)]
    have h3 : moebius (ρ (a⁻¹ * k * kf n)) = moebius ((ρ a)⁻¹ * ρ k * ρ (kf n)) := by
      rw [show a⁻¹ * k * kf n = (k⁻¹ * a)⁻¹ * kf n by group,
        hmul _ (Γ.mul_mem (Γ.inv_mem hk) (hkf _)) _ (hkf n), hmul _ hk _ (hkf _)]
      simp [mul_assoc, a]
    have := hkey (k * n) n _ _ (Γ.mul_mem hmem (hkf n)) hs h3.symm
    rw [show ((kf (k * n))⁻¹ * (k * n))⁻¹ * (a⁻¹ * k * kf n) * ((kf n)⁻¹ * n) = 1 by
      simp only [a]; group, map_one] at this
    rwa [show (Φ (k * n))⁻¹ * ρ k * Φ n = (complexify ((kf (k * n))⁻¹ * (k * n)))⁻¹ *
      ((ρ a)⁻¹ * ρ k * ρ (kf n)) * complexify ((kf n)⁻¹ * n) by simp [Φ, a, mul_assoc]]
  exact ⟨isQuasiFuchsian hΦ le_rfl hρ (finite_setOf_size_le Γ) ⟨D, fun m => ⟨kf m, hkf m, hkD m⟩⟩
    H hH, fun k hk h => eq_one_or_neg_one hΦ le_rfl hρ hk h⟩

/-- The trace of the product with a bent matrix. -/
theorem trace_mul_bent (X Y C : SL(2, ℝ)) :
    ∃ κ : ℝ, ∀ (E : SL(2, ℂ)) (s t : ℝ),
      E 0 0 = s * (1 + Complex.I * t * ((C 0 0 - C 1 1) / 2)) →
      E 0 1 = s * (Complex.I * t * C 0 1) → E 1 0 = s * (Complex.I * t * C 1 0) →
      E 1 1 = s * (1 - Complex.I * t * ((C 0 0 - C 1 1) / 2)) →
      (complexify X * (E * complexify Y * E⁻¹)) 0 0 +
        (complexify X * (E * complexify Y * E⁻¹)) 1 1 =
      (s : ℂ) ^ 2 * (((X * Y) 0 0 + (X * Y) 1 1 + t ^ 2 * κ : ℝ) + Complex.I *
        (t * ((X : Matrix (Fin 2) (Fin 2) ℝ) * ((C : Matrix (Fin 2) (Fin 2) ℝ) * Y -
          Y * C)).trace : ℝ)) := by
  let n : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(C 0 0 - C 1 1) / 2, C 0 1; C 1 0, (C 1 1 - C 0 0) / 2]
  refine ⟨((X : Matrix (Fin 2) (Fin 2) ℝ) * n * Y * n).trace,
    fun E s t E00 E01 E10 E11 => ?_⟩
  simp [n, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, E00, E01, E10, E11]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- An injective image of the group of the closed surface of genus two is a surface group. -/
theorem isSurfaceGroup_range {G : Type} [Group G]
    (f : PresentedGroup {Surface.surfaceRelator 2} →* G) (hf : Function.Injective f) :
    IsSurfaceGroup f.range := by
  let e : PresentedGroup {Surface.surfaceRelator 2} ≃* SurfaceGroup 2 :=
    QuotientGroup.congr _ _ (MulEquiv.refl _) (by
      simp [Surface.surfaceRelator, SurfaceGroup.relator, commutatorElement_def])
  exact ⟨2, le_rfl, ⟨(MonoidHom.ofInjective hf).symm.trans e⟩⟩

/-- The relator of genus two, evaluated. -/
theorem lift_surfaceRelator {G : Type*} [Group G] (f : Fin 2 ⊕ Fin 2 → G) :
    FreeGroup.lift f (Surface.surfaceRelator 2) =
      (f (.inl 0) * f (.inr 0) * (f (.inl 0))⁻¹ * (f (.inr 0))⁻¹) *
        (f (.inl 1) * f (.inr 1) * (f (.inl 1))⁻¹ * (f (.inr 1))⁻¹) := by
  simp [Surface.surfaceRelator, List.ofFn_succ]

/-- The word of the curve along which the surface of genus two is bent. -/
def curveWord : FreeGroup (Fin 2 ⊕ Fin 2) :=
  FreeGroup.of (.inl 0) * FreeGroup.of (.inr 0) * (FreeGroup.of (.inl 0))⁻¹ *
    (FreeGroup.of (.inr 0))⁻¹

/-- In the group of the surface of genus two the curve of the bending is non-trivial and does not
commute with the first generator of the far handle, and that generator is no product of the
generators of the near handle. -/
theorem surfaceGroup_two_ne :
    PresentedGroup.mk {Surface.surfaceRelator 2} curveWord ≠ 1 ∧
      ¬ Commute (PresentedGroup.mk {Surface.surfaceRelator 2} curveWord)
        (PresentedGroup.mk {Surface.surfaceRelator 2} (FreeGroup.of (.inl 1))) ∧
      ∀ x : FreeGroup (Fin 2 ⊕ Fin 2), x = FreeGroup.of (.inl 0) ∨ x = FreeGroup.of (.inr 0) ∨
          x = FreeGroup.of (.inl 0) * FreeGroup.of (.inr 0) →
        PresentedGroup.mk {Surface.surfaceRelator 2} (x * FreeGroup.of (.inl 1)) ≠ 1 := by
  let q : Fin 2 ⊕ Fin 2 → Equiv.Perm (Fin 3) :=
    Sum.elim ![Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1]
      ![Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2]
  let qh : PresentedGroup {Surface.surfaceRelator 2} →* Equiv.Perm (Fin 3) :=
    PresentedGroup.toGroup (f := q) (by rintro r rfl; rw [lift_surfaceRelator]; decide)
  let p : Fin 2 ⊕ Fin 2 → Multiplicative (ZMod 2) :=
    Sum.elim ![1, Multiplicative.ofAdd 1] ![1, 1]
  let ph : PresentedGroup {Surface.surfaceRelator 2} →* Multiplicative (ZMod 2) :=
    PresentedGroup.toGroup (f := p) (by rintro r rfl; rw [lift_surfaceRelator]; decide)
  have hqh : ∀ w, qh (PresentedGroup.mk _ w) = FreeGroup.lift q w := fun w => rfl
  have hph : ∀ w, ph (PresentedGroup.mk _ w) = FreeGroup.lift p w := fun w => rfl
  refine ⟨fun h => ?_, fun h => ?_, fun x hx h => ?_⟩
  · have := congrArg qh h
    rw [hqh, map_one] at this
    simp only [curveWord, map_mul, map_inv, FreeGroup.lift_apply_of] at this
    revert this
    decide
  · have := (h.map qh).eq
    rw [hqh, hqh] at this
    simp only [curveWord, map_mul, map_inv, FreeGroup.lift_apply_of] at this
    revert this
    decide
  · have := congrArg ph h
    rw [hph, map_one] at this
    rcases hx with rfl | rfl | rfl <;> simp [p] at this

/-- A continuous family of matrices that starts at `±k` is eventually near `k` up to sign. -/
theorem eventually_signNear {F : ℝ → SL(2, ℂ)} (hF : Continuous F) {k : SL(2, ℂ)}
    (h0 : F 0 = k ∨ F 0 = -k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SignNear (F t) k δ := by
  have h : Tendsto (fun t => ((F t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) (𝓝 0)
      (𝓝 ((F 0 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (continuous_subtype_val.comp hF).tendsto 0
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 h).eventually_lt_const hδ] with t ht
  have h1 : SignNear (F t) (F 0) δ := Or.inl ht.le
  rcases h0 with e | e <;> rw [e] at h1
  · exact h1
  · simpa using h1.neg_right

/-- The matrices of the generators after a bending by `e`. -/
def bent (L : Fin 2 ⊕ Fin 2 → SL(2, ℝ)) (e : SL(2, ℂ)) : Fin 2 ⊕ Fin 2 → SL(2, ℂ) :=
  Sum.elim ![complexify (L (.inl 0)), e * complexify (L (.inl 1)) * e⁻¹]
    ![complexify (L (.inr 0)), e * complexify (L (.inr 1)) * e⁻¹]

/-- If the generators give a relation up to sign and `e` commutes with the curve, the bent
generators give a representation of the surface group. -/
theorem exists_bent_hom (L : Fin 2 ⊕ Fin 2 → SL(2, ℝ))
    (hL : FreeGroup.lift L (Surface.surfaceRelator 2) = 1 ∨
      FreeGroup.lift L (Surface.surfaceRelator 2) = -1) {e : SL(2, ℂ)}
    (he : e * complexify (FreeGroup.lift L curveWord) =
      complexify (FreeGroup.lift L curveWord) * e) :
    ∃ f : PresentedGroup {Surface.surfaceRelator 2} →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      ∀ w, f (PresentedGroup.mk _ w) = moebius (FreeGroup.lift (bent L e) w) := by
  have hext : ∀ w, FreeGroup.lift (fun i => moebius (bent L e i)) w =
      moebius (FreeGroup.lift (bent L e) w) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f := FreeGroup.lift fun i => moebius (bent L e i))
      (g := moebius.comp (FreeGroup.lift (bent L e))) fun i => by simp) w
  set C := FreeGroup.lift L curveWord with hC
  set D := FreeGroup.lift L (FreeGroup.of (.inl 1) * FreeGroup.of (.inr 1) *
    (FreeGroup.of (.inl 1))⁻¹ * (FreeGroup.of (.inr 1))⁻¹) with hD
  have hval : FreeGroup.lift (bent L e) (Surface.surfaceRelator 2) =
      e * complexify (FreeGroup.lift L (Surface.surfaceRelator 2)) * e⁻¹ := by
    have h1 : FreeGroup.lift (bent L e) (Surface.surfaceRelator 2) =
        complexify C * (e * complexify D * e⁻¹) := by
      simp [lift_surfaceRelator, bent, hC, hD, curveWord, mul_assoc]
    have h2 : FreeGroup.lift L (Surface.surfaceRelator 2) = C * D := by
      simp [lift_surfaceRelator, hC, hD, curveWord]
    rw [h1, h2, map_mul]
    simp only [← mul_assoc]
    rw [he]
  refine ⟨PresentedGroup.toGroup (f := fun i => moebius (bent L e i)) ?_, hext⟩
  rintro r rfl
  rw [hext, hval]
  rcases hL with h | h <;> rw [h]
  · simp
  · rw [complexify_neg, map_one]
    refine (moebius_eq_one_iff _).2 (Or.inr ?_)
    simp

/-- **A bent surface group.**  Some quasi-Fuchsian group is the group of the closed surface of
genus two and has an element whose squared trace is not real. -/
theorem exists_isQuasiFuchsian_nonreal :
    ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace), IsQuasiFuchsian H ∧
      IsSurfaceGroup H ∧ ∃ A : SL(2, ℂ), moebius A ∈ H ∧ ((A 0 0 + A 1 1) ^ 2).im ≠ 0 := by
  obtain ⟨ρ₀, hinj, hdisc, C₀, hC₀, hcov⟩ := FuchsianSurface.exists_cocompact_rep (g := 2) le_rfl
  obtain ⟨hc1, hca, hxa⟩ := surfaceGroup_two_ne
  let P := PresentedGroup {Surface.surfaceRelator 2}
  let mk := PresentedGroup.mk {Surface.surfaceRelator 2}
  set Γ := ρ₀.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) with hΓ
  have : DiscreteTopology Γ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk ρ₀.range
  -- lifts of the generators
  choose L hL using fun i : Fin 2 ⊕ Fin 2 =>
    QuotientGroup.mk_surjective (ρ₀ (PresentedGroup.of i))
  let F : FreeGroup (Fin 2 ⊕ Fin 2) →* SL(2, ℝ) := FreeGroup.lift L
  have hF : ∀ w, (F w : PSL(2, ℝ)) = ρ₀ (mk w) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f := (QuotientGroup.mk' _).comp F)
      (g := ρ₀.comp mk) fun i => by simpa [F, mk, PresentedGroup.of] using hL i) w
  have hsign : ∀ {w : FreeGroup (Fin 2 ⊕ Fin 2)} {k : SL(2, ℝ)},
      ρ₀ (mk w) = (k : PSL(2, ℝ)) → F w = k ∨ F w = -k := fun {w k} h => by
    rcases GarsideBaxter.HigherTeichmuller.eq_or_eq_neg_of_coe_eq ((hF w).trans h) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (neg_eq_iff_eq_neg.1 e.symm)
  -- the curve and the bending
  have htr : ∀ {γ : P}, γ ≠ 1 → ∀ {M : SL(2, ℝ)}, (M : PSL(2, ℝ)) = ρ₀ γ →
      2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := fun {γ} hγ _ hM =>
    GarsideBaxter.HigherTeichmuller.two_lt_abs_trace ⟨hinj, hdisc⟩ hC₀ (fun e => by
      obtain ⟨δ, M, c, hc, hM, rfl⟩ := hcov e
      exact ⟨δ, M, hM, by rwa [inv_mul_cancel_left]⟩) (fun δ h => by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact Surface.eq_one_of_pow_eq_one_surfaceRelator le_rfl hn.ne' hpow) hγ hM
  set C := F curveWord
  have hC : 2 < |(C : Matrix (Fin 2) (Fin 2) ℝ).trace| := htr hc1 (hF _)
  obtain ⟨E, s, hEc, hE0, hEC, hEs⟩ := exists_bending C (by
    rw [Matrix.trace_fin_two] at hC
    nlinarith [sq_abs (C 0 0 + C 1 1)])
  choose f hf using fun t => exists_bent_hom L
    (hsign (w := Surface.surfaceRelator 2) (k := 1) (by
      rw [show mk (Surface.surfaceRelator 2) = 1 from
        PresentedGroup.one_of_mem (Set.mem_singleton _), map_one, QuotientGroup.mk_one])) (hEC t)
  have hcont : ∀ w, Continuous fun t => FreeGroup.lift (bent L (E t)) w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of i =>
      simp only [FreeGroup.lift_apply_of]
      rcases i with i | i <;> fin_cases i <;> simp [bent] <;> fun_prop
    | inv_of i ih => simp only [map_inv]; exact ih.inv
    | mul x y hx hy => simp only [map_mul]; exact hx.mul hy
  have hbent0 : ∀ w, FreeGroup.lift (bent L (E 0)) w = complexify (F w) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f := FreeGroup.lift (bent L (E 0)))
      (g := complexify.comp F) fun i => by
        rcases i with i | i <;> fin_cases i <;> simp [bent, F, hE0]) w
  -- a word for each matrix of the Fuchsian group
  have hword : ∀ k : SL(2, ℝ), ∃ w, k ∈ Γ → ρ₀ (mk w) = (k : PSL(2, ℝ)) := fun k => by
    by_cases hk : k ∈ Γ
    · obtain ⟨γ, hγ⟩ := hk
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      exact ⟨w, fun _ => hγ⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose W hW using hword
  let rho : ℝ → SL(2, ℝ) → SL(2, ℂ) := fun t k => FreeGroup.lift (bent L (E t)) (W k)
  have hrho : ∀ t, ∀ k ∈ Γ, ∀ γ : P, ρ₀ γ = (k : PSL(2, ℝ)) → moebius (rho t k) = f t γ := by
    intro t k hk γ hγ
    rw [← hinj ((hW k hk).trans hγ.symm), hf]
  obtain ⟨D, hD⟩ := hC₀.exists_bound_of_continuousOn (f := fun c : SL(2, ℝ) => size c)
    (continuous_subtype_val.norm).continuousOn
  have hframe : ∀ e : SL(2, ℝ), ∃ k ∈ Γ, size (k⁻¹ * e) ≤ D := fun e => by
    obtain ⟨γ, M, c', hc', hM, rfl⟩ := hcov e
    exact ⟨M, ⟨γ, hM.symm⟩, by
      rw [inv_mul_cancel_left]
      exact (le_abs_self _).trans (hD _ hc')⟩
  have hD1 : 1 ≤ D := let ⟨_, _, h⟩ := hframe 1; (one_le_size _).trans h
  -- a small bending is near the Fuchsian group on the finitely many matrices that matter
  set δ := (1 / 1000 : ℝ) / D ^ 2
  have hδ0 : 0 < δ := by positivity
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k ∈ {k ∈ (Γ : Set SL(2, ℝ)) | size k ≤ D * 10 * D},
      SignNear (rho t k) (complexify k) δ := by
    exact (finite_setOf_size_le Γ _).eventually_all.2 fun k hk =>
      eventually_signNear (hcont (W k))
        ((hsign (hW k hk.1)).imp (fun h => by rw [hbent0, h])
          (fun h => by rw [hbent0, h, complexify_neg])) hδ0
  -- the element with non-real trace
  set Y := L (.inl 1)
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := (C : Matrix (Fin 2) (Fin 2) ℝ) * Y - Y * C with hM₀
  have hM₀0 : M₀ ≠ 0 := fun h => hca (hinj (by
    have hCY : C * Y = Y * C := Subtype.ext (sub_eq_zero.1 h)
    have eY : (Y : PSL(2, ℝ)) = ρ₀ (mk (FreeGroup.of (.inl 1))) := hL (.inl 1)
    rw [map_mul, map_mul, ← eY, ← hF curveWord, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      hCY]))
  obtain ⟨x, hx0, hxF, hxa'⟩ : ∃ x : FreeGroup (Fin 2 ⊕ Fin 2),
      ((F x : Matrix (Fin 2) (Fin 2) ℝ) * M₀).trace ≠ 0 ∧
      (∀ t, FreeGroup.lift (bent L (E t)) x = complexify (F x)) ∧
      mk (x * FreeGroup.of (.inl 1)) ≠ 1 := by
    have hne : ((L (.inl 0) * L (.inr 0) * (L (.inl 0))⁻¹ * (L (.inr 0))⁻¹ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace ≠ 2 := fun h => by
      have : (C : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simpa [C, F, curveWord] using h
      rw [this] at hC
      norm_num at hC
    rcases exists_trace_mul_ne_zero _ _ hne (by rw [hM₀, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self]) hM₀0 with h | h | h
    · exact ⟨FreeGroup.of (.inl 0), by simpa [F] using h, fun t => by simp [bent, F],
        hxa _ (Or.inl rfl)⟩
    · exact ⟨FreeGroup.of (.inr 0), by simpa [F] using h, fun t => by simp [bent, F],
        hxa _ (Or.inr (Or.inl rfl))⟩
    · exact ⟨FreeGroup.of (.inl 0) * FreeGroup.of (.inr 0), by simpa [F] using h,
        fun t => by simp [bent, F], hxa _ (Or.inr (Or.inr rfl))⟩
  set X := F x
  have hXY : (X * Y) 0 0 + (X * Y) 1 1 ≠ 0 := fun h => by
    have := htr hxa' (M := X * Y) (by rw [← hF, map_mul]; simp [X, Y, F])
    rw [Matrix.trace_fin_two, h] at this
    norm_num at this
  obtain ⟨κ, hκ⟩ := trace_mul_bent X Y C
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (∀ k ∈ {k ∈ (Γ : Set SL(2, ℝ)) | size k ≤ D * 10 * D},
      SignNear (rho t k) (complexify k) δ) ∧ (X * Y) 0 0 + (X * Y) 1 1 + t ^ 2 * κ ≠ 0 ∧ t ≠ 0 := by
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), (X * Y) 0 0 + (X * Y) 1 1 + t ^ 2 * κ ≠ 0 := by
      refine (Continuous.tendsto ?_ (0 : ℝ)).eventually_ne (by simpa using hXY)
      fun_prop
    filter_upwards [(hnear.and hne).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht ht0 using ⟨ht.1, ht.2, ht0⟩
  obtain ⟨t, hk, hr, ht0⟩ := hev.exists
  have hset : ((f t).range : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) =
      (fun k => moebius (rho t k)) '' (Γ : Set SL(2, ℝ)) := by
    ext y
    constructor
    · rintro ⟨γ, rfl⟩
      obtain ⟨K, hK⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
      exact ⟨K, ⟨γ, hK.symm⟩, hrho t K ⟨γ, hK.symm⟩ γ hK.symm⟩
    · rintro ⟨k, hk', rfl⟩
      exact ⟨_, (hrho t k hk' _ (hW k hk')).symm⟩
  obtain ⟨hqf, hker⟩ := isQuasiFuchsian_of_signNear Γ hframe (ρ := rho t) (fun a ha b hb => by
    rw [hrho t a ha _ (hW a ha), hrho t b hb _ (hW b hb),
      hrho t _ (Γ.mul_mem (Γ.inv_mem ha) hb) ((mk (W a))⁻¹ * mk (W b)) (by
        rw [map_mul, map_inv, hW a ha, hW b hb]; rfl), map_mul, map_inv])
    (fun k h1 h2 => hk k ⟨h1, h2⟩) (f t).range hset
  have hinjt : Function.Injective (f t) := (injective_iff_map_eq_one _).2 fun γ hγ => by
    obtain ⟨K, hK⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
    have hKΓ : K ∈ Γ := ⟨γ, hK.symm⟩
    exact GarsideBaxter.HigherTeichmuller.eq_one_of_lift_one ⟨hinj, hdisc⟩ hK
      (hker K hKΓ ((hrho t K hKΓ γ hK.symm).trans hγ))
  refine ⟨(f t).range, hqf, isSurfaceGroup_range (f t) hinjt,
    FreeGroup.lift (bent L (E t)) (x * FreeGroup.of (.inl 1)), ?_, ?_⟩
  · rw [← hf t]
    exact MonoidHom.mem_range.2 ⟨_, rfl⟩
  -- its trace
  obtain ⟨hs, E00, E01, E10, E11⟩ := hEs t
  rw [map_mul, hxF, show FreeGroup.lift (bent L (E t)) (FreeGroup.of (.inl 1)) =
      E t * complexify Y * (E t)⁻¹ by simp [bent, Y], hκ (E t) (s t) t E00 E01 E10 E11, mul_pow]
  set τ := (X * Y) 0 0 + (X * Y) 1 1 + t ^ 2 * κ
  set μ := t * ((X : Matrix (Fin 2) (Fin 2) ℝ) * M₀).trace
  have hμ : μ ≠ 0 := mul_ne_zero ht0 hx0
  have : (((s t : ℂ) ^ 2) ^ 2 * ((τ : ℂ) + Complex.I * μ) ^ 2).im =
      (s t ^ 2) ^ 2 * (2 * τ * μ) := by
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [this]
  positivity

end Hyperbolic.BentSurface

end
