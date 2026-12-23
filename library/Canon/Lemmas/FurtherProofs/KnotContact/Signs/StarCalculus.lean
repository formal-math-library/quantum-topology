/-
Stars of linear problems: bounds, equations and images.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# Calculus of stars

The conditions on a star get weaker with its bounds.  The boundary condition of a star that is near
its centre is totally real, its equations are sums of linear functions of values, and the images of
its added unknowns vanish far out.

## Main results

* `KnotContact.DiscProblem.IsStar.mono`, `KnotContact.DiscProblem.IsStar.totallyReal`
* `KnotContact.DiscProblem.IsStar.form_mem`, `KnotContact.DiscProblem.IsStar.exists_image_far`

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {X : Finset ℂ} {Λ Λ' η η' A : ℝ}

theorem IsClose.mono {O O' : Set ℂ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B B' : ℂ → Vec →L[ℝ] Vec} (h : IsClose X O η F F' B B') (hO : O' ⊆ O) (hη : η ≤ η') :
    IsClose X O' η' F F' B B' :=
  ⟨fun s hs => (h.frame s ⟨hO hs.1, hs.2⟩).trans hη,
    fun s hs => (h.deriv s ⟨hO hs.1, hs.2⟩).trans hη,
    fun z hz => (h.potential z ⟨⟨hO hz.1.1, hz.1.2⟩, hz.2⟩).trans hη⟩

theorem IsClose.union {O O' : Set ℂ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B B' : ℂ → Vec →L[ℝ] Vec} (h : IsClose X O η F F' B B') (h' : IsClose X O' η F F' B B') :
    IsClose X (O ∪ O') η F F' B B' :=
  ⟨fun s hs => hs.1.elim (fun h1 => h.frame s ⟨h1, hs.2⟩) fun h1 => h'.frame s ⟨h1, hs.2⟩,
    fun s hs => hs.1.elim (fun h1 => h.deriv s ⟨h1, hs.2⟩) fun h1 => h'.deriv s ⟨h1, hs.2⟩,
    fun z hz => hz.1.1.elim (fun h1 => h.potential z ⟨⟨h1, hz.1.2⟩, hz.2⟩) fun h1 =>
      h'.potential z ⟨⟨h1, hz.1.2⟩, hz.2⟩⟩

/-- A frame near one that is uniformly totally real is totally real. -/
private theorem linearIndependent_of_near {f g : (Fin 3 → ℝ) →L[ℝ] Vec} (hA : 0 ≤ A)
    (hf : ∀ a b, ‖a‖ ≤ A * ‖f a + Complex.I • f b‖) (hg : ‖g - f‖ ≤ η) (hη : 4 * A * η < 1) :
    LinearIndependent ℂ fun i => g (Pi.single i 1) := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  set a : Fin 3 → ℝ := fun i => (c i).re
  set b : Fin 3 → ℝ := fun i => (c i).im
  have h0 : g a + Complex.I • g b = 0 := by
    rw [← hc]
    have hsum (a : Fin 3 → ℝ) : g a = ∑ i, (a i : ℂ) • g (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' a]
      simp only [map_sum, map_smul, Complex.coe_smul]
    rw [hsum a, hsum b, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← add_smul, mul_comm, Complex.re_add_im]
  have h1 : ‖f a + Complex.I • f b‖ ≤ η * (‖a‖ + ‖b‖) := by
    have h2 : f a + Complex.I • f b = -((g - f) a + Complex.I • (g - f) b) := by
      rw [← zero_sub, ← h0]
      simp only [sub_apply, smul_sub]
      abel
    rw [h2, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul, mul_add]
    exact add_le_add ((g - f).le_of_opNorm_le hg a) ((g - f).le_of_opNorm_le hg b)
  have h2 : ‖b‖ ≤ A * ‖f a + Complex.I • f b‖ := by
    refine (hf b (-a)).trans_eq ?_
    have h3 : f b + Complex.I • f (-a) = -Complex.I • (f a + Complex.I • f b) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, map_neg, smul_neg,
        neg_smul, add_comm]
    rw [h3, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h3 := hf a b
  have h4 := mul_le_mul_of_nonneg_left h1 hA
  have h5 : ‖a‖ + ‖b‖ ≤ 0 := by
    nlinarith [norm_nonneg a, norm_nonneg b]
  have ha : a = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg b])
  have hb : b = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg a])
  exact Complex.ext (congrFun ha i) (congrFun hb i)

namespace DiscProblem.IsStar

variable {P : DiscProblem} {top : EndOperator} {C : Fin P.arity → EndOperator} {n : ℕ}
  {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem} {y lam ρ : Fin P.arity → ℝ}
  {R : EndProblem} {eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns}
  {eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations}

theorem radius_pos (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (i : Fin P.arity) : 0 < ρ i :=
  (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg (h.lam_pos i) (abs_nonneg _))).trans_le
    (h.inner i)

/-- Stars with weaker bounds. -/
theorem mono (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hΛ : Λ' ≤ Λ) (hη : η ≤ η') :
    P.IsStar X Q Z y lam ρ Λ' η' R eU eQ where
  lam_pos := h.lam_pos
  inner i := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ)
    (add_nonneg (h.lam_pos i).le (abs_nonneg _))).trans (h.inner i)
  outer i := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) (h.radius_pos i).le).trans
    (h.outer i)
  isClose := h.isClose.mono (fun _ hz i => (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (neg_le_neg hΛ)) (h.radius_pos i).le).trans_lt (hz i)) hη
  frame_eq i s hs := h.frame_eq i s (hs.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) (h.radius_pos i).le))
  potential_eq i z hz hzs := h.potential_eq i z hz (hzs.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) (h.radius_pos i).le))
  norm_image_sub_le j z := (h.norm_image_sub_le j z).trans hη
  image_eq_zero := h.image_eq_zero
  image_eq := h.image_eq
  form_eq := h.form_eq
  form_eq_piece := h.form_eq_piece

/-- The boundary condition of a star is totally real. -/
theorem totallyReal (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hX : P.IsMarkedBy X)
    (hP : IsTameFrame X A P.frame) (hη : 4 * A * η < 1) (hΛ : 0 ≤ Λ)
    (hZ : ∀ i s, LinearIndependent ℂ fun j => (Z i).frame s (Pi.single j 1)) (s : ℝ) :
    LinearIndependent ℂ fun j => R.frame s (Pi.single j 1) := by
  by_cases hs : ∃ i, |s - P.puncture i| ≤ Real.exp Λ * ρ i
  · obtain ⟨i, hi⟩ := hs
    rw [h.frame_eq i s hi]
    exact hZ i _
  · push Not at hs
    have hsX : (s : ℂ) ∉ X := fun hsX => by
      obtain ⟨i, rfl⟩ := (hX.2 s).1 hsX
      have := hs i
      rw [sub_self, abs_zero] at this
      exact this.not_gt (mul_pos (Real.exp_pos _) (h.radius_pos i))
    have hA : 0 ≤ A := (norm_nonneg _).trans (hP.norm_le s hsX)
    refine linearIndependent_of_near hA (hP.le_norm s hsX) (h.isClose.frame s ⟨fun i => ?_, hsX⟩) hη
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (h.radius_pos i).le) (hs i)
    exact Real.exp_le_exp.2 (by linarith)

/-- The equations of a star are sums of linear functions of values. -/
theorem form_mem (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hQ : ∀ i, Q i ∈ discForms P.puncture)
    (hZ : ∀ i k, (Z i).form k ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) (i : Fin R.equations) :
    R.form i ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨i | ⟨i, k⟩, rfl⟩ := eQ.surjective i
  · change R.form (eQ (toLex (.inl i))) ∈ _
    rw [show R.form (eQ (toLex (.inl i))) = Q i from funext (h.form_eq i)]
    refine Submodule.span_mono ?_ (hQ i)
    rintro q ⟨z, hz, ℓ, rfl⟩
    exact ⟨z, puncturedHalf_elim0 ▸ hz.1, ℓ, rfl⟩
  · obtain ⟨N, z, l, hz, hq⟩ := mem_discForms_iff.1 (hZ i k)
    refine mem_discForms_iff.2 ⟨N, fun j => y i + lam i * z j, l, fun j => ?_, fun ξ =>
      (h.form_eq_piece i k ξ).trans (hq _)⟩
    simpa [upperHalf] using mul_nonneg (h.lam_pos i).le (hz j)

/-- The images of the added unknowns of a star vanish far out. -/
theorem exists_image_far (h : P.IsStar X Q Z y lam ρ Λ η R eU eQ) (hends : P.HasEnds top C)
    (hZ : ∀ i, ∃ c : ℝ, ∀ j, ∀ z ∈ upperHalf, c ≤ ‖z‖ → (Z i).image j z = 0) :
    ∃ c : ℝ, ∀ j, ∀ z ∈ upperHalf, c ≤ ‖z‖ → R.image j z = 0 := by
  obtain ⟨η₀, hη₀, h0⟩ := hends.image_eq_zero
  choose c hc using hZ
  have hsum (i) : lam i * |c i| + |y i| ≤ ∑ i, (lam i * |c i| + |y i|) :=
    Finset.single_le_sum (f := fun i => lam i * |c i| + |y i|) (fun i _ => add_nonneg
      (mul_nonneg (h.lam_pos i).le (abs_nonneg _)) (abs_nonneg _)) (Finset.mem_univ i)
  refine ⟨max (η₀⁻¹ + 1) (∑ i, (lam i * |c i| + |y i|)), fun j z hz hzc => ?_⟩
  obtain ⟨j | ⟨i, k⟩, rfl⟩ := eU.surjective j
  · refine h.image_eq_zero j z ?_
    have h1 : η₀⁻¹ < ‖z‖ := by linarith [le_max_left (η₀⁻¹ + 1) (∑ i, (lam i * |c i| + |y i|))]
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt h1] with w hw
    exact h0 j w (.inl ((inv_le_iff_one_le_mul₀' hη₀).1 hw.le))
  · refine (h.image_eq i k z).trans ?_
    have h1 := h.lam_pos i
    rw [hc i k _ ?_ ?_, smul_zero]
    · rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im,
        sub_zero]
      exact div_nonneg hz h1.le
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h1.le, le_div_iff₀ h1]
      have h2 := norm_sub_norm_le z (y i)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (c i)) h1.le
      linarith [hsum i, (le_max_right _ _).trans hzc]

end DiscProblem.IsStar

end KnotContact

end
