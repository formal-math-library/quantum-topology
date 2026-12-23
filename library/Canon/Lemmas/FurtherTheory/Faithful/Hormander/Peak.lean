import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PeakSection
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Separation

/-!
# Peak sections and one-jets

On a compact manifold the large powers of a positive line bundle have holomorphic sections with
peaks and with every one-jet at every point.

## Main results

* `FurtherTheory.Faithful.PositiveLine.hasPeakSections`
* `FurtherTheory.Faithful.PositiveLine.hasOneJets`
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} {k : ℕ}

/-- The norm of a section depends only on the point of the base. -/
theorem norm_eq_of_proj_eq {f : P → ℂ} (hf : f ∈ L.smoothSections k) {p q : P}
    (h : L.proj p = L.proj q) : ‖f p‖ = ‖f q‖ := by
  have h1 := norm_sq_eq hf (L.mem_source (L.proj p))
  have h2 := norm_sq_eq hf (x := L.proj p) (p := q) (by rw [← h]; exact L.mem_source _)
  rw [← h, ← h1] at h2
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm

/-- **Peak sections.** -/
theorem hasPeakSections [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    (L : PositiveLine n m M P) : L.HasPeakSections := fun x U hU ε hε => by
  obtain ⟨e, -, he0, R, hR, hRt, δ, hδ, hg⟩ := L.exists_section_sq_le x hU
  obtain ⟨N, hN⟩ := hg (fun _ => 1) (differentiable_const 1)
  set η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hlim : Tendsto (fun k : ℕ => N * Real.exp (-(k * δ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).const_mul N
    rwa [mul_zero] at h
  filter_upwards [hN, hlim.eventually_le_const (pow_pos hη 2)] with k ⟨s, hs, hs1, hs2⟩ hk
  have h1 := hs1 _ (Metric.mem_ball_self hR)
  have h2 := norm_coeff_mul_exp_sq hs.1 (hRt (Metric.mem_ball_self hR)) (e (L.chart x x))
  rw [he0, sub_self, mul_zero, Real.exp_zero, mul_one, (L.chart x).left_inv (L.mem_source x),
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h2
  have h3 := (sq_le_sq₀ (norm_nonneg _) hη.le).1 (h1.trans hk)
  have h4 : 1 / 2 ≤ ‖s (L.lift x)‖ := by
    rw [← h2]
    have h5 := norm_sub_norm_le (1 : ℂ) (1 - L.coeff k s x (L.chart x x) *
      Complex.exp (-(k * e (L.chart x x))))
    rw [sub_sub_cancel, norm_one, ← norm_sub_rev (L.coeff k s x (L.chart x x) * _)] at h5
    linarith [h3.trans (min_le_right _ _)]
  have h0 : 0 < ‖s (L.lift x)‖ := lt_of_lt_of_le (by norm_num) h4
  refine ⟨((‖s (L.lift x)‖⁻¹ : ℝ) : ℂ) • s, Submodule.smul_mem _ _ hs, fun p => ⟨fun hp => ?_,
    fun hp => ?_⟩⟩
  · have h5 := norm_eq_of_proj_eq hs.1 (p := p) (q := L.lift x) (hp.trans (L.proj_lift x).symm)
    rw [Pi.smul_apply, norm_smul, h5]
    simp [h0.ne']
  · have h5 := (sq_le_sq₀ (norm_nonneg _) hη.le).1 ((hs2 p hp).trans hk)
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ h0]
    nlinarith [h5.trans (min_le_left _ _)]

/-- If the one-jets of some sections are near to the standard ones, then the sections have all
one-jets. -/
theorem exists_jet {x : M} {σ : Option (Fin m) → P → ℂ} (hσ : ∀ b, σ b ∈ L.holomorphicSections k)
    {e : (Fin m → ℂ) → ℂ} (he : Differentiable ℂ e) {η : ℝ} (hη : (m + 1) * η < 1)
    (h0 : ∀ b, ‖L.coeff k (σ b) x (L.chart x x) * Complex.exp (-(k * e (L.chart x x))) -
      (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℂ) none b‖ ≤ η)
    (h1 : ∀ b i, ‖fderiv ℂ (fun z => L.coeff k (σ b) x z * Complex.exp (-(k * e z))) (L.chart x x)
      (Pi.single i 1) - (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℂ) (some i) b‖ ≤ η)
    (l : (Fin m → ℂ) →L[ℂ] ℂ) : ∃ s ∈ L.holomorphicSections k,
      L.coeff k s x (L.chart x x) = 0 ∧ HasFDerivAt (L.coeff k s x) l (L.chart x x) := by
  set z₀ := L.chart x x
  have hn := (L.chart x).open_target.mem_nhds ((L.chart x).map_source (L.mem_source x))
  set A : Option (Fin m) → (Fin m → ℂ) → ℂ := fun b z =>
    L.coeff k (σ b) x z * Complex.exp (-(k * e z))
  have hA : ∀ b, DifferentiableAt ℂ (A b) z₀ := fun b =>
    (((hσ b).2 x).differentiableAt hn).mul ((he z₀).const_mul (k : ℂ)).neg.cexp
  set T : Matrix (Option (Fin m)) (Option (Fin m)) ℂ := Matrix.of fun i b =>
    i.elim (A b z₀) fun i => fderiv ℂ (A b) z₀ (Pi.single i 1)
  have hT : ∀ i b, ‖T i b - (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℂ) i b‖ ≤ η := by
    rintro (_ | i) b
    exacts [h0 b, h1 b i]
  have hdet : T.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun i => by
    have h2 : ∑ j ∈ Finset.univ.erase i, ‖T i j‖ ≤ ∑ _j ∈ Finset.univ.erase i, η :=
      Finset.sum_le_sum fun j hj => by
        have h := hT i j
        rwa [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, sub_zero] at h
    have h3 : 1 - η ≤ ‖T i i‖ := by
      have h := hT i i
      rw [Matrix.one_apply_eq] at h
      have h4 := norm_sub_norm_le (1 : ℂ) (1 - T i i)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at h4
      linarith
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at h2
    linarith
  -- the combination with the given jet
  set v : Option (Fin m) → ℂ := fun i =>
    i.elim 0 fun i => Complex.exp (-(k * e z₀)) * l (Pi.single i 1)
  set c := T⁻¹.mulVec v
  have hc : T.mulVec c = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  have hexp : ∀ z, Complex.exp (-(k * e z)) * Complex.exp (k * e z) = 1 := fun z => by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hs : L.coeff k (∑ b, c b • σ b) x = fun z =>
      (∑ b, c b * A b z) * Complex.exp (k * e z) := funext fun z => by
    simp only [coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul,
      A]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc (c b), mul_assoc (_ / _), hexp, mul_one, mul_div_assoc]
  have hA0 : ∑ b, c b * A b z₀ = 0 := by
    have h := congrFun hc none
    simpa [Matrix.mulVec, dotProduct, T, v, mul_comm] using h
  refine ⟨∑ b, c b • σ b, Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (c b) (hσ b), ?_, ?_⟩
  · simp only [hs, hA0, zero_mul]
  · rw [hs]
    have h2 : HasFDerivAt (fun z => ∑ b, c b * A b z) (∑ b, c b • fderiv ℂ (A b) z₀) z₀ :=
      HasFDerivAt.fun_sum fun b _ => (hA b).hasFDerivAt.const_mul (c b)
    refine (h2.mul ((he z₀).const_mul (k : ℂ)).cexp.hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have h : ∑ b, fderiv ℂ (A b) z₀ (Pi.single i 1) * c b =
        Complex.exp (-(k * e z₀)) * l (Pi.single i 1) := congrFun hc (some i)
    simp only [hA0, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
      ContinuousLinearMap.coe_coe, add_apply, smul_apply, sum_apply, smul_eq_mul, zero_mul,
      zero_add]
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ _, h, mul_left_comm, ← mul_assoc, hexp, one_mul]

/-- **One-jets of sections.** -/
theorem hasOneJets [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    (L : PositiveLine n m M P) : L.HasOneJets := fun x => by
  obtain ⟨e, he, -, R, hR, hRt, δ, hδ, hg⟩ := L.exists_section_sq_le x univ_mem
  set z₀ := L.chart x x with hz₀
  -- the standard jets
  set g : Option (Fin m) → (Fin m → ℂ) → ℂ := fun b z => b.elim 1 fun a => z a - z₀ a
  set D : Option (Fin m) → (Fin m → ℂ) →L[ℂ] ℂ := fun b =>
    b.elim 0 fun a => ContinuousLinearMap.proj a
  have hgd : ∀ b z, HasFDerivAt (g b) (D b) z := fun b z => by
    cases b with
    | none => exact hasFDerivAt_const 1 z
    | some a => exact (ContinuousLinearMap.hasFDerivAt (D (some a))).sub_const (z₀ a)
  choose N hN using fun b => hg (g b) fun z => (hgd b z).differentiableAt
  set η : ℝ := 1 / (m + 2)
  have hη : 0 < η := by positivity
  set η₁ := min η (η * (R / 2))
  have hη₁ : 0 < η₁ := lt_min hη (by positivity)
  have hlim : ∀ b, ∀ᶠ k : ℕ in atTop, N b * Real.exp (-(k * δ)) ≤ η₁ ^ 2 := fun b => by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).const_mul (N b)
    rw [mul_zero] at h
    exact h.eventually_le_const (pow_pos hη₁ 2)
  filter_upwards [eventually_all.2 hN, eventually_all.2 hlim] with k hk hk'
  choose σ hσ hσ1 _ using hk
  have herr : ∀ b, ∀ z ∈ Metric.ball z₀ R,
      ‖L.coeff k (σ b) x z * Complex.exp (-(k * e z)) - g b z‖ ≤ η₁ := fun b z hz =>
    (sq_le_sq₀ (norm_nonneg _) hη₁.le).1 ((hσ1 b z hz).trans (hk' b))
  refine exists_jet hσ he (η := η) ?_ (fun b => ?_) fun b i => ?_
  · rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  · have h : g b z₀ = (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℂ) none b := by
      cases b <;> simp [g]
    rw [← h]
    exact (herr b z₀ (Metric.mem_ball_self hR)).trans (min_le_left _ _)
  · have hR2 : Metric.closedBall z₀ (R / 2) ⊆ Metric.ball z₀ R :=
      Metric.closedBall_subset_ball (half_lt_self hR)
    have hA : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℂ (fun z =>
        L.coeff k (σ b) x z * Complex.exp (-(k * e z))) z := fun z hz =>
      (((hσ b).2 x).differentiableAt ((L.chart x).open_target.mem_nhds (hRt hz))).mul
        ((he z).const_mul (k : ℂ)).neg.cexp
    have h1 := StableMappingClass.Moduli.norm_fderiv_le_of_norm_le (half_pos hR) hη₁.le
      (fun z hz => (hA z (hR2 hz)).fun_sub (hgd b z).differentiableAt)
      fun z hz => herr b z (hR2 hz)
    rw [fderiv_fun_sub (hA z₀ (Metric.mem_ball_self hR)) (hgd b z₀).differentiableAt,
      (hgd b z₀).fderiv] at h1
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ h1 (Pi.single i (1 : ℂ))
    have h3 : D b (Pi.single i 1) =
        (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℂ) (some i) b := by
      cases b with
      | none => simp [D]
      | some a => simp [D, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [sub_apply, h3, Pi.norm_single, norm_one, mul_one] at h2
    exact h2.trans ((div_le_iff₀ (half_pos hR)).2 (min_le_right _ _))

end FurtherTheory.Faithful.PositiveLine
