import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.CoreSection
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Truncation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Stage

/-!
# The coordinates near the double loci

## Main definitions

* `SeidelSmith.rootProjection`: the projection to the kernel at one of the roots.
* `SeidelSmith.signedChart`: the coordinates for three moving points, with a change of sign.

## Main results

* `SeidelSmith.isCoreChart_linearChart`, `SeidelSmith.isCoreChart_signedChart`
-/

open Function Matrix FurtherProofs.SeidelSmith Set SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

section General

variable {P W V E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- Holomorphic maps of a point and of parameters that depend on real ones. -/
theorem isHolomorphicFamily_of_contDiff {F : W × V → E} (hF : ContDiff ℂ ω F) {w : P → W}
    (hw : ContDiff ℝ ∞ w) : IsHolomorphicFamily fun x : P × V => F (w x.1, x.2) where
  contDiff := ((hF.restrict_scalars ℝ).of_le le_top).comp
    ((hw.comp contDiff_fst).prodMk contDiff_snd)
  differentiable p := (hF.comp (contDiff_prodMk_right (w p))).differentiable (by simp)

/-- The same for maps of a Hermitian space to a normed one. -/
theorem contDiff_of_parameters {F : W × E → V} (hF : ContDiff ℂ ω F) {w : P → W}
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ fun x : P × E => F (w x.1, x.2) :=
  ((hF.restrict_scalars ℝ).of_le le_top).comp ((hw.comp contDiff_fst).prodMk contDiff_snd)

/-- Coordinates remain coordinates when the matrices are multiplied with involutions. -/
theorem bijective_fderiv_mul {F : V × Matrix (Fin 2) (Fin 2) ℂ → E}
    {J : V → Matrix (Fin 2) (Fin 2) ℂ} {Q : V} (hF : DifferentiableAt ℂ F (Q, 0))
    (hJ : DifferentiableAt ℂ J Q) (hQ : J Q * J Q = 1) (h : Bijective (fderiv ℂ F (Q, 0))) :
    Bijective (fderiv ℂ (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => F (z.1, J z.1 * z.2)) (Q, 0)) := by
  have h1 : HasFDerivAt (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => J z.1) _ (Q, 0) :=
    hJ.hasFDerivAt.comp (Q, (0 : Matrix (Fin 2) (Fin 2) ℂ)) hasFDerivAt_fst
  have h2 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (Q, (0 : Matrix (Fin 2) (Fin 2) ℂ)))).prodMk
    (h1.mul' hasFDerivAt_snd)
  have h3 : DifferentiableAt ℂ F (Q, J Q * 0) := by rwa [mul_zero]
  have h4 := h3.hasFDerivAt.comp (Q, (0 : Matrix (Fin 2) (Fin 2) ℂ)) h2
  rw [mul_zero] at h4
  refine (congrArg (fun L : _ →L[ℂ] _ => Bijective L) h4.fderiv).mpr (h.comp ?_)
  have h5 : ∀ m : Matrix (Fin 2) (Fin 2) ℂ, J Q * (J Q * m) = m := fun m => by
    rw [← mul_assoc, hQ, one_mul]
  refine Involutive.bijective fun z => Prod.ext rfl ?_
  change J Q * (J Q * z.2 + fderiv ℂ J Q z.1 * 0) + fderiv ℂ J Q z.1 * 0 = z.2
  rw [mul_zero, add_zero, add_zero, h5]

/-- The inverse of a function without zeros on a segment extends to a smooth function. -/
theorem exists_contDiff_inv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ s ∈ Icc (0 : ℝ) 1, g s = (f s)⁻¹ := by
  obtain ⟨s₀, hs₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) (hf.continuous.norm.pow 2).continuousOn
  have hδ : 0 < ‖f s₀‖ ^ 2 := pow_pos (norm_pos_iff.2 (h0 s₀ hs₀)) 2
  have h1 : ContDiff ℝ ∞ fun s => truncation (‖f s₀‖ ^ 2) (‖f s‖ ^ 2) :=
    (contDiff_truncation _).comp (hf.norm_sq ℝ)
  refine ⟨fun s => (truncation (‖f s₀‖ ^ 2) (‖f s‖ ^ 2))⁻¹ • (starRingEnd ℂ) (f s),
    (h1.inv fun s => (truncation_pos hδ _).ne').smul (Complex.conjCLE.contDiff.comp hf),
    fun s hs => ?_⟩
  have h2 : truncation (‖f s₀‖ ^ 2) (‖f s‖ ^ 2) = ‖f s‖ ^ 2 := truncation_of_le hδ (hmin hs)
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mul_comm, ← h2]
  rfl

end General

variable {n : ℕ}

/-- The projection to the kernel at the root `d + e`. -/
def rootProjection (e d κ : ℂ) (Q : Slice n) : Matrix (Fin 2) (Fin 2) ℂ :=
  kernelProjection κ (d + e) (shifted e Q)

theorem contDiff_rootProjection : ContDiff ℂ ω fun x : (ℂ × ℂ × ℂ) × Slice n =>
    rootProjection x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  have he : ContDiff ℂ ω fun x : (ℂ × ℂ × ℂ) × Slice n => x.1.1 := contDiff_fst.comp contDiff_fst
  exact contDiff_iff_contDiffAt.2 fun x => contDiffAt_matrix fun i j =>
    (contDiff_kernelProjection ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add he)
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
      (isSmoothFamily_shifted he contDiff_snd) i j).contDiffAt

/-- The projections have rank one. -/
theorem rootProjection_spec (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} (hc : Injective c) {Q : Slice n}
    (hQ : Q ∈ fibre n c) (k₀ : Fin (2 * n)) :
    (rootProjection (place c) (c k₀) (rootWeight c k₀) Q).trace = 1 ∧
      (rootProjection (place c) (c k₀) (rootWeight c k₀) Q).det = 0 :=
  ⟨trace_kernelProjection (det_shifted_eq_mul hn hQ k₀) (rootWeight_mul_eval hc),
    det_kernelProjection (det_shifted_eq_mul hn hQ k₀)⟩

/-- Coordinates near the double locus with three moving roots.  The matrices of the cubic chart are
multiplied with `ε` on the kernel of the projection. -/
def signedChart (ε : ℝ) (e d κ : ℂ) (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Slice (n + 1) :=
  cubicChart e d κ
    (z.1, (rootProjection e d κ z.1 + ε • (1 - rootProjection e d κ z.1)) * z.2)

theorem contDiff_signedChart (ε : ℝ) : ContDiff ℂ ω
    fun p : (ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      signedChart ε p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have h1 : ContDiff ℂ ω fun p : (ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      rootProjection p.1.1 p.1.2.1 p.1.2.2 p.2.1 :=
    contDiff_rootProjection.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℂ ω fun p : (ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      (rootProjection p.1.1 p.1.2.1 p.1.2.2 p.2.1 +
        ε • (1 - rootProjection p.1.1 p.1.2.1 p.1.2.2 p.2.1)) * p.2.2 :=
    (h1.add ((contDiff_const.sub h1).const_smul ε)).mul (contDiff_snd.comp contDiff_snd)
  have h3 := contDiff_cubicChart.comp
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk h2))
  exact h3

variable {c : ℝ → Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {d κ t : ℝ → ℂ}

/-- The place of the double root is smooth. -/
theorem contDiff_place (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun s => place (c s) := by
  unfold place
  fun_prop

/-- The points of the double locus in the charts. -/
theorem linearChart_zero (e d κ t : ℂ) (Q : Slice n) :
    linearChart e d κ t (Q, 0) = linearChart e 0 0 0 (Q, 0) := by
  rw [linearChart, linearChart, linearModel_zero, linearModel_zero]

/-- The inverse derivative at one of the roots extends to a smooth function. -/
theorem exists_contDiff_rootWeight (hc : ContDiff ℝ ∞ c)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s)) (k₀ : Fin (2 * n)) :
    ∃ κ : ℝ → ℂ, ContDiff ℝ ∞ κ ∧ ∀ s ∈ Icc (0 : ℝ) 1, κ s = rootWeight (c s) k₀ :=
  exists_contDiff_inv (contDiff_prod fun k _ =>
    (contDiff_pi.1 hc k₀).sub (contDiff_pi.1 hc k)) fun s hs => Finset.prod_ne_zero_iff.2
      fun _ hk => sub_ne_zero.2 ((h0 s hs).ne (Finset.ne_of_mem_erase hk).symm)

/-- **Linear charts.** -/
theorem isCoreChart_linearChart (hn : 1 ≤ n) (hc : ContDiff ℝ ∞ c)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, c s k ≠ 0) (hd : ContDiff ℝ ∞ d) (hκ : ContDiff ℝ ∞ κ)
    (ht : ContDiff ℝ ∞ t) :
    IsCoreChart c fun x => linearChart (place (c x.1)) (d x.1) (κ x.1) (t x.1) x.2 where
  toIsHolomorphicFamily := by
    have h1 := isHolomorphicFamily_of_contDiff (V := Slice n × Matrix (Fin 2) (Fin 2) ℂ)
      (E := Slice (n + 1)) contDiff_linearChart
      ((contDiff_place hc).prodMk (hd.prodMk (hκ.prodMk ht)))
    exact h1
  apply_zero s Q := linearChart_zero _ _ _ _ Q
  bijective s hs Q hQ := by
    have h1 := bijective_fderiv_linearChart (d := d s) (κ := κ s) (t := t s) hn hQ (h0 s hs)
    exact h1

theorem bijective_fderiv_signedChart (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} (hc : Injective c)
    {Q : Slice n} (hQ : Q ∈ fibre n c) (h0 : ∀ k ≠ k₀, c k ≠ 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Bijective (fderiv ℂ (signedChart ε (place c) (c k₀) (rootWeight c k₀)) (Q, 0)) := by
  obtain ⟨h1, h2⟩ := rootProjection_spec hn hc hQ k₀
  have h3 := mul_self_of_trace_eq_one h1 h2
  have h4 := one_sub_mul_self h3
  have h5 := mul_one_sub_self h3
  have h6 := one_sub_mul_one_sub h3
  have h7 := bijective_fderiv_cubicChart hn hc hQ h0
  let J : Slice n → Matrix (Fin 2) (Fin 2) ℂ := fun Q =>
    rootProjection (place c) (c k₀) (rootWeight c k₀) Q +
      ε • (1 - rootProjection (place c) (c k₀) (rootWeight c k₀) Q)
  have h8 : Differentiable ℂ (cubicChart (n := n) (place c) (c k₀) (rootWeight c k₀)) :=
    (contDiff_cubicChart.comp
      (contDiff_prodMk_right (place c, c k₀, rootWeight c k₀))).differentiable (by simp)
  have h9 : Differentiable ℂ (rootProjection (n := n) (place c) (c k₀) (rootWeight c k₀)) :=
    (contDiff_rootProjection.comp
      (contDiff_prodMk_right (place c, c k₀, rootWeight c k₀))).differentiable (by simp)
  have h10 : Differentiable ℂ J := h9.add (((differentiable_const _).sub h9).const_smul ε)
  have h11 : J Q * J Q = 1 := by
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp only [J, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h3, h4, h5, h6, smul_smul,
      hε2, smul_zero, add_zero, zero_add, one_smul, add_sub_cancel]
  have h12 := bijective_fderiv_mul (V := Slice n) (E := Slice (n + 1)) (h8 (Q, 0)) (h10 Q) h11 h7
  exact h12

/-- **Cubic charts.** -/
theorem isCoreChart_signedChart (hn : 1 ≤ n) (hc : ContDiff ℝ ∞ c)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s) ∧ ∀ k ≠ k₀, c s k ≠ 0) (hκ : ContDiff ℝ ∞ κ)
    (hκ' : ∀ s ∈ Icc (0 : ℝ) 1, κ s = rootWeight (c s) k₀) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsCoreChart c fun x => signedChart ε (place (c x.1)) (c x.1 k₀) (κ x.1) x.2 where
  toIsHolomorphicFamily := by
    have h1 := isHolomorphicFamily_of_contDiff (V := Slice n × Matrix (Fin 2) (Fin 2) ℂ)
      (E := Slice (n + 1)) (contDiff_signedChart ε)
      ((contDiff_place hc).prodMk ((contDiff_pi.1 hc k₀).prodMk hκ))
    exact h1
  apply_zero s Q := by
    rw [signedChart, mul_zero, cubicChart_zero (t := 0), linearChart_zero]
  bijective s hs Q hQ := by
    have h1 := bijective_fderiv_signedChart hn (h0 s hs).1 hQ (h0 s hs).2 hε
    rw [← hκ' s hs] at h1
    exact h1

end SeidelSmith
