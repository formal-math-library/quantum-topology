/-
The weighted kernel and cokernel of the deformation operator on real one-forms vanish.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SelfDualPrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SlicePairing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Green

/-!
# No weighted kernel and no weighted cokernel

Let a connected four-manifold with cylindrical ends have two ends with connected slices: on the end
`p` closed one-forms are exact if their restriction to a slice is, and on the end `q` the same holds
for self-dual two-forms.  Then the operator `(d*, d⁺)` on real one-forms is injective on the forms
which decay on `p` and may grow slowly on `q`, and so is its formal adjoint for the opposite weight.

## Main results

* `FurtherProofs.InstantonKnot.exists_eq_zero_of_weighted`: the kernel.
* `FurtherProofs.InstantonKnot.exists_eq_zero_of_weighted_adjoint`: the cokernel.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (lateTime_of_nonpos monotone_lateTime)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- A self-dual two-form is determined by its components in the first direction. -/
private theorem sum_symbolMatrix_mul {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ i j, w i j = -w j i)
    {c : Fin 3 → ℝ} (h : ∀ i : Fin 3, w 0 i.succ = c i ∧ w (i + 1).succ (i + 2).succ = c i)
    (i j : Fin 4) : ∑ m : Fin 3, symbolMatrix i m.succ j * c m = w i j := by
  have h0 (i) : w i i = 0 := by linarith [hw i i]
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  simp only [Fin.isValue, Fin.reduceAdd, Fin.reduceSucc] at h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp [symbolMatrix, Fin.sum_univ_three, Matrix.one_apply, h0] <;>
    linarith [hw 1 0, hw 2 0, hw 3 0, hw 3 2, hw 1 3, hw 2 1]

/-- The components of a self-dual two-form along a slice. -/
private theorem sum_symbolMatrix_succ_mul {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ i j, w i j = -w j i)
    (i j : Fin 3) : ∑ m : Fin 3, symbolMatrix i.succ m.succ j.succ * w (m + 1) (m + 2) = w i j := by
  have h0 (i) : w i i = 0 := by linarith [hw i i]
  fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_three] <;> fin_cases j <;> simp [h0] <;>
    linarith [hw 1 0, hw 2 0, hw 2 1]

/-- The two-form with given components in the first direction is self-dual. -/
private theorem sum_symbolMatrix_mul_apply (c : Fin 3 → ℝ) (i : Fin 3) :
    ∑ m : Fin 3, symbolMatrix 0 m.succ i.succ * c m = c i ∧
      ∑ m : Fin 3, symbolMatrix (i + 1).succ m.succ (i + 2).succ * c m = c i := by
  fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_three, Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4}
  {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)

include h in
/-- A section which is square integrable for a weight is so on an end where the weight grows. -/
theorem memLp_indicator_target {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {G : MetricBundle T W} {a : M → W} (ha : G.IsSmooth a) (p q : κ) {k : κ}
    {δ : ℝ} (hδ : 0 ≤ δ * (({p} : Set κ).indicator 1 k - ({q} : Set κ).indicator 1 k))
    (hL : MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) • a x) 2 T.volume) :
    MemLp ((Φ k).map.target.indicator a) 2 T.volume := by
  refine hL.of_le (ha.stronglyMeasurable.aestronglyMeasurable.indicator
    (Φ k).map.open_target.measurableSet) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ (Φ k).map.target
  · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    rw [← (Φ k).map.right_inv hx, h.timeDifference_map p q ((Φ k).map.map_target hx), ← mul_assoc]
    refine mul_nonneg hδ (neg_le_iff_add_nonneg.1 ?_)
    exact (lateTime_of_nonpos (min_le_right _ 0)).ge.trans (monotone_lateTime (min_le_left _ 0))
  · rw [indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]

section Adjoint

variable {k : κ} {b : M → PiLp 2 fun _ : Fin 4 => ℝ} (hb : (trivial T ℝ).values.IsSmooth b)
  (hG : (trivial (Φ k).frame ℝ).cylinder.forms.IsIdentification (trivial T ℝ).values (Φ k).map)
  (heq : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
    ((trivial T ℝ).values.deriv k b x) = 0)
  (hL : MemLp ((Φ k).map.target.indicator b) 2 T.volume)
  (hf0 : (trivial T ℝ).gradient (fun x => b x 0) = 0)
include h hb hG heq hL hf0

/-- The function of a solution of the adjoint equation vanishes if it is constant and square
integrable on an end. -/
theorem apply_zero_eq_zero [ConnectedSpace M] [Nonempty (Φ k).Slice] (x : M) : b x 0 = 0 := by
  have ht : 0 < (Φ k).sign * (Φ k).sign := (Φ k).sign_mul_self.symm ▸ one_pos
  obtain ⟨r, hr⟩ := exists_eq_const
    (isSmooth_trivial.1 ((trivial T ℝ).isParallel_values_proj.isSmooth hb)) hf0
  have h3 := h.integral_inner_zero_eq_zero hG hb
    (fun x => sum_adjoint_valueSymbol_eq_zero_iff.1 (heq x)) hL ht (f := fun _ => 1)
    (isSmooth_trivial.2 contMDiff_const) (funext fun y => PiLp.ext fun i => by
      rw [gradient_apply, deriv_trivial]
      exact frameDeriv_fun_const _ _ _ _)
  have h4 (x : M) : b x 0 = r := congrFun hr x
  simp only [h4] at h3 ⊢
  have h5 : (Φ k).frame.volume.real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)).ne'
  simpa [h5] using h3

/-- On a slice a solution of the adjoint equation with constant function is exact. -/
theorem exists_sliceForm_eq_curl {t : ℝ} (ht : 0 < (Φ k).sign * t) :
    ∃ c, (trivial (Φ k).frame ℝ).forms.IsSmooth c ∧
      (Φ k).sliceForm b t = (trivial (Φ k).frame ℝ).curl c := by
  have hs (x : M) := sum_adjoint_valueSymbol_eq_zero_iff.1 (heq x)
  obtain ⟨h3, h4⟩ := h.isSmooth_sliceForm hG hb ht
  refine exists_eq_curl h3 (funext fun y => ?_)
    fun a ha ha1 ha2 => h.integral_inner_sliceForm_eq_zero hG hb hs hL ht ha ha1 ha2
  have h5 := congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p 0) (hs ((Φ k).map (t, y)))
  have h6 : (trivial T ℝ).values.deriv 0 b ((Φ k).map (t, y)) 0 = 0 :=
    ((trivial T ℝ).isParallel_values_proj.deriv (hb.isDiffAt _) 0).symm.trans
      (congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p 0) (congrFun hf0 _))
  have h7 (i : Fin 3) (p : PiLp 2 fun _ : Fin 4 => ℝ) : valueSymbol ℝ i.succ p 0 = p i.succ := by
    rw [valueSymbol_apply]
    fin_cases i <;> simp [symbolMatrix, Fin.sum_univ_four]
  simp only [h6, one_smul, WithLp.ofLp_sum, Finset.sum_apply, h7] at h5
  exact (Finset.sum_congr rfl fun i _ => h4 i i y).trans h5.symm

end Adjoint

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The function of a solution of the adjoint equation is harmonic. -/
theorem divergence_gradient_eq_zero {b} (hb : (trivial T ℝ).values.IsSmooth b)
    (h : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
      ((trivial T ℝ).values.deriv k b x) = 0) :
    (trivial T ℝ).divergence ((trivial T ℝ).gradient fun x => b x 0) = 0 := by
  have hf : (trivial T ℝ).IsSmooth fun x => b x 0 :=
    (trivial T ℝ).isParallel_values_proj.isSmooth hb
  have hc : Continuous ((trivial T ℝ).divergence ((trivial T ℝ).gradient fun x => b x 0)) :=
    (isSmooth_trivial.1 ((trivial T ℝ).isParallel_traceForm.isSmooth
      (isSmooth_gradient (isSmooth_gradient hf)))).continuous
  refine (Continuous.ae_eq_iff_eq T.volume hc continuous_const).1
    (ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hc.locallyIntegrable fun g hg hgc => ?_)
  have hg' := isSmooth_trivial (T := T).2 hg
  have hgc' := hasCompactSupport_gradient (F := trivial T ℝ) hgc
  have h1 := (trivial T ℝ).integral_inner_divergence hg' (isSmooth_gradient hf) (.inl hgc)
  have h2 := (trivial T ℝ).integral_inner_divergence hf (isSmooth_gradient hg') (.inr hgc')
  have h3 := (trivial T ℝ).isParallelSymbol_valueSymbol.integral_inner (isSmooth_gradient hg') hb
    (.inl hgc')
  have h4 (x : M) : ⟪∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k
      ((trivial T ℝ).gradient g) x), b x⟫ =
        ⟪b x 0, (trivial T ℝ).divergence ((trivial T ℝ).gradient g) x⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ, sum_valueSymbol_deriv_zero]
    simp only [sum_valueSymbol_deriv_succ, extDeriv_gradient_trivial hg.contMDiffAt, add_zero,
      inner_zero_left, Finset.sum_const_zero]
    exact real_inner_comm _ _
  simp only [h, h4, inner_zero_right, integral_zero, neg_zero] at h3
  simp only [real_inner_comm ((trivial T ℝ).gradient g _)] at h2
  exact (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans (h1.trans (h2.symm.trans h3))

variable [Finite κ] {p q : κ} (hpq : p ≠ q) (hk : ∀ k, k = p ∨ k = q)
  (hc : ∀ k, ConnectedSpace (Φ k).Slice)
include h hpq hk hc

/-- **No weighted kernel**: a one-form with `(d*, d⁺) a = 0` vanishes if it decays on `p`, where
closed forms are detected by a slice, and grows slowly on `q`. -/
theorem exists_eq_zero_of_weighted (h1 : (Φ p).DetectsOneForms) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    ∀ a, (trivial T ℝ).forms.IsSmooth a →
      (∀ x, ∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k a x) = 0) →
      MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) • a x) 2 T.volume →
      MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) •
        (trivial T ℝ).forms.gradient a x) 2 T.volume → a = 0 := by
  obtain ⟨δ₁, hδ₁, h6⟩ := h.exists_extDeriv_eq_zero p q
  obtain ⟨δ₂, hδ₂, h7⟩ := h.exists_gradient_eq_zero hk hc
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ0 hδ a ha heq hL hLg => ?_⟩
  rw [lt_min_iff] at hδ
  have hd (x : M) : (trivial T ℝ).divergence a x = 0 := by
    rw [← sum_valueSymbol_deriv_zero, heq]
    rfl
  have hF (x : M) (i : Fin 3) : (trivial T ℝ).extDeriv a 0 i.succ x +
      (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x = 0 := by
    rw [← sum_valueSymbol_deriv_succ, heq]
    rfl
  have hda : ∀ i j x, (trivial T ℝ).extDeriv a i j x = 0 := by
    refine h6 δ ((abs_of_pos hδ0).trans_lt hδ.1) (-1) (by norm_num) a ha
      (fun x i => by linarith [hF x i]) fun i => ?_
    exact (((hLg.eval_piLp 0).eval_piLp i.succ).sub ((hLg.eval_piLp i.succ).eval_piLp 0)).ae_eq
      (ae_of_all _ fun x => (mul_sub _ _ _).symm)
  have ht : 0 < (Φ p).sign * (Φ p).sign := (Φ p).sign_mul_self.symm ▸ one_pos
  have hG : (trivial (Φ p).frame ℝ).cylinder.forms.IsIdentification (trivial T ℝ).forms (Φ p).map :=
    cylinder_trivial (T := (Φ p).frame) (V := ℝ) ▸ (Φ p).isIdentification.trivial.forms
  obtain ⟨h3, h4⟩ := h.isSmooth_sliceForm hG ha ht
  obtain ⟨g, hg, hag⟩ := exists_eq_gradient h3 (funext fun y => PiLp.ext fun i => by
    rw [curl_apply, MetricBundle.extDeriv, h4, h4]
    exact hda _ _ _) fun b hb hb1 hb2 => h.integral_inner_sliceForm_eq_zero hG ha (s := -1)
      (fun x => sum_valueSymbol_eq_zero_iff.1 (heq x))
        (memLp_indicator_target h ha p q (by simp [hpq, hδ0.le]) hL) ht hb hb1 hb2
  obtain ⟨f, hf, rfl⟩ := h1 a ha hda ⟨(Φ p).sign, ht, g, hg, fun y i =>
    congrArg (fun b : PiLp 2 fun _ : Fin 3 => ℝ => b i) (congrFun hag y)⟩
  exact h7 δ ((abs_of_pos hδ0).trans_lt hδ.2) f hf (funext hd) hL

/-- **No weighted cokernel**: a solution of the adjoint equation vanishes if it decays on `q`, where
closed self-dual two-forms are detected by a slice, and grows slowly on `p`. -/
theorem exists_eq_zero_of_weighted_adjoint [ConnectedSpace M] (h2 : (Φ q).DetectsTwoForms) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ b, (trivial T ℝ).values.IsSmooth b →
      (∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
        ((trivial T ℝ).values.deriv k b x) = 0) →
      MemLp (fun x => Real.exp (-δ * timeDifference τ Φ p q x) • b x) 2 T.volume →
      MemLp (fun x => Real.exp (-δ * timeDifference τ Φ p q x) •
        (trivial T ℝ).values.gradient b x) 2 T.volume → b = 0 := by
  obtain ⟨δ₁, hδ₁, h6⟩ := h.exists_extDeriv_eq_zero p q
  obtain ⟨δ₂, hδ₂, h7⟩ := h.exists_gradient_eq_zero hk hc
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ0 hδ b hb heq hL hLg => ?_⟩
  rw [lt_min_iff, ← abs_of_pos hδ0, ← abs_neg] at hδ
  have hf0 : (trivial T ℝ).gradient (fun x => b x 0) = 0 := by
    refine h7 (-δ) hδ.2 _ (isSmooth_trivial.1
      ((trivial T ℝ).isParallel_values_proj.isSmooth hb)) (divergence_gradient_eq_zero hb heq)
      (MemLp.of_eval_piLp fun i => ((hLg.eval_piLp i).eval_piLp 0).ae_eq (ae_of_all _ fun x => ?_))
    exact congrArg (_ * ·) ((trivial T ℝ).isParallel_values_proj.deriv (hb.isDiffAt x) i).symm
  have ht : 0 < (Φ q).sign * (Φ q).sign := (Φ q).sign_mul_self.symm ▸ one_pos
  have hG : (trivial (Φ q).frame ℝ).cylinder.forms.IsIdentification (trivial T ℝ).values
      (Φ q).map := by
    rw [← cylinder_values, cylinder_trivial]
    exact (Φ q).isIdentification.trivial.values
  have hL' := memLp_indicator_target h hb p q (k := q) (by simp [hpq.symm, hδ0.le]) hL
  have hb0 := apply_zero_eq_zero h hb hG heq hL' hf0
  obtain ⟨c, hcs, hbc⟩ := exists_sliceForm_eq_curl h hb hG heq hL' hf0 ht
  obtain ⟨a, ha, hab⟩ := h2 (fun i j x => ∑ m : Fin 3, symbolMatrix i m.succ j * b x m.succ)
    (fun x => by
      obtain ⟨a, ha, hab⟩ := exists_extDeriv_eventuallyEq hb hb0 heq x
      exact ⟨a, ha, hab.mono fun y hy i j =>
        sum_symbolMatrix_mul (w := fun i j => (trivial T ℝ).extDeriv a i j y)
          (fun i j => (neg_sub _ _).symm) hy i j⟩)
    ⟨(Φ q).sign, ht, c, hcs, fun y i j => by
      have h8 (m : Fin 3) : b ((Φ q).map ((Φ q).sign, y)) m.succ =
          (trivial (Φ q).frame ℝ).extDeriv c (m + 1) (m + 2) y :=
        congrArg (fun p : PiLp 2 fun _ : Fin 3 => ℝ => p m) (congrFun hbc y)
      simp only [h8]
      exact sum_symbolMatrix_succ_mul (w := fun i j => (trivial (Φ q).frame ℝ).extDeriv c i j y)
        (fun i j => (neg_sub _ _).symm) i j⟩
  have hab' (i : Fin 3) (x : M) : (trivial T ℝ).extDeriv a 0 i.succ x = b x i.succ ∧
      (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x = b x i.succ := by
    rw [← hab]
    exact sum_symbolMatrix_mul_apply (fun m => b x m.succ) i
  have h5 := h6 (-δ) hδ.1 1 (one_mul 1) a ha
    (fun x i => by rw [(hab' i x).1, (hab' i x).2, one_mul]) fun i =>
      (hL.eval_piLp i.succ).ae_eq (ae_of_all _ fun x => congrArg (_ * ·) (hab' i x).1.symm)
  refine funext fun x => PiLp.ext fun j => ?_
  show b x j = 0
  refine Fin.cases (hb0 x) (fun i => ?_) j
  rw [← (hab' i x).1]
  exact h5 0 i.succ x

end FurtherProofs.InstantonKnot
