/-
The gradient of a cylinder function as a finite sum of weights carried to the manifold.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Canon.Lemmas.InstantonFloer.Closed.HolonomyDensity
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation

/-!
# The gradient of a cylinder function

The densities of the solid tori turn the integral over time and disc that gives the derivative of
a cylinder function into an integral over the manifold, so the gradient at `A` is a finite sum
`∑ χ k c x • w k (σ k x)`, with `χ` and `σ` fixed smooth maps and `w k` a weight along a loop.

## Main results

* `InstantonFloer.Closed.exists_loop_density`: the density of a solid torus.
* `InstantonFloer.Closed.CylinderData.exists_isGradient_gradientForm`: the gradient.
* `InstantonFloer.Closed.CylinderData.contDiff_eval_family`,
  `InstantonFloer.Closed.contMDiff_gradientForm_family`: smoothness on families of connections.
-/

open Set MeasureTheory Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- The 1-form `∑ χ k c x • w k (σ k x)`, with `w k` the weight of the loop `idx k` at `A`. -/
def gradientForm {N : ℕ} (L : ℝ) (q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M)
    (h : (Fin l → ℍ[ℝ]) → ℝ) (idx : Fin N → Fin l) (χ : Fin N → Fin 3 → M → ℝ)
    (σ : Fin N → M → ℝ × EuclideanSpace ℝ (Fin 2)) (A : Form M) : Form M :=
  fun c x => ∑ k, χ k c x • weightFun h (idx k) (loopArg e L q (idx k) A (σ k x))

/-- The form is smooth along affine families of connections. -/
theorem contMDiff_gradientForm_family {N : ℕ} (L : ℝ)
    {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k))
    {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h) {idx : Fin N → Fin l}
    {χ : Fin N → Fin 3 → M → ℝ} {σ : Fin N → M → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hχ : ∀ k c, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (χ k c))
    (hσ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (σ k)) {n : ℕ} {A : Form M}
    {b : Fin n → Form M} (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) (c : Fin 3) :
    ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : (Fin n → ℝ) × M =>
        gradientForm e L q h idx χ σ (A + ∑ k, p.1 k • b k) c p.2 := by
  simp only [gradientForm]
  refine contMDiff_finsetSum fun k _ => ?_
  have hW : ContDiff ℝ ∞ fun z : (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      weightFun h (idx k) (loopArg e L q (idx k) (A + ∑ i, z.1 i • b i) z.2) :=
    (contDiff_weightFun hh (idx k)).comp (contDiff_loopArg_family e hq L (idx k) hA hb)
  have hs : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3))
      𝓘(ℝ, (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2))) ∞
      fun p : (Fin n → ℝ) × M => (p.1, σ k p.2) :=
    contMDiff_fst.prodMk_space ((hσ k).comp contMDiff_snd)
  have hc : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : (Fin n → ℝ) × M => χ k c p.2 := (hχ k c).comp contMDiff_snd
  have hw := hW.comp_contMDiff hs
  exact hc.smul hw

/-- The form is a connection form. -/
theorem isConnection_gradientForm {N : ℕ} (L : ℝ)
    {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k))
    {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h) {idx : Fin N → Fin l}
    {χ : Fin N → Fin 3 → M → ℝ} {σ : Fin N → M → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hχ : ∀ k c, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (χ k c))
    (hσ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (σ k)) {A : Form M}
    (hA : IsConnection A) : IsConnection (gradientForm e L q h idx χ σ A) := fun c => by
  refine ⟨?_, fun x => ?_⟩
  · have h0 := (contMDiff_gradientForm_family e L hq hh (idx := idx) hχ hσ (n := 0)
      (b := Fin.elim0) hA (fun i => i.elim0) c).comp
      (f := fun x : M => ((fun i => i.elim0 : Fin 0 → ℝ), x))
      (contMDiff_const.prodMk contMDiff_id)
    simpa [Function.comp_def] using h0
  · exact Finset.sum_induction _ (fun v : ℍ[ℝ] => v.re = 0)
      (fun v w hv hw => by simp [hv, hw]) rfl fun k _ => by
        rw [Quaternion.re_smul, weightFun, Quaternion.re_neg, re_imPart, neg_zero, smul_zero]

/-- Cylinder functions are smooth on affine families of connections. -/
theorem CylinderData.contDiff_eval_family (D : CylinderData M) (L : ℝ) {n : ℕ} {A : Form M}
    {b : Fin n → Form M} (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) :
    ContDiff ℝ ∞ fun s : Fin n → ℝ => D.eval e (A + ∑ k, s k • b k) := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  set F : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
    D.h (loopHolonomy e L (fun k t => D.q k t.1 t.2) (A + ∑ k, p.1 k • b k) p.2) * D.μ p.2 with hF
  have hFc : ContDiff ℝ ∞ F :=
    (D.contDiff_h.comp (contDiff_loopHolonomy_family e L D.contMDiff_q hA hb)).mul
      (D.contDiff_μ.comp contDiff_snd)
  have hAs : ∀ s : Fin n → ℝ, IsConnection (A + ∑ k, s k • b k) := fun s a => by
    refine ⟨?_, fun x => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_fn]
      exact (hA a).1.add (contMDiff_finsetSum fun k _ =>
        (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s k)).smul (hb k a).1)
    · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Quaternion.re_add, (hA a).2 x]
      rw [zero_add]
      exact Finset.sum_induction _ (fun v : ℍ[ℝ] => v.re = 0)
        (fun v w hv hw => by simp [hv, hw]) rfl fun k _ => by simp [(hb k a).2 x]
  rw [funext fun s => D.eval_eq_loopHolonomy e L (hAs s)]
  exact PlaneIntegral.contDiff_integral hFc (isCompact_closedBall 0 1) fun s y hy => by
    rw [mem_closedBall_zero_iff, not_le] at hy
    simp [hF, hμ y (by linarith)]

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- **The density of a solid torus.**  Where the solid torus is an immersion, integrals over time
and disc are integrals over the manifold against finitely many smooth densities. -/
theorem exists_loop_density {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S)
    (himm : ∀ t ∈ S, Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q t))
    {V : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hVo : IsOpen V) (hSV : S ⊆ V)
    (hVb : Bornology.IsBounded V) :
    ∃ (n : ℕ) (c : Fin n → M → ℝ) (σ : Fin n → M → ℝ × EuclideanSpace ℝ (Fin 2)),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c k) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (σ k) ∧
        σ k '' tsupport (c k) ⊆ V ∧
        ∃ C, 0 ≤ C ∧ ∀ f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f → (∀ t, 0 ≤ f t) →
          ∫ x in tsupport (c k), f (σ k x) ∂Manifold.frameVolume e.toFun ≤ C * ∫ t in V, f t) ∧
      ∀ G : ℝ × EuclideanSpace ℝ (Fin 2) → M → ℝ, Continuous ↿G → (∀ t ∉ S, ∀ x, G t x = 0) →
        ∫ t, G t (q t) = ∫ x, ∑ k, c k x * G (σ k x) x ∂Manifold.frameVolume e.toFun := by
  set T : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp) with hT
  set ν := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar with hν
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : (Measure.map T ν).IsAddHaarMeasure := T.isAddHaarMeasure_map ν
  set κ := Measure.addHaarScalarFactor (Measure.map T ν)
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))
  have hκ : 0 < κ := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmap : Measure.map T ν = κ • (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hint : ∀ (g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      ∫ t, g (T t) ∂ν = (κ : ℝ) * ∫ t, g t := fun g => by
    have hm : ∫ t, g t ∂(Measure.map T ν) = ∫ t, g (T t) ∂ν :=
      (T.toHomeomorph.measurableEmbedding).integral_map g
    rw [← hm, hmap, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hD : ∀ t : EuclideanSpace ℝ (Fin 3), Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) T t) := fun t => by
    rw [mfderiv_eq_fderiv, T.fderiv]
    exact T.injective
  obtain ⟨n, c, σ, hcs, hG⟩ := Manifold.exists_pushforward_density e.isFrame
    (Φ := q ∘ T) (hq.comp (T.contDiff (n := ∞)).contMDiff) (S := T ⁻¹' S)
    (T.toHomeomorph.isCompact_preimage.2 hS) (fun t ht => by
      rw [mfderiv_comp t ((hq (T t)).mdifferentiableAt (by simp))
        ((T.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))]
      exact (himm (T t) ht).comp (hD t))
    (V := T ⁻¹' V) (hVo.preimage T.continuous) (preimage_mono hSV)
    (hVb.isCompact_closure.image T.symm.continuous |>.isBounded.subset (fun t ht =>
      ⟨T t, subset_closure ht, T.symm_apply_apply t⟩))
  refine ⟨n, fun k x => (κ : ℝ)⁻¹ * c k x, fun k x => T (σ k x), fun k => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (contMDiff_const (I' := 𝓘(ℝ, ℝ))).mul (hcs k).1
  · exact T.contDiff.contMDiff.comp (hcs k).2.1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hcs k).2.2.1 ⟨x, tsupport_mul_subset_right hx, rfl⟩
  · obtain ⟨C, hC0, hC⟩ := (hcs k).2.2.2
    have hsupp : tsupport (fun x => (κ : ℝ)⁻¹ * c k x) = tsupport (c k) := by
      simp [tsupport, Function.support, hκ.ne']
    refine ⟨C * κ, by positivity, fun f hf hf0 => ?_⟩
    rw [hsupp]
    refine (hC (f ∘ T) (hf.comp T.continuous) fun t => hf0 _).trans_eq ?_
    rw [mul_assoc, ← integral_indicator hVo.measurableSet,
      ← integral_indicator (hVo.preimage T.continuous).measurableSet, ← hint]
    rfl
  · intro G hGc hG0
    have h := hG (fun t x => G (T t) x)
      (hGc.comp ((T.continuous.comp continuous_fst).prodMk continuous_snd))
      fun t ht x => hG0 (T t) ht x
    simp only [Function.comp_apply] at h
    rw [hint fun t => G t (q t)] at h
    rw [← inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 hκ.ne') (∫ t, G t (q t)), h,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.mul_sum, mul_assoc]

/-- **The gradient of a cylinder function.**  For suitable fixed `χ` and `σ`, which map the
supports into a box over a smaller disc and do not enlarge integrals by more than a factor, the
gradient at every connection is the form `∑ χ k c x • w k (σ k x)`. -/
theorem CylinderData.exists_isGradient_gradientForm (D : CylinderData M) :
    ∃ (N : ℕ) (idx : Fin N → Fin D.l) (χ : Fin N → Fin 3 → M → ℝ)
      (σ : Fin N → M → ℝ × EuclideanSpace ℝ (Fin 2)) (r : ℝ), r < 1 ∧ 0 < r ∧
      (∀ k c, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (χ k c)) ∧
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (σ k)) ∧
      (∀ k c, σ k '' tsupport (χ k c) ⊆
        Icc (-(2 * Real.pi + 1)) (2 * Real.pi + 1) ×ˢ Metric.closedBall 0 r) ∧
      (∀ k c, ∃ C, 0 ≤ C ∧ ∀ f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f →
        (∀ t, 0 ≤ f t) → ∫ x in tsupport (χ k c), f (σ k x) ∂Manifold.frameVolume e.toFun ≤
          C * ∫ t in Icc (-(2 * Real.pi + 1)) (2 * Real.pi + 1) ×ˢ Metric.closedBall 0 r, f t) ∧
      ∀ A, IsConnection A → IsGradient e (D.eval e) A
        (gradientForm e (2 * Real.pi + 2) (fun k t => D.q k t.1 t.2) D.h idx χ σ A) := by
  classical
  set L := 2 * Real.pi + 2 with hLdef
  set q : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k t => D.q k t.1 t.2 with hqdef
  have hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) := D.contMDiff_q
  obtain ⟨η₀, hη₀, hbase₀⟩ := D.base_q
  obtain ⟨r₀, hr₀, hμ⟩ := D.support_μ
  set η := min (η₀ / 2) 1 with hηdef
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hbase : ∀ j j' τ y, |τ| ≤ 2 * η → ‖y‖ ≤ 1 → D.q j τ y = D.q j' τ y := fun j j' τ y hτ =>
    hbase₀ j j' τ y (hτ.trans (by linarith [min_le_left (η₀ / 2) (1 : ℝ)]))
  have hπ := Real.two_le_pi
  set r₁ := max r₀ 0
  set r := (1 + r₁) / 2 with hrdef
  have hr₁ : r₁ < 1 := max_lt hr₀ one_pos
  have hr₁' : (0 : ℝ) ≤ r₁ := le_max_right _ _
  set S := Icc (-η) (2 * Real.pi) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ with hS
  set V := Ioo (-(2 * Real.pi + 1)) (2 * Real.pi + 1) ×ˢ
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r with hV
  have hSV : S ⊆ V := Set.prod_mono
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (Metric.closedBall_subset_ball (by rw [hrdef]; linarith))
  choose n c σ hcs hG using fun j => exists_loop_density e (hq j)
    (isCompact_Icc.prod (isCompact_closedBall 0 r₁) : IsCompact S)
    (fun t ht => D.immersion_q j t.1 t.2 (by
      have := ht.2
      rw [mem_closedBall_zero_iff] at this
      linarith))
    ((isOpen_Ioo.prod Metric.isOpen_ball : IsOpen V)) hSV
    ((Metric.isBounded_Ioo _ _).prod Metric.isBounded_ball)
  set φ := Fintype.equivFin (Σ j : Fin D.l, Fin (n j))
  set coef : Fin D.l → Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun j a t =>
    timeCut η t.1 * D.μ t.2 * loopSpeed e (q j) a t with hcoef
  have hcoefc : ∀ j a, ContDiff ℝ ∞ (coef j a) := fun j a =>
    (((contDiff_timeCut η).comp contDiff_fst).mul (D.contDiff_μ.comp contDiff_snd)).mul
      (contDiff_loopSpeed e (hq j) a)
  refine ⟨_, fun k => (φ.symm k).1,
    fun k a x =>
      c (φ.symm k).1 (φ.symm k).2 x * coef (φ.symm k).1 a (σ (φ.symm k).1 (φ.symm k).2 x),
    fun k => σ (φ.symm k).1 (φ.symm k).2, r, by rw [hrdef]; linarith, by rw [hrdef]; linarith,
    fun k a => (hcs _ _).1.mul ((hcoefc _ a).contMDiff.comp (hcs _ _).2.1),
    fun k => (hcs _ _).2.1, fun k a => ?_, fun k a => ?_, fun A hA => ?_⟩
  · exact ((image_mono tsupport_mul_subset_left).trans (hcs _ _).2.2.1).trans
      (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  · obtain ⟨C, hC0, hC⟩ := (hcs (φ.symm k).1 (φ.symm k).2).2.2.2
    have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
    refine ⟨C, hC0, fun f hf hf0 => ?_⟩
    refine le_trans (setIntegral_mono_set ?_ (ae_of_all _ fun x => hf0 _)
      tsupport_mul_subset_left.eventuallyLE) ((hC f hf hf0).trans
        (mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_ (ae_of_all _ hf0)
          (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall).eventuallyLE) hC0))
    · exact ((hf.comp (hcs _ _).2.1.continuous).continuousOn.integrableOn_compact
        (isClosed_tsupport _).isCompact)
    · exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 r))
  refine ⟨isConnection_gradientForm e L hq D.contDiff_h
    (fun k a => (hcs _ _).1.mul ((hcoefc _ a).contMDiff.comp (hcs _ _).2.1))
    (fun k => (hcs _ _).2.1) hA, fun b hb _ => ?_⟩
  refine (hasDerivAt_eval_eq_integral e D (L := L) hη (by linarith) hbase
    (by linarith) hA hb).congr_deriv ?_
  set W : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun j t =>
    weightFun D.h j (loopArg e L q j A t) with hW
  have hWc : ∀ j, Continuous (W j) := fun j => by
    have h := (contDiff_loopArg_family e hq L j (n := 0) hA (b := Fin.elim0)
      fun i => i.elim0).comp
      (f := fun t : ℝ × EuclideanSpace ℝ (Fin 2) => ((fun i => i.elim0 : Fin 0 → ℝ), t))
      (contDiff_const.prodMk contDiff_id)
    simpa [Function.comp_def, hW] using ((contDiff_weightFun D.contDiff_h j).comp h).continuous
  set G : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → M → ℝ := fun j t x =>
    ∑ a, coef j a t * ⟪W j t, b a x⟫ with hGdef
  have hGc : ∀ j, Continuous ↿(G j) := fun j => by
    change Continuous fun p : (ℝ × EuclideanSpace ℝ (Fin 2)) × M => G j p.1 p.2
    simp only [hGdef]
    exact continuous_finsetSum _ fun a _ => ((hcoefc j a).continuous.comp continuous_fst).mul
      (((hWc j).comp continuous_fst).inner ((hb a).1.continuous.comp continuous_snd))
  have hG0 : ∀ j, ∀ t ∉ S, ∀ x, G j t x = 0 := fun j t ht x => by
    rw [hS, mem_prod, not_and_or, mem_closedBall_zero_iff, not_le] at ht
    rcases ht with ht | ht
    · simp [hGdef, hcoef, timeCut_eq_zero hη ht]
    · simp [hGdef, hcoef, hμ t.2 ((le_max_left r₀ 0).trans ht.le)]
  have hpair : ∀ j t, timeCut η t.1 * D.μ t.2 * ⟪W j t, loopPullback e (q j) b t⟫ =
      G j t (q j t) := fun j t => by
    simp only [hGdef, hcoef, loopPullback, inner_sum, real_inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  change ∑ j, ∫ t, timeCut η t.1 * D.μ t.2 * ⟪W j t, loopPullback e (q j) b t⟫ = _
  simp only [hpair, fun j => hG j (G j) (hGc j) (hG0 j)]
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hcont : ∀ j, Continuous fun x => ∑ k, c j k x * G j (σ j k x) x := fun j =>
    continuous_finsetSum _ fun k _ => ((hcs j k).1.continuous.mul ((hGc j).comp
      ((hcs j k).2.1.continuous.prodMk continuous_id)))
  rw [← integral_finsetSum _ fun j _ => (hcont j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gradientForm, sum_inner, real_inner_smul_left, hGdef, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  refine (Fintype.sum_sigma (fun p : Σ j : Fin D.l, Fin (n j) =>
    ∑ a, c p.1 p.2 x * (coef p.1 a (σ p.1 p.2 x) * ⟪W p.1 (σ p.1 p.2 x), b a x⟫))).symm.trans
      ((φ.symm.sum_comp _).symm.trans ?_)
  simp only [hW, mul_assoc]

end InstantonFloer.Closed
