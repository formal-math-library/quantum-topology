/-
The norms of a section over the cylinder in different charts of a bifold.
-/
import Canon.Lemmas.Calculus.SecondFactorChange
import Canon.Lemmas.GaugeAnalysis.BifoldPositive
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CompactCovers
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Norms in different charts

The values of a section over the cylinder in one chart are given by its values in another one, by a
smooth change of the points and of the frames.  So the norms over compact parts of charts that cover
the support of a section bound its norm over each compact part of a chart.

## Main results

* `InstantonFloer.Admissible.exists_normSq_le_sum`: this bound.
* `InstantonFloer.Admissible.exists_totalNormSq_le`: the norms of two covers.
* `InstantonFloer.Admissible.tendsToIn_iff_of_mem`: one cover is enough.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- The change of the values of a pair by a rotation `T` of the frames and a Jacobian matrix `J`. -/
def valueChange (T : End3) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (star T * a.1 * T, fun μ => star T * (∑ ν, J ν μ • a.2 ν) * T)
      map_add' := fun a b => by
        refine Prod.ext ?_ (funext fun μ => ?_)
        · simp only [Prod.fst_add, mul_add, add_mul]
        · simp only [Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, mul_add, add_mul]
      map_smul' := fun c a => by
        refine Prod.ext ?_ (funext fun μ => ?_)
        · simp only [Prod.smul_fst, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, mul_smul_comm,
            smul_mul_assoc, RingHom.id_apply] }

theorem valueChange_apply (T : End3) (J : Matrix (Fin 3) (Fin 3) ℝ) (a : End3 × (Fin 3 → End3)) :
    valueChange T J a = (star T * a.1 * T, fun μ => star T * (∑ ν, J ν μ • a.2 ν) * T) :=
  rfl

/-- The change of the values depends smoothly on the rotation and the matrix. -/
theorem contDiffOn_valueChange {U : Set (Coord 3)} {T : Coord 3 → End3}
    (hT : ContDiffOn ℝ ∞ T U) {J : Coord 3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : ∀ ν μ, ContDiffOn ℝ ∞ (fun r => J r ν μ) U) :
    ContDiffOn ℝ ∞ (fun r => valueChange (T r) (J r)) U := by
  refine contDiffOn_clm_apply.2 fun a => ?_
  simp only [valueChange_apply]
  have hs : ContDiffOn ℝ ∞ (fun r => star (T r)) U := (starL' ℝ).contDiff.comp_contDiffOn hT
  exact ((hs.mul contDiffOn_const).mul hT).prodMk (contDiffOn_pi.2 fun μ =>
    (hs.mul (ContDiffOn.sum fun ν _ => (hJ ν μ).smul contDiffOn_const)).mul hT)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  (P : BifoldBundle A) {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}

/-- The Jacobian matrix of a change of charts is smooth. -/
theorem contDiffOn_jacobian (h : A.IsLift i j U ψ) (ν μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun r => jacobian ψ r ν μ) U := by
  simp only [jacobian, Matrix.of_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
    ((h.2.2.2.1.fderiv_of_isOpen h.1 (by simp)).clm_apply contDiffOn_const)

/-- **The values in another chart** depend smoothly and linearly on the values in the first one. -/
theorem exists_eq_valueChange (h : A.IsLift i j U ψ) :
    ∃ T : Coord 3 → End3, ContDiffOn ℝ ∞ T U ∧
      (∀ r ∈ U, IsFree (A.axes i) r → T r = P.transition i j r (ψ r)) ∧
        ∀ w : FramePair A, P.IsZeroForm w.1 → P.IsOneForm w.2 → ∀ r ∈ U, (w.1 i r, w.2 i r) =
          valueChange (T r) (jacobian ψ r) (w.1 j (ψ r), w.2 j (ψ r)) := by
  obtain ⟨T, hT, hTe⟩ := P.exists_extension i j U ψ h
  have hψ := h.2.2.2.1
  refine ⟨T, hT, hTe, fun w h0 h1 r hr => ?_⟩
  have hw (l : A.Index) : ContDiffOn ℝ ∞ (fun y => (w.1 l y, w.2 l y)) (A.domain l) :=
    (h0.1 l).prodMk (contDiffOn_pi.2 fun μ => h1.1 l μ)
  have hwj : ContDiffOn ℝ ∞ (fun y => (w.1 j (ψ y), w.2 j (ψ y))) U := (hw j).comp hψ h.2.2.1
  have hL := (contDiffOn_valueChange hT (contDiffOn_jacobian h)).clm_apply hwj
  -- both sides are continuous and agree at the free points
  refine tendsto_nhds_unique_of_frequently_eq
    ((hw i).continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds (h.2.1 hr)))
    (hL.continuousOn.continuousAt (h.1.mem_nhds hr)) ?_
  refine (mem_closure_iff_frequently.1 (GaugeAnalysis.mem_closure_isFree (T := A.axes i) h.1 hr)).mono
    fun y hy => ?_
  have hf := (FurtherProofs.Orbifold.Official.isFree_iff_of_isLift h hy.1).2 hy.2
  have hR := (P.isRotation i j y (ψ y) ⟨h.2.1 hy.1, hy.2⟩ ⟨h.2.2.1 hy.1, hf⟩
    (h.2.2.2.2 y hy.1).symm).1
  rw [← hTe y hy.1 hy.2] at hR
  have e0 := h0.2.2.2 i j U ψ h y hy.1 hy.2
  have e1 := h1.2.2.2 i j U ψ h y hy.1 hy.2
  rw [← hTe y hy.1 hy.2] at e0
  simp only [← hTe y hy.1 hy.2] at e1
  rw [valueChange_apply]
  refine Prod.ext ?_ (funext fun μ => ?_)
  · show w.1 i y = star (T y) * w.1 j (ψ y) * T y
    rw [mul_assoc, e0, ← mul_assoc, hR, one_mul]
  · show w.2 i y μ = star (T y) * (∑ ν, jacobian ψ y ν μ • w.2 j (ψ y) ν) * T y
    rw [mul_assoc, e1 μ, ← mul_assoc, hR, one_mul]

private theorem measurableSet_inter_preimage {V B : Set (Coord 3)} (hV : IsOpen V)
    (hψ : ContinuousOn ψ V) (hB : IsClosed B) : MeasurableSet (V ∩ ψ ⁻¹' B) := by
  convert hV.measurableSet.diff (hψ.isOpen_inter_preimage hV hB.isOpen_compl).measurableSet using 1
  ext y
  simp +contextual

/-- **The change of variables** in integrals near a point: a change of charts `ψ` changes them at
most by a factor. -/
theorem exists_setLIntegral_comp_le (h : A.IsLift i j U ψ) {x : Coord 3} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ (f : ℝ × Coord 3 → ENNReal)
      (B : Set (Coord 3)), IsClosed B → ∫⁻ p in univ ×ˢ (V ∩ ψ ⁻¹' B), f (p.1, ψ p.2) ≤
        c * ∫⁻ p in univ ×ˢ B, f p := by
  have hψ := h.2.2.2.1
  obtain ⟨W, θ, hθ, hxW, hθx, -, e⟩ := h.exists_inverse hx
  have hd (y : Coord 3) (hy : y ∈ U) : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
    ((hψ.contDiffAt (h.1.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h0 : 0 < |(fderiv ℝ ψ x).det| := by
    have h1 : HasFDerivAt θ (fderiv ℝ θ (ψ x)) (ψ x) :=
      ((hθ.2.2.2.1.contDiffAt (hθ.1.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt
    have h2 : (fderiv ℝ θ (ψ x)).comp (fderiv ℝ ψ x) = ContinuousLinearMap.id ℝ (Coord 3) :=
      (h1.comp x (hd x hx)).unique ((hasFDerivAt_id x).congr_of_eventuallyEq e)
    have h3 : LinearMap.det ((fderiv ℝ θ (ψ x)).toLinearMap ∘ₗ (fderiv ℝ ψ x).toLinearMap) = 1 :=
      (congrArg (fun L : Coord 3 →L[ℝ] Coord 3 => LinearMap.det L.toLinearMap) h2).trans
        LinearMap.det_id
    rw [LinearMap.det_comp] at h3
    exact abs_pos.2 (right_ne_zero_of_mul_eq_one h3)
  have hc : ContinuousAt (fun y => |(fderiv ℝ ψ y).det|) x :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hψ.continuousOn_fderiv_of_isOpen h.1 (by simp)).continuousAt (h.1.mem_nhds hx))).abs
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem (h.1.mem_nhds hx)
    (e.and (hc.eventually_const_lt (half_lt_self h0))))
  set a := |(fderiv ℝ ψ x).det| / 2
  have ha : 0 < a := half_pos h0
  refine ⟨V, hVo, hxV, fun y hy => (hV hy).1, (ENNReal.ofReal a)⁻¹,
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ha).ne', fun f B hB => ?_⟩
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ (V ∩ ψ ⁻¹' B)) := MeasurableSet.univ.prod
    (measurableSet_inter_preimage hVo (hψ.continuousOn.mono fun y hy => (hV hy).1) hB)
  have hD (p : ℝ × Coord 3) (hp : p ∈ (univ : Set ℝ) ×ˢ (V ∩ ψ ⁻¹' B)) :
      HasFDerivWithinAt (fun q : ℝ × Coord 3 => (q.1, ψ q.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ p.2)) (univ ×ˢ (V ∩ ψ ⁻¹' B)) p :=
    ((hasFDerivAt_id p.1).prodMap p (hd p.2 (hV hp.2.1).1)).hasFDerivWithinAt
  have hi : InjOn (fun q : ℝ × Coord 3 => (q.1, ψ q.2)) (univ ×ˢ (V ∩ ψ ⁻¹' B)) :=
    fun p hp q hq hpq => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      exact Prod.ext h1 ((hV hp.2.1).2.1.symm.trans ((congrArg θ h2).trans (hV hq.2.1).2.1))
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    ((volume : Measure ℝ).prod (volume : Measure (Coord 3))) hs hD hi f
  calc ∫⁻ p in univ ×ˢ (V ∩ ψ ⁻¹' B), f (p.1, ψ p.2)
      ≤ ∫⁻ p in univ ×ˢ (V ∩ ψ ⁻¹' B), (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal
          |((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ p.2)).det| * f (p.1, ψ p.2)) := by
        refine setLIntegral_mono' hs fun p hp => ?_
        have h1 : ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ p.2)).det =
            (fderiv ℝ ψ p.2).det :=
          (LinearMap.det_prodMap LinearMap.id (fderiv ℝ ψ p.2).toLinearMap).trans (by
            rw [LinearMap.det_id, one_mul])
        rw [h1, ← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hV hp.2.1).2.2.le) _
    _ = (ENNReal.ofReal a)⁻¹ * ∫⁻ p in (fun q : ℝ × Coord 3 => (q.1, ψ q.2)) ''
          (univ ×ˢ (V ∩ ψ ⁻¹' B)), f p := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ha).ne')]
        exact congrArg _ key.symm
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono_set ?_) _
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨mem_univ _, hp.2.2⟩

/-- **The norm near a point** of a chart, where the section comes from a compact part of another
chart. -/
theorem exists_lintegral_le_normSq (h : A.IsLift i j U ψ) {x : Coord 3} (hx : x ∈ U)
    {B : Set (Coord 3)} (hB : IsCompact B) (hBj : B ⊆ A.domain j) (ε : ℝ) (k : ℕ) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ u : ℝ → FramePair A,
      (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) →
      (∀ l, ContDiffOn ℝ ∞ (valueAt u l) (univ ×ˢ A.domain l)) → ∀ m ≤ k,
        ∫⁻ p in univ ×ˢ (V ∩ ψ ⁻¹' B), ‖iteratedFDeriv ℝ m
          (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2 ≤
            c * normSq ε k j B u := by
  obtain ⟨V, hVo, hxV, hVU, c, hc, key⟩ := exists_setLIntegral_comp_le h hx
  obtain ⟨T, hT, -, hTu⟩ := exists_eq_valueChange P h
  have hψ := h.2.2.2.1
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hxV)
  choose a ha ha' using fun m => (isCompact_closedBall x r).exists_norm_iteratedFDeriv_change_le
    h.1 (hrV.trans hVU) (A.isOpen_domain j) hψ h.2.2.1
      (contDiffOn_valueChange hT (contDiffOn_jacobian h)) m
  set b := ∑ m ∈ Finset.range (k + 1), a m
  have hb {m : ℕ} (hm : m ≤ k) : a m ≤ b :=
    Finset.single_le_sum (fun m _ => ha m) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    ENNReal.ofReal (b ^ 2 * (k + 1)) * c, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc,
    fun u hu hs m hm => ?_⟩
  let f (q : ℝ × Coord 3) := Real.exp (ε * q.1) • valueAt u j q
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ A.domain j) :=
    ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop) (hs j)
  let G (q : ℝ × Coord 3) := ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l f q‖ₑ ^ 2
  have h1 (p : ℝ × Coord 3) (hp : p.2 ∈ Metric.ball x r) : ‖iteratedFDeriv ℝ m
      (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2 ≤
        ENNReal.ofReal (b ^ 2 * (k + 1)) * G (p.1, ψ p.2) := by
    have hp' := Metric.ball_subset_closedBall hp
    have e : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) =ᶠ[𝓝 p]
        fun q => valueChange (T q.2) (jacobian ψ q.2) (f (q.1, ψ q.2)) := by
      filter_upwards [(isOpen_univ.prod h.1).mem_nhds ⟨mem_univ p.1, hVU (hrV hp')⟩] with q hq
      show _ = valueChange (T q.2) (jacobian ψ q.2) (Real.exp (ε * q.1) • valueAt u j (q.1, ψ q.2))
      rw [map_smul]
      exact congrArg _ (hTu (u q.1) (hu q.1).1 (hu q.1).2 q.2 hq.2)
    have h2 : ‖iteratedFDeriv ℝ m
        (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ ≤
          b * ∑ l ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ l f (p.1, ψ p.2)‖ := by
      rw [(e.iteratedFDeriv ℝ m).self_of_nhds]
      refine (ha' m f hf p ⟨mem_univ _, hp'⟩).trans (mul_le_mul (hb hm)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
          fun _ _ _ => norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            ((ha m).trans (hb hm)))
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
      (f := fun l => ‖iteratedFDeriv ℝ l f (p.1, ψ p.2)‖)
    have e' (l : ℕ) : ‖iteratedFDeriv ℝ l f (p.1, ψ p.2)‖ₑ ^ 2 =
        ENNReal.ofReal (‖iteratedFDeriv ℝ l f (p.1, ψ p.2)‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [G, e']
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_)
    rw [Finset.card_range] at h3
    push_cast at h3
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
  have hV : MeasurableSet ((univ : Set ℝ) ×ˢ (Metric.ball x r ∩ ψ ⁻¹' B)) :=
    MeasurableSet.univ.prod (measurableSet_inter_preimage Metric.isOpen_ball (hψ.continuousOn.mono
      fun y hy => hVU (hrV (Metric.ball_subset_closedBall hy))) hB.isClosed)
  calc _ ≤ ∫⁻ p in univ ×ˢ (Metric.ball x r ∩ ψ ⁻¹' B),
        ENNReal.ofReal (b ^ 2 * (k + 1)) * G (p.1, ψ p.2) :=
        setLIntegral_mono' hV fun p hp => h1 p hp.2.1
    _ = ENNReal.ofReal (b ^ 2 * (k + 1)) * ∫⁻ p in univ ×ˢ (Metric.ball x r ∩ ψ ⁻¹' B),
        G (p.1, ψ p.2) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (b ^ 2 * (k + 1)) * (c * ∫⁻ p in univ ×ˢ B, G p) :=
        mul_le_mul_right ((lintegral_mono_set (prod_mono_right (inter_subset_inter_left _
          (Metric.ball_subset_closedBall.trans hrV)))).trans (key G B hB.isClosed)) _
    _ = _ := by
        rw [← mul_assoc, lintegral_finsetSum' _ fun l _ => ?_]
        · rfl
        · exact ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
            ((ContinuousOn.continuousOn_iteratedFDeriv hf (isOpen_univ.prod (A.isOpen_domain j))
              (k := l) (by exact_mod_cast le_top)).mono (prod_mono_right hBj)))).aemeasurable
                (MeasurableSet.univ.prod hB.measurableSet)

/-- **Norms in different charts**: the norm of a smooth section over a compact part of a chart is
bounded by its norms over compact parts of charts that cover its support. -/
theorem exists_normSq_le_sum [T2Space M] {s : Finset A.Index} {B : A.Index → Set (Coord 3)}
    (hB : ∀ l ∈ s, IsCompact (B l) ∧ B l ⊆ A.domain l) {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) (ε : ℝ) (k : ℕ) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ u : ℝ → FramePair A,
      (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) →
      (∀ l, ContDiffOn ℝ ∞ (valueAt u l) (univ ×ˢ A.domain l)) →
      (∀ t, ∀ x ∈ A.domain i, A.chart i x ∉ ⋃ l ∈ s, A.chart l '' B l → valueAt u i (t, x) = 0) →
        normSq ε k i C u ≤ c * ∑ l ∈ s, normSq ε k l (B l) u := by
  let Q (D : Set (Coord 3)) : Prop := ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ u : ℝ → FramePair A,
    (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) →
    (∀ l, ContDiffOn ℝ ∞ (valueAt u l) (univ ×ˢ A.domain l)) →
    (∀ t, ∀ x ∈ A.domain i, A.chart i x ∉ ⋃ l ∈ s, A.chart l '' B l → valueAt u i (t, x) = 0) →
      ∀ m ≤ k, ∫⁻ p in univ ×ˢ D, ‖iteratedFDeriv ℝ m
        (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2 ≤
          c * ∑ l ∈ s, normSq ε k l (B l) u
  have h0 : Q ∅ := ⟨0, ENNReal.zero_ne_top, fun u _ _ _ m _ => by simp⟩
  have hmono {D D' : Set (Coord 3)} (h : D ⊆ D') (hD : Q D') : Q D := by
    obtain ⟨c, hc, h'⟩ := hD
    exact ⟨c, hc, fun u h1 h2 h3 m hm =>
      (lintegral_mono_set (prod_mono_right h)).trans (h' u h1 h2 h3 m hm)⟩
  have hunion {D D' : Set (Coord 3)} (hD : Q D) (hD' : Q D') : Q (D ∪ D') := by
    obtain ⟨c, hc, h⟩ := hD
    obtain ⟨c', hc', h'⟩ := hD'
    refine ⟨c + c', ENNReal.add_ne_top.2 ⟨hc, hc'⟩, fun u h1 h2 h3 m hm => ?_⟩
    rw [prod_union, add_mul]
    exact (lintegral_union_le _ _ _).trans (add_le_add (h u h1 h2 h3 m hm) (h' u h1 h2 h3 m hm))
  have hbUnion {ι : Type} (T : Finset ι) {D : ι → Set (Coord 3)} (hD : ∀ a ∈ T, Q (D a)) :
      Q (⋃ a ∈ T, D a) := by
    classical
    induction T using Finset.induction_on with
    | empty => simpa using h0
    | insert a T _ ih =>
      rw [Finset.set_biUnion_insert]
      exact hunion (hD a (Finset.mem_insert_self a T))
        (ih fun b hb => hD b (Finset.mem_insert_of_mem hb))
  suffices h : Q C by
    obtain ⟨c, hc, h⟩ := h
    refine ⟨(k + 1) * c, ENNReal.mul_ne_top (by finiteness) hc, fun u h1 h2 h3 => ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ _ fun m hm => h u h1 h2 h3 m
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul, mul_assoc]
    push_cast
    rfl
  refine hC.induction_on h0 (fun _ _ => hmono) (fun _ _ => hunion) fun x hx => ?_
  have hcl (l : A.Index) (hl : l ∈ s) : IsClosed (A.chart l '' B l) :=
    ((hB l hl).1.image_of_continuousOn ((A.continuousOn_chart l).mono (hB l hl).2)).isClosed
  -- off the compact parts the section is zero
  have hZ : Q (A.domain i ∩ A.chart i ⁻¹' (⋃ l ∈ s, A.chart l '' B l)ᶜ) := by
    have ho := (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i)
      (s.finite_toSet.isClosed_biUnion hcl).isOpen_compl
    refine ⟨0, ENNReal.zero_ne_top, fun u _ _ h3 m _ => ?_⟩
    rw [zero_mul]
    refine (setLIntegral_congr_fun (g := fun _ => 0) (MeasurableSet.univ.prod ho.measurableSet)
      fun p hp => ?_).trans_le (by simp)
    have e : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_univ.prod ho).mem_nhds hp] with q hq
      rw [h3 q.1 q.2 hq.2.1 hq.2.2, smul_zero]
    show ‖iteratedFDeriv ℝ m (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ₑ ^ 2 = 0
    rw [(e.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_fun_zero]
    simp
  have key (l : A.Index) (hl : l ∈ s) :
      ∃ N ∈ 𝓝 x, Q (N ∩ (A.domain i ∩ A.chart i ⁻¹' (A.chart l '' B l))) := by
    by_cases hxl : A.chart i x ∈ A.chart l '' B l
    · obtain ⟨y, hy, hxy⟩ := hxl
      obtain ⟨U, ψ, hU, hxU, hUi, -, hψ⟩ := A.exists_lift i l x (hCi hx) y ((hB l hl).2 hy) hxy.symm
      have h : A.IsLift i l U ψ := ⟨hU, hUi, hψ⟩
      choose V hVo hxV c hc hV using fun σ : signGroup (A.axes l) => exists_lintegral_le_normSq P
        ((GaugeAnalysis.isLift_signAct l σ.2).comp h) (x := x) ⟨hxU, h.2.2.1 hxU⟩ (hB l hl).1
          (hB l hl).2 ε k
      have hQ (σ : signGroup (A.axes l)) : Q (V σ ∩ (signAct σ ∘ ψ) ⁻¹' B l) :=
        ⟨c σ, hc σ, fun u h1 h2 _ m hm => (hV σ u h1 h2 m hm).trans (mul_le_mul_right
          (Finset.single_le_sum (f := fun l => normSq ε k l (B l) u) (fun _ _ => zero_le) hl) _)⟩
      let _ := Fintype.ofFinite (signGroup (A.axes l))
      refine ⟨U ∩ ⋂ σ, V σ, inter_mem (hU.mem_nhds hxU) (iInter_mem.2 fun σ =>
        (hVo σ).mem_nhds (hxV σ)), hmono ?_ (hbUnion Finset.univ fun σ _ => hQ σ)⟩
      -- a point over the compact part comes from it by a sign change
      rintro r ⟨⟨hrU, hrV⟩, -, b, hb, hbr⟩
      obtain ⟨σ, hσ, rfl⟩ := (A.chart_eq_iff l (ψ r) (h.2.2.1 hrU) b ((hB l hl).2 hb)).1
        ((h.2.2.2.2 r hrU).trans hbr.symm)
      exact mem_iUnion₂.2 ⟨⟨σ, hσ⟩, Finset.mem_univ _, mem_iInter.1 hrV _, hb⟩
    · exact ⟨_, ((A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i)
        (hcl l hl).isOpen_compl).mem_nhds ⟨hCi hx, hxl⟩, hmono (fun r hr => hr.1.2 hr.2.2) h0⟩
  choose! N hN hNQ using key
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem ((A.isOpen_domain i).mem_nhds (hCi hx))
    ((Filter.biInter_finset_mem s).2 hN)), hmono (fun r hr => ?_) (hunion hZ (hbUnion s hNQ))⟩
  by_cases h : A.chart i r ∈ ⋃ l ∈ s, A.chart l '' B l
  · obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
    exact .inr (mem_iUnion₂.2 ⟨l, hl, mem_iInter₂.1 hr.2 l hl, hr.1, h⟩)
  · exact .inl ⟨hr.1, h⟩

variable {P} {ε : ℝ} {k : ℕ}

/-- **The norms of two covers** are equivalent on smooth sections. -/
theorem exists_totalNormSq_le [T2Space M] (P : BifoldBundle A)
    {K K' : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A)
    (hK' : K' ∈ compactCovers A) (ε : ℝ) (k : ℕ) : ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ φ ∈ testSections P,
      totalNormSq K ε k φ ≤ c * totalNormSq K' ε k φ := by
  have h (i : A.Index) (hi : i ∈ K.1) :=
    exists_normSq_le_sum P (s := K'.1) hK'.1 (hK.1 i hi).1 (hK.1 i hi).2 ε k
  choose! c hc h using h
  refine ⟨∑ i ∈ K.1, c i, ENNReal.sum_ne_top.2 hc, fun φ hφ => ?_⟩
  rw [totalNormSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => h i hi φ hφ.1 hφ.2.1 fun t x _ hx => absurd ?_ hx
  obtain ⟨l, hl, y, hy, e⟩ := hK'.2 (A.chart i x)
  exact mem_iUnion₂.2 ⟨l, hl, y, hy, e⟩

/-- **One cover is enough** for the limits of smooth sections. -/
theorem tendsToIn_iff_of_mem [T2Space M] {K : Finset A.Index × (A.Index → Set (Coord 3))}
    (hK : K ∈ compactCovers A) {φ : ℕ → ℝ → FramePair A} (hφ : ∀ n, φ n ∈ testSections P)
    {u : ℝ → FramePair A} : TendsToIn ε k φ u ↔
      (∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt u i p))) ∧
        Tendsto (fun n : ℕ × ℕ => totalNormSq K ε k (φ n.1 - φ n.2)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.1, h.2.2 K hK⟩, fun h => ⟨h.1, ⟨K, hK⟩, fun K' hK' => ?_⟩⟩
  obtain ⟨c, hc, hn⟩ := exists_totalNormSq_le P hK' hK ε k
  have h1 := ENNReal.Tendsto.const_mul h.2 (.inr hc)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => hn _ ⟨fun t => (GaugeAnalysis.pairForms P).sub_mem ((hφ n.1).1 t) ((hφ n.2).1 t),
      fun i => ((hφ n.1).2.1 i).sub ((hφ n.2).2.1 i), ?_⟩
  obtain ⟨R, hR⟩ := (hφ n.1).2.2
  obtain ⟨R', hR'⟩ := (hφ n.2).2.2
  refine ⟨max R R', fun t ht => ?_⟩
  rw [Pi.sub_apply, hR t ((le_max_left _ _).trans_lt ht), hR' t ((le_max_right _ _).trans_lt ht),
    sub_zero]

end InstantonFloer.Admissible
