/-
Gauge transformations between bounded pairs act on paths of fields with bounded norm.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms

/-!
# Gauge transformations between bounded pairs

A gauge transformation `g` solves `eᵢ g = i aᵢ g`, where `a` is its one-form.  So multiplication by
`g` is bounded in `L²_k` by a constant that depends only on the norm of `a` in `L²_k`.  If `g` moves
a bounded pair to a bounded pair, `a` is bounded.

## Main results

* `FurtherProofs.MonopoleKnot.exists_jetNorm_bilin_le_of_gaugeShift`: products with gauge
  transformations.
* `FurtherProofs.MonopoleKnot.exists_pathNormNat_turnField_le`: the action on paths.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

section Products

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W]

include he

/-- A product is bounded by the next order of the factors. -/
theorem exists_jetNorm_bilin_le_next (β : V →L[ℝ] V' →L[ℝ] W) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ∀ g : Y → V', ContMDiff (𝓡 3) 𝓘(ℝ, V') ∞ g →
      jetNorm e m (fun y => β (f y) (g y)) ≤ C * (jetNorm e (m + 1) f * jetNorm e (m + 1) g) := by
  induction m with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_l4Norm_le (V := V) he finrank_euclideanSpace_fin
    obtain ⟨C', hC', h'⟩ := exists_l4Norm_le (V := V') he finrank_euclideanSpace_fin
    refine ⟨‖β‖ * (C * C'), by positivity, fun f hf g hg => ?_⟩
    refine (meanNorm_bilin_le_four he β hf.continuous hg.continuous).trans ?_
    rw [mul_assoc, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h f hf).1 (h' g hg).1 (l4Norm_nonneg _)
      (mul_nonneg hC (jetNorm_nonneg _ _))) (norm_nonneg β)
  | succ m ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨7 * C, by positivity, fun f hf g hg => ?_⟩
    have h1 {a b : ℝ} (ha : a ≤ jetNorm e (m + 2) f) (hb : b ≤ jetNorm e (m + 2) g) (hb0 : 0 ≤ b) :
        C * (a * b) ≤ C * (jetNorm e (m + 2) f * jetNorm e (m + 2) g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb hb0 (jetNorm_nonneg _ _)) hC
    have h2 (i : Fin 3) : jetNorm e m (frameDeriv e i fun y => β (f y) (g y)) ≤
        2 * (C * (jetNorm e (m + 2) f * jetNorm e (m + 2) g)) := by
      have hfi := contMDiff_frameDeriv' he i hf
      have hgi := contMDiff_frameDeriv' he i hg
      rw [frameDeriv_bilin' β hf hg, two_mul]
      exact (jetNorm_add_le he m (contMDiff_bilin β hfi hg) (contMDiff_bilin β hf hgi)).trans
        (add_le_add ((h _ hfi g hg).trans (h1 (jetNorm_frameDeriv_le _ f i)
          (jetNorm_mono (Nat.le_succ _) g) (jetNorm_nonneg _ _))) ((h f hf _ hgi).trans (h1
            (jetNorm_mono (Nat.le_succ _) f) (jetNorm_frameDeriv_le _ g i) (jetNorm_nonneg _ _))))
    refine (add_le_add ((meanNorm_le_jetNorm m _).trans ((h f hf g hg).trans
      (h1 (jetNorm_mono (Nat.le_succ _) f) (jetNorm_mono (Nat.le_succ _) g) (jetNorm_nonneg _ _))))
        (Finset.sum_le_sum fun i _ => h2 i)).trans_eq ?_
    simp
    ring

/-- **Products with gauge transformations** whose one-forms are bounded. -/
theorem exists_jetNorm_bilin_le_of_gaugeShift (β : ℂ →L[ℝ] V →L[ℝ] W) (m : ℕ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ gaugeGroup Y, (∀ i, jetNorm e m (fun y => gaugeShift e g y i) ≤ A) →
      ∀ f : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f →
        jetNorm e m (fun y => β (g y) (f y)) ≤ C * jetNorm e m f := by
  have h0 (β : ℂ →L[ℝ] V →L[ℝ] W) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {f : Y → V}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
      meanNorm e (fun y => β (g y) (f y)) ≤ ‖β‖ * meanNorm e f := by
    simpa using meanNorm_bilin_le_sup he β hf.continuous (fun y => (hg.2 y).le) zero_le_one
  induction m generalizing β with
  | zero => exact ⟨‖β‖, norm_nonneg β, fun g hg _ f hf => h0 β hg hf⟩
  | succ m ih =>
    set β' := β.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    obtain ⟨C, hC, h⟩ := ih β
    obtain ⟨C', hC', h'⟩ := ih β'
    obtain ⟨P, hP, hp⟩ := exists_jetNorm_bilin_le_next he (ContinuousLinearMap.lsmul ℝ ℝ (E := V)) m
    refine ⟨‖β‖ + 3 * (C' * (P * |A|) + C), by positivity, fun g hg hA f hf => ?_⟩
    have hs (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => gaugeShift e g y i :=
      contMDiff_pi_space.1 (contMDiff_gaugeShift he hg) i
    have hm (i : Fin 3) : jetNorm e m (fun y => gaugeShift e g y i) ≤ A :=
      (jetNorm_mono m.le_succ _).trans (hA i)
    have h1 (i : Fin 3) : frameDeriv e i (fun y => β (g y) (f y)) =
        (fun y => β' (g y) (gaugeShift e g y i • f y)) + fun y => β (g y) (frameDeriv e i f y) := by
      rw [frameDeriv_bilin' β hg.1 hf]
      congr 1
      funext y
      rw [frameDeriv_eq_I_mul_im_mul hg.1 hg.2 i y, ← inv_eq_conj hg, mul_comm Complex.I, mul_assoc,
        ← Complex.real_smul, map_smul, map_smul]
      rfl
    have h2 (i : Fin 3) : jetNorm e m (frameDeriv e i fun y => β (g y) (f y)) ≤
        (C' * (P * |A|) + C) * jetNorm e (m + 1) f := by
      have hfi := contMDiff_frameDeriv' he i hf
      rw [h1, add_mul]
      refine (jetNorm_add_le he m (contMDiff_bilin β' hg.1 ((hs i).smul hf))
        (contMDiff_bilin β hg.1 hfi)).trans (add_le_add ((h' g hg hm _ ((hs i).smul hf)).trans ?_)
          ((h g hg hm _ hfi).trans (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le m f i) hC)))
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hp _ (hs i) f hf).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((hA i).trans (le_abs_self A)) (jetNorm_nonneg _ _)) hP)) hC'
    refine (add_le_add ((h0 β hg hf).trans (mul_le_mul_of_nonneg_left
      (meanNorm_le_jetNorm (m + 1) f) (norm_nonneg β)))
        (Finset.sum_le_sum fun i _ => h2 i)).trans_eq ?_
    simp
    ring

end Products

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The action of gauge transformations between bounded pairs on fields. -/
theorem exists_fieldNorm_turnField_le (k : ℕ) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ gaugeGroup Y,
    ∀ y, IsSmoothField y → fieldNorm e k y ≤ R → fieldNorm e k (gaugeField he u g y) ≤ R →
      ∀ h, IsSmoothField h → fieldNorm e k (turnField he u g h) ≤ C * fieldNorm e k h := by
  have hn := contMDiff_direction he u hu hu0
  set β : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.lsmul ℝ ℝ
  set J := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.comp imQCLM
  have hJ := J.contMDiff.comp hn
  obtain ⟨D, hD, hd⟩ := exists_jetNorm_clm_le he k hJ
  set N : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  set A := ‖N‖ * (2 ^ k * R + 2 ^ k * R)
  obtain ⟨C, hC, hc⟩ := exists_jetNorm_bilin_le_of_gaugeShift he (β.comp Complex.reCLM) k A
  obtain ⟨C', hC', hc'⟩ := exists_jetNorm_bilin_le_of_gaugeShift he (β.comp Complex.imCLM) k A
  refine ⟨(k + 1) * ((C + C' * D) * 2 ^ k + 3 * 2 ^ k), by positivity,
    fun g hg y hy h1 h2 h hh => ?_⟩
  have hgy := isSmoothField_gaugeField (he := he) hn hg hy
  have hs (i : Fin 3) : jetNorm e k (fun p => gaugeShift e g p i) ≤ A := by
    have h3 := contMDiff_pi_space.1 hy.1 i
    have h4 := contMDiff_pi_space.1 hgy.1 i
    have h5 : (fun p => gaugeShift e g p i) =
        fun p => N (((fun p => y.1 p i) - fun p => (gaugeField he u g y).1 p i) p) := by
      funext p
      simp [N, gaugeField, gaugeShift]
    rw [h5]
    have h6 : (0 : ℝ) ≤ 2 ^ k := by positivity
    exact (jetNorm_clm_le he N k (h3.sub h4)).trans (mul_le_mul_of_nonneg_left
      ((jetNorm_sub_le he k h3 h4).trans (add_le_add
        (((jetNorm_component_le he hy k).2 i).trans (mul_le_mul_of_nonneg_left h1 h6))
        (((jetNorm_component_le he hgy k).2 i).trans (mul_le_mul_of_nonneg_left h2 h6))))
          (norm_nonneg N))
  have h3 := jetNorm_component_le he hh k
  have h4 : jetNorm e k (turnField he u g h).2 ≤ (C + C' * D) * (2 ^ k * fieldNorm e k h) := by
    have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => J (direction he u y) (h.2 y) :=
      contMDiff_bilin (ContinuousLinearMap.id ℝ _) hJ hh.2
    have h6 : (turnField he u g h).2 = (fun y => β.comp Complex.reCLM (g y) (h.2 y)) -
        fun y => β.comp Complex.imCLM (g y) (J (direction he u y) (h.2 y)) := by
      funext y
      simp [turnField, spinorSMul, β, J, imQCLM_apply, mul_sub, Quaternion.mul_coe_eq_smul]
    rw [h6, add_mul, mul_assoc]
    exact (jetNorm_sub_le he k (contMDiff_bilin _ hg.1 hh.2) (contMDiff_bilin _ hg.1 h5)).trans
      (add_le_add ((hc g hg hs _ hh.2).trans (mul_le_mul_of_nonneg_left h3.1 hC))
        ((hc' g hg hs _ h5).trans (mul_le_mul_of_nonneg_left ((hd _ hh.2).trans
          (mul_le_mul_of_nonneg_left h3.1 hD)) hC')))
  refine (fieldNorm_le_jetNorm he (isSmoothField_turnField hn hg hh) k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add h4 (Finset.sum_le_sum fun i _ => h3.2 i)).trans_eq
    ?_) (by positivity)
  simp
  ring

/-- **Gauge transformations between bounded pairs are bounded** on paths of fields. -/
theorem exists_pathNormNat_turnField_le (k : ℕ) (R : ℝ) : ∃ C : ℝ, ∀ g ∈ gaugeGroup Y,
    ∀ y, IsSmoothField y → fieldNorm e k y ≤ R → fieldNorm e k (gaugeField he u g y) ≤ R →
      ∀ v, IsSmoothFamily v →
        pathNormNat e k (fun s => turnField he u g (v s)) ≤ C * pathNormNat e k v := by
  choose C hC h using fun m => exists_fieldNorm_turnField_le (he := he) hu hu0 m R
  have hD : 0 ≤ ∑ m ∈ Finset.range (k + 1), C m := Finset.sum_nonneg fun m _ => hC m
  refine ⟨∑ m ∈ Finset.range (k + 1), C m, fun g hg y hy h1 h2 v hv => ?_⟩
  have ht (j : ℕ) (t : ℝ) : timeDeriv j (fun s => turnField he u g (v s)) t =
      turnField he u g (timeDeriv j v t) :=
    Prod.ext rfl (funext fun y => iteratedDeriv_mul_const_field _ _)
  rw [pathNormNat, pathNormNat, ← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have hj := MonopoleFloer.isSmoothFamily_timeDeriv hv j
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
    ((continuous_fieldNorm_sq he hj _).const_mul _).integrableOn_Icc (ae_of_all _ fun t => ?_)
  have hx : IsSmoothField (timeDeriv j v t) :=
    ⟨hj.1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id),
      hj.2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)⟩
  simp only [ht, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((h _ g hg y hy
    ((fieldNorm_mono (Nat.sub_le k j) y).trans h1) ((fieldNorm_mono (Nat.sub_le k j) _).trans h2) _
      hx).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ => hC m)
        (Finset.mem_range.2 (by lia))) (Real.sqrt_nonneg _))) 2

end FurtherProofs.MonopoleKnot
