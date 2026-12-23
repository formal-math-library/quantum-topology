/-
The Coulomb gauge of one-forms on the cylinder over a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CylinderFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.OneForm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevSize

/-!
# The Coulomb gauge on a cylinder

On the cylinder `ℝ × Y` over a closed three-manifold with a frame, a smooth one-form with support
in `[-T, T] × Y` differs from a one-form without divergence over `[-T, T] × Y` by the differential
of a smooth function, and the difference is bounded in `L²_1` by the form and its exterior
derivative in square mean.

## Main results

* `FurtherProofs.MonopoleKnot.exists_coulombFunction`: the equation with a potential far out.
* `FurtherProofs.MonopoleKnot.exists_coulomb`: the Coulomb gauge.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace I x}

/-- **The equation of the Coulomb gauge with a potential far out** has a smooth solution. -/
theorem exists_coulombFunction (he : IsLocalFrameOn I E ∞ e univ) {n : ℝ → ℝ}
    (hn : ContDiff ℝ ∞ n) (hnb : IsBoundedCutoff (cylinderFrame e) fun p : ℝ × Y => n p.1) {R : ℝ}
    (hR : ∀ t, R ≤ |t| → 1 ≤ n t ^ 2) :
    ∃ K : ℝ≥0, ∀ a : Fin 4 → ℝ × Y → ℝ, (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (a i)) →
      (∀ i, HasCompactSupport (a i)) →
      ∃ θ : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ θ ∧
        eLpNorm θ 2 (frameVolume (cylinderFrame e)) ≤
          K * ∑ i, eLpNorm (a i) 2 (frameVolume (cylinderFrame e)) ∧
        (∀ i, eLpNorm (frameDeriv (cylinderFrame e) i θ) 2 (frameVolume (cylinderFrame e)) ≤
          K * ∑ i, eLpNorm (a i) 2 (frameVolume (cylinderFrame e))) ∧
        ∀ p, ∑ i, (frameDeriv (cylinderFrame e) i
            (fun x => a i x - frameDeriv (cylinderFrame e) i θ x) p +
          frameDivergence (isLocalFrameOn_cylinderFrame he) i p *
            (a i p - frameDeriv (cylinderFrame e) i θ p)) + n p.1 ^ 2 * θ p = 0 := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  obtain ⟨C, hC⟩ := hnb.exists_bound
  obtain ⟨L, hL⟩ := exists_integral_sq_le he hn hR
  obtain ⟨K, hK⟩ := exists_solution_of_gap (isLocalFrameOn_cylinderFrame he)
    (contMDiff_comp_time (hn.pow 2)) (fun _ => sq_nonneg _) (C := C ^ 2)
    (fun p => sq_le_sq' (abs_le.1 (hC p).1).1 (abs_le.1 (hC p).1).2) hL
  refine ⟨K, fun a ha hac => ?_⟩
  obtain ⟨θ, hθ, h1, h2, h3⟩ := hK (fun _ => 0) a contMDiff_const ha MemLp.zero fun i =>
    (ha i).continuous.memLp_of_hasCompactSupport (hac i)
  rw [eLpNorm_zero', zero_add] at h1 h2
  exact ⟨θ, hθ, h1, h2, h3⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y] in
/-- The structure functions of the frame of the cylinder are bounded. -/
theorem exists_bound_structureFunction_cylinder (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ N : ℝ, ∀ p i j k, |structureFunction (isLocalFrameOn_cylinderFrame he) i j k p| ≤ N := by
  have hc : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  choose N hN using fun i j k => (isCompact_range (hc i j k).abs).bddAbove
  have h0 : ∀ i j k y, |structureFunction he i j k y| ≤ |N i j k| := fun i j k y =>
    (hN i j k ⟨y, rfl⟩).trans (le_abs_self _)
  refine ⟨∑ i, ∑ j, ∑ k, |N i j k|, fun p i j k => ?_⟩
  have hs : 0 ≤ ∑ i, ∑ j, ∑ k, |N i j k| := by positivity
  refine Fin.cases ?_ (fun i => ?_) i
  · rwa [structureFunction_cylinderFrame_eq_zero he (Or.inl rfl), abs_zero]
  refine Fin.cases ?_ (fun j => ?_) j
  · rwa [structureFunction_cylinderFrame_eq_zero he (Or.inr rfl), abs_zero]
  refine Fin.cases ?_ (fun k => ?_) k
  · rwa [structureFunction_cylinderFrame_time he, abs_zero]
  rw [structureFunction_cylinderFrame_succ he]
  exact (h0 i j k p.2).trans ((Finset.single_le_sum (f := fun k => |N i j k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans ((Finset.single_le_sum
      (f := fun j => ∑ k, |N i j k|) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, |N i j k|) (fun _ _ => by positivity)
          (Finset.mem_univ i))))

/-- A cut-off of the line which is one near a segment, with bounds of its derivatives. -/
theorem exists_segment_cutoff (T : ℝ) : ∃ (κ : ℝ → ℝ) (D : ℝ≥0) (R : ℝ), ContDiff ℝ ∞ κ ∧
    HasCompactSupport κ ∧ (∀ t, |t| ≤ T → κ =ᶠ[𝓝 t] fun _ => 1) ∧ (∀ t, R ≤ |t| → κ t = 0) ∧
      ∀ t, 0 ≤ κ t ∧ κ t ≤ 1 ∧ |deriv κ t| ≤ D ∧ |deriv (deriv κ) t| ≤ D := by
  let f : ContDiffBump (0 : ℝ) := ⟨|T| + 1, |T| + 2, by positivity, by linarith⟩
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 f.contDiff).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 h1).2
  obtain ⟨D₁, hD₁⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous h1.continuous
  obtain ⟨D₂, hD₂⟩ := f.hasCompactSupport.deriv.deriv.exists_bound_of_continuous h2.continuous
  refine ⟨f, (max D₁ D₂).toNNReal, |T| + 2, f.contDiff, f.hasCompactSupport, fun t ht => ?_,
    fun t ht => f.zero_of_le_dist (by rwa [dist_zero_right]), fun t => ⟨f.nonneg, f.le_one,
      ((hD₁ t).trans (le_max_left _ _)).trans (Real.le_coe_toNNReal _),
      ((hD₂ t).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)⟩⟩
  refine f.eventuallyEq_one_of_mem_ball ?_
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact (ht.trans (le_abs_self T)).trans_lt (lt_add_one _)

/-- **The Coulomb gauge on a cylinder.** -/
theorem exists_coulomb (he : IsLocalFrameOn I E ∞ e univ) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ a : Fin 4 → ℝ × Y → ℝ, (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (a i)) →
      (∀ i, tsupport (a i) ⊆ Icc (-T) T ×ˢ univ) →
      ∃ θ : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ θ ∧
        (∀ p, |p.1| ≤ T → ∑ i, (frameDeriv (cylinderFrame e) i
            (fun x => a i x - frameDeriv (cylinderFrame e) i θ x) p +
          frameDivergence (isLocalFrameOn_cylinderFrame he) i p *
            (a i p - frameDeriv (cylinderFrame e) i θ p)) = 0) ∧
        ∑ i, sobolevSize (cylinderFrame e) univ 1
            (fun x => a i x - frameDeriv (cylinderFrame e) i θ x) ≤
          C * (∑ i, eLpNorm (a i) 2 (frameVolume (cylinderFrame e)) +
            ∑ i, ∑ j, eLpNorm (fun x => frameDeriv (cylinderFrame e) i (a j) x -
              frameDeriv (cylinderFrame e) j (a i) x -
              ∑ k, structureFunction (isLocalFrameOn_cylinderFrame he) i j k x * a k x) 2
                (frameVolume (cylinderFrame e))) := by
  have hce := isLocalFrameOn_cylinderFrame he
  obtain ⟨κ, D, R, hκ, hκc, hκ1, hκ0, hκb⟩ := exists_segment_cutoff T
  have hκ' : ContDiff ℝ ∞ (deriv κ) := (contDiff_infty_iff_deriv.1 hκ).2
  have hn : ContDiff ℝ ∞ fun t => 1 - κ t := contDiff_const.sub hκ
  have hnb : IsBoundedCutoff (cylinderFrame e) fun p : ℝ × Y => 1 - κ p.1 :=
    ⟨contMDiff_comp_time hn, max 1 D, fun p => ⟨(abs_le.2 ⟨by linarith [hκb p.1], by
      linarith [hκb p.1]⟩).trans (le_max_left _ _), fun i => by
        rw [frameDeriv_comp_time hn]
        split_ifs
        · rw [deriv_const_sub, abs_neg]
          exact (hκb p.1).2.2.1.trans (le_max_right _ _)
        · rw [abs_zero]
          positivity⟩⟩
  obtain ⟨K, hK⟩ := exists_coulombFunction he hn hnb (R := R) fun t ht => by
    rw [hκ0 t ht]
    norm_num
  obtain ⟨N, hN⟩ := exists_bound_structureFunction_cylinder he
  obtain ⟨b, hb⟩ := exists_norm_eq (WithLp 2 (FormSpace × FormSpace)) zero_le_one
  obtain ⟨L, hL⟩ := exists_eLpNorm_frameDeriv_le hce
    (fun i p q => doubleSymbol_skew deformationSymbol i p q)
    (fun i j p => doubleSymbol_anticomm isDiracSymbol_deformationSymbol i j p) hb (K := univ)
    fun p _ => hN p
  set c₁ : ℝ≥0 := 1 + K + D * K with hc₁
  set c₂ : ℝ≥0 := K + D + 3 * D * K with hc₂
  refine ⟨4 * (c₁ + 4 * (L * (4 * c₁ + c₂ + 1))), fun a ha haT => ?_⟩
  have hac : ∀ i, HasCompactSupport (a i) := fun i =>
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) (haT i)
  obtain ⟨θ, hθ, hθn, hθd, hθe⟩ := hK a ha hac
  have hfd : ∀ {g : ℝ × Y → ℝ} (i : Fin 4), ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ g →
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (frameDeriv (cylinderFrame e) i g) := fun i hg =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hg
  have hκs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × Y => κ p.1 := contMDiff_comp_time hκ
  have hκs' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × Y => -deriv κ p.1 :=
    contMDiff_comp_time hκ'.neg
  have hκθ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × Y => κ p.1 * θ p := hκs.mul hθ
  -- the form after the gauge transformation
  set c : Fin 4 → ℝ × Y → ℝ := fun i p => a i p - frameDeriv (cylinderFrame e) i θ p with hc
  set u : Fin 4 → ℝ × Y → ℝ := fun i p =>
    a i p - frameDeriv (cylinderFrame e) i (fun p => κ p.1 * θ p) p with hu
  have hcs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (c i) := fun i => (ha i).sub (hfd i hθ)
  have hus : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (u i) := fun i => (ha i).sub (hfd i hκθ)
  have haκ : ∀ i p, κ p.1 * a i p = a i p := fun i p => by
    by_cases h : p ∈ tsupport (a i)
    · rw [(hκ1 p.1 (abs_le.2 (haT i h).1)).self_of_nhds, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  have hdκ : ∀ i p, frameDeriv (cylinderFrame e) i (fun p => κ p.1 * θ p) p =
      κ p.1 * frameDeriv (cylinderFrame e) i θ p + (if i = 0 then deriv κ p.1 else 0) * θ p :=
    fun i p => by
      rw [frameDeriv_fun_mul _ _ (hκs.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)),
        frameDeriv_comp_time hκ]
  have hu0 : u 0 = fun p => κ p.1 * c 0 p + -deriv κ p.1 * θ p := funext fun p => by
    simp only [hu, hc, hdκ, if_true, mul_sub, haκ]
    ring
  have huS : ∀ i : Fin 3, u i.succ = fun p => κ p.1 * c i.succ p := fun i => funext fun p => by
    simp only [hu, hc, hdκ, if_neg (Fin.succ_ne_zero i), mul_sub, haκ]
    ring
  have huc : ∀ i, HasCompactSupport (u i) := fun i =>
    HasCompactSupport.intro (K := tsupport κ ×ˢ univ) (hκc.isCompact.prod isCompact_univ)
      fun p hp => by
        have hp' : p.1 ∉ tsupport κ := fun h => hp ⟨h, mem_univ _⟩
        have h1 : κ p.1 = 0 := image_eq_zero_of_notMem_tsupport hp'
        have h2 : deriv κ p.1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hp' (tsupport_deriv_subset h)
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [hu0]
          simp only [h1, h2, zero_mul, neg_zero, add_zero]
        · rw [huS]
          simp only [h1, zero_mul]
  have hdiv : ∀ p, ∑ i, (frameDeriv (cylinderFrame e) i (u i) p + frameDivergence hce i p * u i p) =
      -(κ p.1 * (1 - κ p.1) ^ 2 + deriv (deriv κ) p.1) * θ p +
        deriv κ p.1 * (a 0 p - 2 * frameDeriv (cylinderFrame e) 0 θ p) := fun p => by
    have h0 : frameDeriv (cylinderFrame e) 0 (u 0) p =
        κ p.1 * frameDeriv (cylinderFrame e) 0 (c 0) p + deriv κ p.1 * c 0 p -
          (deriv κ p.1 * frameDeriv (cylinderFrame e) 0 θ p + deriv (deriv κ) p.1 * θ p) := by
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p => κ p.1 * c 0 p := hκs.mul (hcs 0)
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ fun p => -deriv κ p.1 * θ p := hκs'.mul hθ
      rw [hu0, frameDeriv_fun_add _ _ (h1.mdifferentiableAt (by simp))
        (h2.mdifferentiableAt (by simp)), frameDeriv_fun_mul _ _ (hκs.mdifferentiableAt (by simp))
        ((hcs 0).mdifferentiableAt (by simp)), frameDeriv_fun_mul _ _
        (hκs'.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)),
        frameDeriv_comp_time hκ, frameDeriv_comp_time (g := fun t => -deriv κ t) hκ'.neg,
        if_pos rfl, if_pos rfl, deriv.fun_neg]
      ring
    have hS : ∀ i : Fin 3, frameDeriv (cylinderFrame e) i.succ (u i.succ) p =
        κ p.1 * frameDeriv (cylinderFrame e) i.succ (c i.succ) p := fun i => by
      rw [huS, frameDeriv_fun_mul _ _ (hκs.mdifferentiableAt (by simp))
        ((hcs i.succ).mdifferentiableAt (by simp)), frameDeriv_comp_time hκ,
        if_neg (Fin.succ_ne_zero i), zero_mul, add_zero]
    have h1 := hθe p
    rw [Fin.sum_univ_succ] at h1 ⊢
    have h2 : ∑ i : Fin 3, (frameDeriv (cylinderFrame e) i.succ (u i.succ) p +
        frameDivergence hce i.succ p * u i.succ p) =
        κ p.1 * ∑ i : Fin 3, (frameDeriv (cylinderFrame e) i.succ (c i.succ) p +
          frameDivergence hce i.succ p * c i.succ p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hS, huS]
        ring
    have h3 : frameDivergence hce 0 p = 0 := frameDivergence_cylinderFrame he 0 p
    have h4 : frameDeriv (cylinderFrame e) 0 (c 0) p + frameDivergence hce 0 p * c 0 p +
        ∑ i : Fin 3, (frameDeriv (cylinderFrame e) i.succ (c i.succ) p +
          frameDivergence hce i.succ p * c i.succ p) + (1 - κ p.1) ^ 2 * θ p = 0 := h1
    rw [h3] at h4
    rw [h2, h0, h3]
    have h5 : c 0 p = a 0 p - frameDeriv (cylinderFrame e) 0 θ p := rfl
    linear_combination κ p.1 * h4 + deriv κ p.1 * h5
  have hcurv : ∀ i j, (fun p => frameDeriv (cylinderFrame e) i (u j) p -
      frameDeriv (cylinderFrame e) j (u i) p - ∑ k, structureFunction hce i j k p * u k p) =
      fun p => frameDeriv (cylinderFrame e) i (a j) p - frameDeriv (cylinderFrame e) j (a i) p -
        ∑ k, structureFunction hce i j k p * a k p := fun i j => funext fun p => by
    have hsub : ∀ i j, frameDeriv (cylinderFrame e) i (u j) p =
        frameDeriv (cylinderFrame e) i (a j) p - frameDeriv (cylinderFrame e) i
          (frameDeriv (cylinderFrame e) j fun p => κ p.1 * θ p) p :=
      fun i j => by
        have h1 := frameDeriv_fun_add (cylinderFrame e) i
          ((hus j).mdifferentiableAt (x := p) (by simp)) ((hfd j hκθ).mdifferentiableAt (by simp))
        have h2 : (fun x => u j x +
            frameDeriv (cylinderFrame e) j (fun p => κ p.1 * θ p) x) = a j :=
          funext fun x => sub_add_cancel _ _
        rw [h2] at h1
        rw [h1, add_sub_cancel_right]
    have h2 := frameDeriv_frameDeriv_sub hce i j hκθ p
    simp only [smul_eq_mul] at h2
    rw [hsub, hsub]
    simp only [hu, mul_sub, Finset.sum_sub_distrib]
    linear_combination -h2
  set α := ∑ i, eLpNorm (a i) 2 (frameVolume (cylinderFrame e)) with hα
  set β := ∑ i, ∑ j, eLpNorm (fun x => frameDeriv (cylinderFrame e) i (a j) x -
    frameDeriv (cylinderFrame e) j (a i) x - ∑ k, structureFunction hce i j k x * a k x) 2
      (frameVolume (cylinderFrame e)) with hβ
  have haα : ∀ i, eLpNorm (a i) 2 (frameVolume (cylinderFrame e)) ≤ α := fun i =>
    Finset.single_le_sum (f := fun i => eLpNorm (a i) 2 (frameVolume (cylinderFrame e)))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  have n1 : ∀ i, eLpNorm (u i) 2 (frameVolume (cylinderFrame e)) ≤ c₁ * α := fun i => by
    refine (eLpNorm_le_sum (s := Finset.univ) (g := ![a i, frameDeriv (cylinderFrame e) i θ, θ])
      (C := ![1, 1, D]) (fun k _ => ?_) fun p => ?_).trans ?_
    · fin_cases k
      exacts [(ha i).continuous.aestronglyMeasurable, (hfd i hθ).continuous.aestronglyMeasurable,
        hθ.continuous.aestronglyMeasurable]
    · have h1 : |κ p.1 * frameDeriv (cylinderFrame e) i θ p| ≤
          |frameDeriv (cylinderFrame e) i θ p| := by
        rw [abs_mul, abs_of_nonneg (hκb p.1).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hκb p.1).2.1
      have h2 : |(if i = 0 then deriv κ p.1 else 0) * θ p| ≤ D * |θ p| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        split_ifs
        · exact (hκb p.1).2.2.1
        · rw [abs_zero]
          exact D.coe_nonneg
      simp only [hu, hdκ, Fin.sum_univ_three, Matrix.cons_val, NNReal.coe_one, one_mul,
        Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [add_assoc]
      exact add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add h1 h2))
    · simp only [Fin.sum_univ_three, Matrix.cons_val, ENNReal.coe_one, one_mul]
      refine (add_le_add (add_le_add (haα i) (hθd i)) (mul_le_mul_right hθn _)).trans (le_of_eq ?_)
      rw [hc₁]
      push_cast
      ring
  have n2 : eLpNorm (fun p => ∑ i, (frameDeriv (cylinderFrame e) i (u i) p +
      frameDivergence hce i p * u i p)) 2 (frameVolume (cylinderFrame e)) ≤ c₂ * α := by
    simp only [hdiv]
    refine (eLpNorm_le_sum (s := Finset.univ) (g := ![θ, a 0, frameDeriv (cylinderFrame e) 0 θ])
      (C := ![1 + D, D, 2 * D]) (fun k _ => ?_) fun p => ?_).trans ?_
    · fin_cases k
      exacts [hθ.continuous.aestronglyMeasurable, (ha 0).continuous.aestronglyMeasurable,
        (hfd 0 hθ).continuous.aestronglyMeasurable]
    · obtain ⟨h1, h2, h3, h4⟩ := hκb p.1
      have h5 : |-(κ p.1 * (1 - κ p.1) ^ 2 + deriv (deriv κ) p.1) * θ p| ≤ (1 + D) * |θ p| := by
        rw [abs_mul, abs_neg]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ h4)) (abs_nonneg _)
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_one₀ h2 (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))
      have h6 : |deriv κ p.1 * (a 0 p - 2 * frameDeriv (cylinderFrame e) 0 θ p)| ≤
          D * (|a 0 p| + 2 * |frameDeriv (cylinderFrame e) 0 θ p|) := by
        rw [abs_mul]
        refine mul_le_mul h3 ((abs_sub _ _).trans_eq ?_) (abs_nonneg _) D.coe_nonneg
        rw [abs_mul, abs_two]
      simp only [Fin.sum_univ_three, Matrix.cons_val, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans (le_of_eq ?_))
      push_cast
      ring
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      refine (add_le_add (add_le_add (mul_le_mul_right hθn _) (mul_le_mul_right (haα 0) _))
        (mul_le_mul_right (hθd 0) _)).trans (le_of_eq ?_)
      rw [hc₂]
      push_cast
      ring
  have n3 : ∀ i j, eLpNorm (frameDeriv (cylinderFrame e) i (u j)) 2
      (frameVolume (cylinderFrame e)) ≤ L * (4 * c₁ + c₂ + 1) * (α + β) := fun i j => by
    have h1 := hL u hus huc (fun _ => subset_univ _) i j
    simp only [hcurv] at h1
    have h2 : ∑ i, eLpNorm (u i) 2 (frameVolume (cylinderFrame e)) ≤ 4 * (c₁ * α) :=
      (Finset.sum_le_sum fun i _ => n1 i).trans_eq (by simp)
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ((add_le_add (add_le_add h2 n2) le_rfl).trans ?_) _
    calc 4 * (c₁ * α) + c₂ * α + β ≤ 4 * (c₁ * α) + c₂ * α + β + (α + (4 * c₁ + c₂) * β) :=
          le_self_add
      _ = _ := by ring
  refine ⟨fun p => κ p.1 * θ p, hκθ, fun p hp => ?_, ?_⟩
  · have h1 := hκ1 p.1 hp
    have h2 : deriv κ =ᶠ[𝓝 p.1] fun _ => 0 := h1.deriv.trans (by simp [deriv_const'])
    refine (hdiv p).trans ?_
    rw [h1.self_of_nhds, h2.self_of_nhds, h2.deriv_eq, deriv_const]
    ring
  · simp only [sobolevSize_succ, sobolevSize_zero, Measure.restrict_univ]
    refine (Finset.sum_le_sum fun i _ => add_le_add (n1 i)
      (Finset.sum_le_sum fun j _ => n3 j i)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast
    calc _ ≤ 4 * ((c₁ : ℝ≥0∞) * (α + β) + 4 * (L * (4 * c₁ + c₂ + 1) * (α + β))) := by
          gcongr
          exact le_self_add
      _ = _ := by ring

end FurtherProofs.MonopoleKnot
