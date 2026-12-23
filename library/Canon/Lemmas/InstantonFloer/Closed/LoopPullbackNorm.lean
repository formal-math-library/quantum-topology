/-
The norms of the pull-backs of connections along the loops of a solid torus.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Canon.Lemmas.InstantonFloer.Closed.HolonomyDensity
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop

/-!
# Norms of the pull-backs along loops

For a smooth map `q` of `ℝ × ℝ²` to a closed manifold, on a compact set the derivatives of the
pull-back of a connection along the loops are bounded by the derivatives of the connection along
the frame at the image points, and, where `q` is an immersion, integrals of functions on the
manifold composed with `q` are bounded by their integrals for the volume of the frame.  So the
`L^p` norms of the derivatives of the pull-back are bounded by the Sobolev norm of the connection,
with a constant that does not depend on `p ≥ 1`.

## Main results

* `InstantonFloer.Closed.exists_norm_iteratedFDeriv_loopPullback_le`.
* `InstantonFloer.Closed.exists_setIntegral_comp_le`.
* `InstantonFloer.Closed.exists_integral_loopPullback_le`.
-/

open MeasureTheory Set Metric Filter Module
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Differences of connections are connections. -/
theorem IsConnection.sub {A B : Form M} (hA : IsConnection A) (hB : IsConnection B) :
    IsConnection (A - B) :=
  fun a => ⟨(hA a).1.sub (hB a).1, fun x => by simp [(hA a).2 x, (hB a).2 x]⟩

/-- The pull-back is homogeneous in the form. -/
theorem loopPullback_smul (c : ℝ) (b : Form M) :
    loopPullback e q (c • b) = c • loopPullback e q b := by
  funext t
  simp [loopPullback, Finset.smul_sum, smul_comm c]

/-- At the points of a compact set the derivatives of order at most `m` of the pull-back of a
connection are bounded by its derivatives of order at most `m` along the frame at the image
point. -/
theorem exists_norm_iteratedFDeriv_loopPullback_le
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ A : Form M, IsConnection A → ∀ t ∈ K, ∀ R : ℝ,
      (∀ w : List (Fin 3), w.length ≤ m → ∀ a, ‖e.iteratedDeriv w (A a) (q t)‖ ≤ R) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (loopPullback e q A) t‖ ≤ C * R := by
  choose C hC0 hC using fun i => Manifold.exists_norm_iteratedFDeriv_comp_le (V := ℍ[ℝ])
    e.isFrame hq hK i
  choose D hD using fun (c : Fin 3) (i : ℕ) => hK.exists_bound_of_continuousOn
    ((contDiff_loopSpeed e hq c).continuous_iteratedFDeriv
      (mod_cast le_top : (i : WithTop ℕ∞) ≤ ∞)).continuousOn
  set T : ℕ → ℝ := fun i => ∑ c : Fin 3, ∑ l ∈ Finset.range (i + 1),
    (i.choose l : ℝ) * max (D c l) 0 * C (i - l) with hT
  have hT0 : ∀ i, 0 ≤ T i := fun i => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hC0 _)
  refine ⟨∑ i ∈ Finset.range (m + 1), T i, Finset.sum_nonneg fun i _ => hT0 i,
    fun A hA t ht R hR i hi => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR [] (Nat.zero_le m) 0)
  have hcomp : ∀ c, ContDiff ℝ ∞ (A c ∘ q) := fun c =>
    contMDiff_iff_contDiff.1 ((hA c).1.comp hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hT0 j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) hR0)
  rw [show loopPullback e q A = fun s => ∑ c, loopSpeed e q c s • (A c ∘ q) s from rfl,
    iteratedFDeriv_fun_sum_apply (f := fun c s => loopSpeed e q c s • (A c ∘ q) s) (fun c _ =>
      ((contDiff_loopSpeed e hq c).smul (hcomp c)).contDiffAt.of_le (mod_cast le_top)),
    hT, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (norm_iteratedFDeriv_smul_le (contDiff_loopSpeed e hq c) (hcomp c) t
    (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ((hD c l t ht).trans (le_max_left _ _))
    (hC (i - l) (A c) (hA c).1 t ht R fun w hw => ?_) (norm_nonneg _) (le_max_right _ _))
    (Nat.cast_nonneg _)
  exact hR w (hw.trans ((Nat.sub_le i l).trans hi)) c

variable [MeasurableSpace M] [BorelSpace M]

/-- On a compact set of points at which a smooth map is an immersion, the integral of a
continuous non-negative function composed with the map is at most a multiple of its integral for
the volume of the frame. -/
theorem exists_setIntegral_comp_le [CompactSpace M] [T2Space M]
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (himm : ∀ t ∈ K, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q t)) :
    ∃ C, 0 ≤ C ∧ ∀ g : M → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      ∫ t in K, g (q t) ≤ C * ∫ x, g x ∂Manifold.frameVolume e.toFun := by
  classical
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])⟩
  set Φ : EuclideanSpace ℝ (Fin 3) → M := q ∘ L with hΦdef
  have hL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ L :=
    L.contDiff.contMDiff
  have hΦ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Φ := hq.comp hL
  set S : Set (EuclideanSpace ℝ (Fin 3)) := L.symm '' K with hSdef
  have hS : IsCompact S := hK.image L.symm.continuous
  have himm' : ∀ t ∈ S, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) Φ t) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hΦdef, mfderiv_comp (L.symm z) ((hq _).mdifferentiableAt (by simp))
      ((hL _).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
    intro v w h
    exact L.injective (himm (L (L.symm z)) (by rwa [L.apply_symm_apply]) h)
  choose W hWo htW hWb hW using fun t : S =>
    Manifold.exists_pushforward_density_piece e.isFrame hΦ (himm' t t.2)
  choose ρ hρW hρc hρs hρ01 hρ1 using fun t : S =>
    exists_contDiff_tsupport_subset (n := ⊤) ((hWo t).mem_nhds (htW t))
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover (fun t : S => {z | (1 / 2 : ℝ) < ρ t z})
    (fun t => isOpen_lt continuous_const (hρs t).continuous) fun z hz =>
      mem_iUnion.2 ⟨⟨z, hz⟩, by show (1 / 2 : ℝ) < _; rw [hρ1 ⟨z, hz⟩]; norm_num⟩
  choose c σ U hU hc hσ hcU hcK hcS hcC hcG using fun t : S => hW t (ρ t) (hρs t) (hρW t)
  choose B hB using fun t : S => (hcK t).exists_bound_of_continuous (hc t).continuous
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar with hμdef
  have : (Measure.map L μ).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hν := Measure.isAddLeftInvariant_eq_smul
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (Measure.map L μ)
  set κ : ℝ := (Measure.addHaarScalarFactor
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) (Measure.map L μ) : ℝ) with hκ
  have hκ0 : 0 ≤ κ := NNReal.coe_nonneg _
  refine ⟨κ * (2 * ∑ t ∈ s, |B t|), mul_nonneg hκ0 (by positivity), fun g hg hg0 => ?_⟩
  have hgq : Continuous fun z => g (Φ z) := hg.comp hΦ.continuous
  have hint : ∀ t, Integrable (fun z => ρ t z * g (Φ z)) μ := fun t =>
    ((hρs t).continuous.mul hgq).integrable_of_hasCompactSupport (hρc t).mul_right
  have hgi : Integrable g (Manifold.frameVolume e.toFun) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hpiece : ∀ t, ∫ z, ρ t z * g (Φ z) ∂μ ≤
      |B t| * ∫ x, g x ∂Manifold.frameVolume e.toFun := fun t => by
    rw [hcG t (fun _ x => g x) (hg.comp continuous_snd), ← integral_const_mul]
    refine integral_mono (((hc t).continuous.mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (hgi.const_mul _) fun x => ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans ((hB t x).trans (le_abs_self _)))) (hg0 x)
  calc ∫ t in K, g (q t)
      = κ * ∫ t in K, g (q t) ∂(Measure.map L μ) := by
        conv_lhs => rw [hν, Measure.restrict_smul, integral_smul_nnreal_measure]
        rw [NNReal.smul_def, smul_eq_mul]
    _ = κ * ∫ z in S, g (Φ z) ∂μ := by
        rw [setIntegral_map (f := fun t => g (q t)) hK.measurableSet
          (hg.comp hq.continuous).aestronglyMeasurable
          L.continuous.aemeasurable, hSdef, L.image_symm_eq_preimage]
        rfl
    _ ≤ κ * ∫ z in S, (∑ t ∈ s, 2 * (ρ t z * g (Φ z))) ∂μ := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (hgq.continuousOn.integrableOn_compact hS)
          (integrable_finsetSum _ fun t _ => (hint t).const_mul 2).integrableOn
          hS.measurableSet fun z hz => ?_) hκ0
        obtain ⟨t, hts, htz⟩ := mem_iUnion₂.1 (hs hz)
        refine le_trans ?_ (Finset.single_le_sum (f := fun t => 2 * (ρ t z * g (Φ z)))
          (fun t _ => mul_nonneg zero_le_two (mul_nonneg (hρ01 t ⟨z, rfl⟩).1 (hg0 _))) hts)
        have : (1 / 2 : ℝ) < ρ t z := htz
        nlinarith [hg0 (Φ z)]
    _ ≤ κ * ∑ t ∈ s, 2 * (|B t| * ∫ x, g x ∂Manifold.frameVolume e.toFun) := by
        refine mul_le_mul_of_nonneg_left ((setIntegral_le_integral
          (integrable_finsetSum _ fun t _ => (hint t).const_mul 2) (ae_of_all _ fun z =>
            Finset.sum_nonneg fun t _ => mul_nonneg zero_le_two
              (mul_nonneg (hρ01 t ⟨z, rfl⟩).1 (hg0 _)))).trans ?_) hκ0
        rw [integral_finsetSum _ fun t _ => (hint t).const_mul 2]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hpiece t) zero_le_two
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc, mul_assoc]

/-- **The `L^p` norms of the pull-back.**  Over a solid torus of points at which `q` is an
immersion the `L^p` norms of the derivatives of order at most `m` of the pull-back of a connection
are bounded by its `L^p_m` norm, with a constant independent of `p ≥ 1`. -/
theorem exists_integral_loopPullback_le [CompactSpace M] [T2Space M]
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q) (T : ℝ)
    (himm : ∀ t ∈ Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q t)) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (p : ℝ) (A : Form M), 1 ≤ p → IsConnection A →
      ∫ t in Icc (-T) T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (loopPullback e q A) t‖ ^ p ≤
        (C * sobolevNorm e m p A) ^ p := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Icc (-T) T ×ˢ closedBall 0 1 with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C₀, hC₀, hD⟩ := exists_norm_iteratedFDeriv_loopPullback_le e hq hK m
  obtain ⟨C₁, hC₁, hI⟩ := exists_setIntegral_comp_le e hq hK himm
  refine ⟨((m : ℝ) + 1) * C₀ * max C₁ 1, by positivity, fun p A hp hA => ?_⟩
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  set g : M → ℝ := fun x => ∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin 3, ∑ a,
    ‖e.iteratedDeriv (List.ofFn w) (A a) x‖ ^ p with hgdef
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ =>
    Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) p
  have hgc : Continuous g := continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun w _ =>
    continuous_finsetSum _ fun a _ => ((Manifold.contMDiff_foldr_frameDeriv e.isFrame (hA a).1
      (List.ofFn w)).continuous.norm).rpow_const fun _ => .inr hp0.le
  have hN0 : 0 ≤ ∫ x, g x ∂Manifold.frameVolume e.toFun := integral_nonneg hg0
  have hkey : ∀ t ∈ K, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (loopPullback e q A) t‖ ^ p ≤ C₀ ^ p * g (q t) := by
    intro t ht i hi
    have hR : ∀ w : List (Fin 3), w.length ≤ m → ∀ a,
        ‖e.iteratedDeriv w (A a) (q t)‖ ≤ g (q t) ^ p⁻¹ := by
      intro w hw a
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg (hg0 _) _) hp0,
        Real.rpow_inv_rpow (hg0 _) hp0.ne']
      conv_lhs => rw [← List.ofFn_get w]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin 3, ∑ a,
        ‖e.iteratedDeriv (List.ofFn w) (A a) (q t)‖ ^ p) (fun j _ => Finset.sum_nonneg fun w _ =>
        Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) p)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hw)))
      refine le_trans ?_ (Finset.single_le_sum (fun w _ => Finset.sum_nonneg fun a _ =>
        Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ w.get))
      exact Finset.single_le_sum (f := fun a => ‖e.iteratedDeriv (List.ofFn w.get) (A a) (q t)‖ ^ p)
        (fun a _ => Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ a)
    refine (Real.rpow_le_rpow (norm_nonneg _) (hD A hA t ht _ hR i hi) hp0.le).trans_eq ?_
    rw [Real.mul_rpow hC₀ (Real.rpow_nonneg (hg0 _) _), Real.rpow_inv_rpow (hg0 _) hp0.ne']
  have hgq : Continuous fun t => g (q t) := hgc.comp hq.continuous
  calc ∫ t in K, ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i (loopPullback e q A) t‖ ^ p
      ≤ ∫ t in K, ((m : ℝ) + 1) * C₀ ^ p * g (q t) := by
        refine setIntegral_mono_on ((continuous_finsetSum _ fun i _ =>
          ((contDiff_loopPullback e hq hA).continuous_iteratedFDeriv
            (mod_cast le_top)).norm.rpow_const fun _ => .inr hp0.le).continuousOn
          |>.integrableOn_compact hK)
          ((continuous_const.mul hgq).continuousOn.integrableOn_compact hK)
          hK.measurableSet fun t ht => ?_
        refine (Finset.sum_le_sum fun i hi =>
          hkey t ht i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).trans_eq ?_
        simp [mul_assoc]
    _ ≤ ((m : ℝ) + 1) * C₀ ^ p * (max C₁ 1 * ∫ x, g x ∂Manifold.frameVolume e.toFun) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hI g hgc hg0).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0)) (by positivity)
    _ ≤ (((m : ℝ) + 1) * C₀ * max C₁ 1) ^ p * ∫ x, g x ∂Manifold.frameVolume e.toFun := by
        rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hC₀]
        gcongr
        · exact Real.self_le_rpow_of_one_le (by simp) hp
        · exact Real.self_le_rpow_of_one_le (le_max_right _ _) hp
    _ = _ := by
        rw [show sobolevNorm e m p A =
            (∫ x, g x ∂Manifold.frameVolume e.toFun) ^ (1 / p) from rfl, one_div,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hN0 _),
          Real.rpow_inv_rpow hN0 hp0.ne']

end InstantonFloer.Closed
