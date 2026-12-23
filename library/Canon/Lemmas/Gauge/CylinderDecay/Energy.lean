/-
Bounds on the energy of one-forms of a coordinate model.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Pairing

/-!
# The energy of one-forms

The matrices of the metric are bounded above and below on compact sets, so the energy of a
one-form is comparable to the sum of its square integrals over compact sets that cover.

## Main results

* `Gauge.CylinderDecay.exists_weight_bounds`: bounds for the weights on a compact set.
* `Gauge.CylinderDecay.Model.density_nonneg`: the density of the energy is not negative.
* `Gauge.CylinderDecay.Model.exists_setIntegral_le_energy`: the energy controls the square
  integrals over compact sets.
* `Gauge.CylinderDecay.Model.exists_energy_le`: the converse, over the inner boxes.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

/-- A positive symmetric weight on a compact set is bounded below and above on one-forms. -/
theorem exists_weight_bounds {N : Coord → Matrix (Fin 3) (Fin 3) ℝ} {K : Set Coord}
    (hK : IsCompact K) (hN : ∀ i j, ContinuousOn (fun x => N x i j) K)
    (hp : ∀ x ∈ K, ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, N x i j * ξ i * ξ j) :
    ∃ μ > 0, ∃ Λ : ℝ, ∀ x ∈ K, ∀ u : Fin 3 → Coord → Fib,
      μ * ∑ i, ‖u i x‖ ^ 2 ≤ ∑ i, ⟪u i x, weight N u i x⟫ ∧
      ∑ i, ‖weight N u i x‖ ^ 2 ≤ Λ * ∑ i, ‖u i x‖ ^ 2 := by
  set S : Set (Fin 3 → ℝ) := Metric.sphere 0 1 with hS
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ > 0, ∀ x ∈ K, ∀ ξ : Fin 3 → ℝ,
      μ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, N x i j * ξ i * ξ j := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
    have hSn : S.Nonempty := ⟨Pi.single 0 1, by simp [hS, Pi.norm_single]⟩
    have hc : ContinuousOn (fun p : Coord × (Fin 3 → ℝ) =>
        ∑ i, ∑ j, N p.1 i j * p.2 i * p.2 j) (K ×ˢ S) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (((hN i j).comp continuousOn_fst fun p hp => hp.1).mul
          ((continuous_apply i).comp continuous_snd).continuousOn).mul
          ((continuous_apply j).comp continuous_snd).continuousOn
    obtain ⟨p, hp', hmin⟩ :=
      (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hne.prod hSn) hc
    have h0 : 0 < ∑ i, ∑ j, N p.1 i j * p.2 i * p.2 j := hp p.1 hp'.1 p.2 fun h => by
      have := hp'.2
      simp [hS, h] at this
    refine ⟨(∑ i, ∑ j, N p.1 i j * p.2 i * p.2 j) / 3, by positivity, fun x hx ξ => ?_⟩
    set m := ∑ i, ∑ j, N p.1 i j * p.2 i * p.2 j with hm
    by_cases hξ : ξ = 0
    · simp [hξ]
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hmem : (x, ‖ξ‖⁻¹ • ξ) ∈ K ×ˢ S :=
      ⟨hx, by simp [hS, norm_smul, hn.ne']⟩
    have h1 : m ≤ ∑ i, ∑ j, N x i j * (‖ξ‖⁻¹ * ξ i) * (‖ξ‖⁻¹ * ξ j) := by
      simpa using hmin hmem
    have h2 : ∑ i, ∑ j, N x i j * (‖ξ‖⁻¹ * ξ i) * (‖ξ‖⁻¹ * ξ j) =
        ‖ξ‖⁻¹ ^ 2 * ∑ i, ∑ j, N x i j * ξ i * ξ j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i, ξ i ^ 2 ≤ 3 * ‖ξ‖ ^ 2 := by
      have : ∀ i, ξ i ^ 2 ≤ ‖ξ‖ ^ 2 := fun i => by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      simpa [Fin.sum_univ_three] using by linarith [this 0, this 1, this 2]
    rw [h2] at h1
    calc m / 3 * ∑ i, ξ i ^ 2 ≤ m / 3 * (3 * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = m * ‖ξ‖ ^ 2 := by ring
      _ ≤ (‖ξ‖⁻¹ ^ 2 * ∑ i, ∑ j, N x i j * ξ i * ξ j) * ‖ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ∑ i, ∑ j, N x i j * ξ i * ξ j := by field_simp
  choose B hB using fun i j => hK.exists_bound_of_continuousOn (hN i j)
  refine ⟨μ, hμ, 9 * (∑ i, ∑ j, B i j ^ 2), fun x hx u => ⟨?_, ?_⟩⟩
  · rw [sum_inner_weight]
    calc μ * ∑ i, ‖u i x‖ ^ 2 = ∑ k, μ * ∑ i, u i x k ^ 2 := by
          simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          ring
      _ ≤ ∑ k, ∑ i, ∑ j, N x i j * u i x k * u j x k :=
          Finset.sum_le_sum fun k _ => hμle x hx fun i => u i x k
      _ = _ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
          ring
  · have hb : ∀ i, ‖weight N u i x‖ ≤ ∑ j, |N x i j| * ‖u j x‖ := fun i =>
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by simp [norm_smul])
    have hi : ∀ i, ‖weight N u i x‖ ^ 2 ≤ 3 * (∑ j, B i j ^ 2) * ∑ j, ‖u j x‖ ^ 2 := by
      intro i
      calc ‖weight N u i x‖ ^ 2 ≤ (∑ j, |N x i j| * ‖u j x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
        _ ≤ (∑ j, |N x i j| ^ 2) * ∑ j, ‖u j x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 3 * (∑ j, B i j ^ 2) * ∑ j, ‖u j x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
            have h1 : ∑ j, |N x i j| ^ 2 ≤ ∑ j, B i j ^ 2 := Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (abs_nonneg _) (hB i j x hx) 2
            linarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
              sq_nonneg (B i j)]
    calc ∑ i, ‖weight N u i x‖ ^ 2 ≤ ∑ i, 3 * (∑ j, B i j ^ 2) * ∑ j, ‖u j x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hi i
      _ = 3 * (∑ i, ∑ j, B i j ^ 2) * ∑ j, ‖u j x‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
          linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
            Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => sq_nonneg (B i j)]

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- The density of the energy of a one-form is not negative. -/
theorem density_nonneg (u : ι → Fin 3 → Coord → Fib) {γ : ι} {x : Coord} (hx : x ∈ Y.Q γ) :
    0 ≤ Y.density u u γ x := by
  obtain ⟨μ, hμ, Λ, h⟩ := exists_weight_bounds (isCompact_singleton (x := x))
    (fun i j => continuousOn_singleton _ _) fun y hy => Y.N_pos γ y (mem_singleton_iff.1 hy ▸ hx)
  exact le_trans (by positivity) (h x rfl (u γ)).1

/-- The density of the pairing of smooth one-forms is continuous on a domain. -/
theorem continuousOn_density {u v : ι → Fin 3 → Coord → Fib}
    (hu : Y.IsForm u) (hv : Y.IsForm v) (γ : ι) : ContinuousOn (Y.density u v γ) (Y.Q γ) :=
  continuousOn_finsetSum _ fun i _ =>
    (hu.smooth γ i).continuousOn.inner (Y.contDiffOn_weight hv γ i).continuousOn

/-- The energy of a one-form is not negative. -/
theorem energy_nonneg (u : ι → Fin 3 → Coord → Fib) : 0 ≤ Y.energy u :=
  Finset.sum_nonneg fun γ _ => integral_nonneg fun x => by
    by_cases hx : x ∈ Y.Q γ
    · exact mul_nonneg (Y.φ_nonneg γ γ x) (Y.density_nonneg u hx)
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]

/-- The energy of a one-form controls its square integral over every compact set of a coordinate
system. -/
theorem exists_setIntegral_le_energy (γ : ι) {K : Set Coord} (hK : IsCompact K)
    (hKQ : K ⊆ Y.Q γ) :
    ∃ C, 0 ≤ C ∧ ∀ u : ι → Fin 3 → Coord → Fib, Y.IsForm u →
      ∫ x in K, ∑ i, ‖u γ i x‖ ^ 2 ≤ C * Y.energy u := by
  obtain ⟨μ, hμ, Λ, hbd⟩ := exists_weight_bounds hK
    (fun i j => (Y.N_smooth γ i j).continuousOn.mono hKQ) fun x hx => Y.N_pos γ x (hKQ hx)
  refine ⟨μ⁻¹ * Fintype.card ι, by positivity, fun u hu => ?_⟩
  have hd := Y.continuousOn_density hu hu γ
  have hφd : ∀ δ, ContinuousOn (fun x => Y.φ γ δ x * Y.density u u γ x) (Y.Q γ) := fun δ =>
    (Y.φ_smoothOn γ δ).continuousOn.mul hd
  have h1 : ∫ x in K, ∑ i, ‖u γ i x‖ ^ 2 ≤
      μ⁻¹ * ∫ x in K, Y.density u u γ x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ hK.measurableSet fun x hx => ?_
    · exact (continuousOn_finsetSum _ fun i _ =>
        ((hu.smooth γ i).continuousOn.mono hKQ).norm.pow 2).integrableOn_compact hK
    · exact (continuousOn_const.mul (hd.mono hKQ)).integrableOn_compact hK
    · rw [inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]
      exact (hbd x hx (u γ)).1
  have h2 : ∫ x in K, Y.density u u γ x = ∑ δ, ∫ x in K, Y.φ γ δ x * Y.density u u γ x := by
    rw [← integral_finsetSum _ fun δ _ => ((hφd δ).mono hKQ).integrableOn_compact hK]
    exact setIntegral_congr_fun hK.measurableSet fun x hx => by
      simp [← Finset.sum_mul, Y.φ_sum γ x (hKQ hx)]
  have h3 : ∀ δ, ∫ x in K, Y.φ γ δ x * Y.density u u γ x ≤
      ∫ y, Y.φ δ δ y * Y.density u u δ y := by
    intro δ
    rw [← integral_indicator hK.measurableSet,
      Y.integral_overlap (γ := γ) (δ := δ)
        (G := indicator (Y.O δ γ ∩ Y.τ δ γ ⁻¹' K) fun y => Y.φ δ δ y * Y.density u u δ y)
        (fun x hx => ?_) (fun y hy => indicator_of_notMem (fun h => hy h.1) _) fun x hx => ?_]
    · refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_)
        (Y.integrable_φ_mul (Y.continuousOn_density hu hu δ)) (Eventually.of_forall fun y => ?_)
      · exact indicator_nonneg (fun z hz => mul_nonneg (Y.φ_nonneg δ δ z)
          (Y.density_nonneg u (Y.O_subset δ γ hz.1))) y
      · refine indicator_apply_le' (fun _ => le_rfl) fun _ => ?_
        by_cases hy : y ∈ Y.Q δ
        · exact mul_nonneg (Y.φ_nonneg δ δ y) (Y.density_nonneg u hy)
        · simp [image_eq_zero_of_notMem_tsupport fun h => hy (Y.tsupport_φ_subset δ h)]
    · refine indicator_apply_eq_zero.2 fun hxK => ?_
      simp [Y.φ_eq_zero γ δ x (hKQ hxK) hx]
    · by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, indicator_of_mem
          (show Y.τ γ δ x ∈ Y.O δ γ ∩ Y.τ δ γ ⁻¹' K from ⟨Y.τ_mem γ δ hx, by
            rwa [mem_preimage, Y.τ_τ hx]⟩), Y.density_trans hu hu hx, Y.φ_trans γ δ δ x hx]
        ring
      · rw [indicator_of_notMem hxK, indicator_of_notMem, mul_zero]
        exact fun h => hxK (by simpa [Y.τ_τ hx] using h.2)
  have h4 : ∀ δ, ∫ y, Y.φ δ δ y * Y.density u u δ y ≤ Y.energy u := fun δ =>
    Finset.single_le_sum (f := fun δ => ∫ y, Y.φ δ δ y * Y.density u u δ y)
      (fun ε _ => integral_nonneg fun y => by
        by_cases hy : y ∈ Y.Q ε
        · exact mul_nonneg (Y.φ_nonneg ε ε y) (Y.density_nonneg u hy)
        · simp [image_eq_zero_of_notMem_tsupport fun h => hy (Y.tsupport_φ_subset ε h)])
      (Finset.mem_univ δ)
  refine h1.trans ?_
  rw [h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.sum_le_sum fun δ _ => (h3 δ).trans (h4 δ)).trans_eq (by simp)

/-- The function of the partition of a coordinate system is at most one. -/
theorem φ_le_one (γ : ι) (x : Coord) : Y.φ γ γ x ≤ 1 := by
  by_cases hx : x ∈ Y.Q γ
  · rw [← Y.φ_sum γ x hx]
    exact Finset.single_le_sum (f := fun δ => Y.φ γ δ x) (fun δ _ => Y.φ_nonneg γ δ x)
      (Finset.mem_univ γ)
  · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]

/-- The closed inner box lies in the domain. -/
theorem Icc_subset_Q (γ : ι) : Icc (Y.lo γ) (Y.hi γ) ⊆ Y.Q γ :=
  (Y.Icc_subset_outerBox γ).trans (Y.outerBox_subset_Q γ)

/-- The energy is controlled by the square integrals over the inner boxes. -/
theorem exists_energy_le :
    ∃ C, 0 ≤ C ∧ ∀ u : ι → Fin 3 → Coord → Fib, Y.IsForm u →
      Y.energy u ≤ C * ∑ γ, ∫ x in Icc (Y.lo γ) (Y.hi γ), ∑ i, ‖u γ i x‖ ^ 2 := by
  choose μ hμ Λ hbd using fun γ => exists_weight_bounds (isCompact_Icc (a := Y.lo γ) (b := Y.hi γ))
    (fun i j => (Y.N_smooth γ i j).continuousOn.mono (Y.Icc_subset_Q γ))
    fun x hx => Y.N_pos γ x (Y.Icc_subset_Q γ hx)
  refine ⟨∑ γ, (1 + |Λ γ|), Finset.sum_nonneg fun γ _ => by positivity, fun u hu => ?_⟩
  rw [energy, pairing, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  have hI : IsCompact (Icc (Y.lo γ) (Y.hi γ)) := isCompact_Icc
  have hsum : IntegrableOn (fun x => ∑ i, ‖u γ i x‖ ^ 2) (Icc (Y.lo γ) (Y.hi γ)) :=
    (continuousOn_finsetSum _ fun i _ =>
      ((hu.smooth γ i).continuousOn.mono (Y.Icc_subset_Q γ)).norm.pow 2).integrableOn_compact hI
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (Y.lo γ) (Y.hi γ))
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h =>
      hx (openBox_subset_Icc _ _ (Y.φ_support γ h))], ← integral_const_mul]
  refine setIntegral_mono_on
    (Y.integrable_φ_mul (Y.continuousOn_density hu hu γ)).integrableOn (hsum.const_mul _)
    hI.measurableSet fun x hx => ?_
  have h0 := Y.density_nonneg u (Y.Icc_subset_Q γ hx)
  have h1 : Y.density u u γ x ≤ (1 + |Λ γ|) * ∑ i, ‖u γ i x‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => real_inner_le_norm _ _).trans ?_
    have h2 := (hbd γ x hx (u γ)).2
    have h3 : ∑ i, ‖u γ i x‖ * ‖weight (Y.N γ) (u γ) i x‖ ≤
        (∑ i, ‖u γ i x‖ ^ 2 + ∑ i, ‖weight (Y.N γ) (u γ) i x‖ ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖u γ i x‖ -
        ‖weight (Y.N γ) (u γ) i x‖)]
    have h4 : Λ γ * ∑ i, ‖u γ i x‖ ^ 2 ≤ |Λ γ| * ∑ i, ‖u γ i x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg ‖u γ i x‖, abs_nonneg (Λ γ)]
  refine (mul_le_of_le_one_left h0 (Y.φ_le_one γ x)).trans (h1.trans ?_)
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun δ => 1 + |Λ δ|)
    (fun δ _ => by positivity) (Finset.mem_univ γ)) (Finset.sum_nonneg fun i _ => sq_nonneg _)

end Model

end Gauge.CylinderDecay

end
