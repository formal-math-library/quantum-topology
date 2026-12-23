/-
Functionals on the values of the linearised equations on `T³ × [0, 1]`.
-/
import Canon.Lemmas.Gauge.NahmPole.SingularTest
import Canon.Lemmas.Gauge.NahmPole.Slab.Covector
import Canon.Lemmas.Gauge.NahmPole.Slab.Kernel

/-!
# Functionals near a Nahm pole

At the solution on the slab a covector times `ψ / y` is almost a solution of the transposed
equations.  For `λ > 3/2` it is a functional on `y^{λ-1} L²`, and its composition with the
linearisation on `y^λ H¹₀` is bounded in the norm of `y H¹₀`.

## Main results

* `KapustinWitten.NahmSlab.exists_functional`: this statement.
-/

open Set Filter MeasureTheory Real FurtherTheory.IntervalProduct
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

/-- Square integrable fields of functionals pair continuously with square integrable functions. -/
theorem exists_linearMap_eq_integral_apply {α V B : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup B] [Module ℝ B]
    (N : B →ₗ[ℝ] α → V →L[ℝ] ℝ) (hN : ∀ b, MemLp (N b) 2 ν) :
    ∃ Φ : B →ₗ[ℝ] Lp V 2 ν →L[ℝ] ℝ, ∀ b u, Φ b u = ∫ z, N b z (u z) ∂ν := by
  let M : B →ₗ[ℝ] Lp (V →L[ℝ] ℝ) 2 ν :=
    { toFun b := (hN b).toLp (N b)
      map_add' b b' := (MemLp.toLp_congr _ ((hN b).add (hN b')) (by rw [map_add])).trans
        (MemLp.toLp_add _ _)
      map_smul' r b := (MemLp.toLp_congr _ ((hN b).const_smul r) (by rw [map_smul])).trans
        (MemLp.toLp_const_smul r _) }
  refine ⟨((ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).lpPairing ν 2 2).toLinearMap ∘ₗ M,
    fun b u => ?_⟩
  refine (ContinuousLinearMap.lpPairing_eq_integral _ _ _).trans (integral_congr_ae ?_)
  filter_upwards [(hN b).coeFn_toLp] with z hz
  exact congrArg (fun L : V →L[ℝ] ℝ => L (u z)) hz

namespace NahmSlab

section Pointwise

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (τ : 𝔸 →L[ℝ] ℝ) (t : Fin 3 → 𝔸)

/-- The part of order zero of the transposed equations at `ψ / y` times the covector, times `y`. -/
def remainder (ψ : Coord → ℝ) (z : Coord) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] ℝ :=
  ψ z • zeroPart τ t (connection t (z 3), pole t (z 3) - (z 3)⁻¹ • ![t 0, t 1, t 2, 0]) -
    ∑ μ, fderiv ℝ ψ z (Pi.single μ 1) • symbol τ t μ

variable {τ t}

/-- The derivatives of `ψ / y`. -/
theorem fderiv_div_height {ψ : Coord → ℝ} {z : Coord} (hψ : DifferentiableAt ℝ ψ z) (hz : 0 < z 3)
    (μ : Fin 4) : fderiv ℝ (fun w => ψ w / w 3) z (Pi.single μ 1) =
      fderiv ℝ ψ z (Pi.single μ 1) / z 3 - ψ z * (Pi.single μ 1 : Coord) 3 / z 3 ^ 2 := by
  have h := hψ.hasFDerivAt.fun_mul ((hasDerivAt_inv hz.ne').comp_hasFDerivAt z
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z))
  rw [show fderiv ℝ (fun w => ψ w / w 3) z = _ from h.fderiv]
  simp
  ring

/-- **The transposed equations** at `ψ / y` times the covector. -/
theorem covector_eq_remainder_add (hτ : ∀ X Y, τ (X * Y) = τ (Y * X))
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) {ψ : Coord → ℝ} {z : Coord} (hψ : DifferentiableAt ℝ ψ z)
    (hz : 0 < z 3) (j : OneJet 𝔸 × OneJet 𝔸) {q : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hq : (j.1.1, j.2.1) = z 3 • q) :
    ψ z / z 3 * covector τ t (jetLinearization 1 0 (connection t (z 3)) (pole t (z 3)) j) =
      remainder τ t ψ z q + ∑ μ, symbol τ t μ
        (fderiv ℝ (fun w => ψ w / w 3) z (Pi.single μ 1) • (j.1.1, j.2.1) +
          (ψ z / z 3) • (j.1.2 μ, j.2.2 μ)) := by
  have hZ : zeroPart τ t (connection t (z 3), pole t (z 3) - (z 3)⁻¹ • ![t 0, t 1, t 2, 0]) q =
      zeroPart τ t (connection t (z 3), pole t (z 3)) q + (z 3)⁻¹ * symbol τ t 3 q := by
    have h : (connection t (z 3), pole t (z 3) - (z 3)⁻¹ • ![t 0, t 1, t 2, 0]) =
        (connection t (z 3), pole t (z 3)) - (z 3)⁻¹ • (0, ![t 0, t 1, t 2, 0]) :=
      Prod.ext (by simp) (by simp)
    rw [h, map_sub, map_smul, sub_apply, smul_apply, zeroPart_pole τ t hτ h01 h12 h20]
    simp
  rw [covector_linearization τ t (by simp [connection]) (by simp [connection])
    (by simp [connection]) (by simp [pole]), hq, remainder]
  simp only [sub_apply, smul_apply, map_add, map_smul, fderiv_div_height hψ hz, hZ, smul_eq_mul,
    Fin.sum_univ_four]
  simp
  field_simp
  ring

/-- The remainder is bounded and continuous. -/
theorem norm_remainder_le {ψ : Coord → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (h4 : ∀ z ∈ tsupport ψ, z 3 ≤ 1 / 4) : ∃ C, ∀ z : Coord, 0 < z 3 → ‖remainder τ t ψ z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hB' : ∀ μ, ∃ B, ∀ z : Coord, ‖fderiv ℝ ψ z (Pi.single μ 1)‖ ≤ B := fun μ =>
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).bounded_above_of_compact_support
      (hc.fderiv_apply ℝ _)
  choose B' hB' using hB'
  set M := 3 * π * (‖t 0‖ + ‖t 1‖ + ‖t 2‖)
  refine ⟨B * (‖zeroPart τ t‖ * M) + ∑ μ, B' μ * ‖symbol τ t μ‖, fun z hz => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun μ _ => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hB' μ z) (norm_nonneg _)))))
  by_cases h : z ∈ tsupport ψ
  · rw [norm_smul]
    refine mul_le_mul (hB z) ((zeroPart τ t).le_opNorm_of_le ?_) (norm_nonneg _)
      ((norm_nonneg _).trans (hB z))
    have hM : 0 ≤ M := by positivity
    exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg hM).2 fun ν =>
      (norm_pole_sub_le t hz (h4 z h) ν).1, (pi_norm_le_iff_of_nonneg hM).2 fun ν =>
        (norm_pole_sub_le t hz (h4 z h) ν).2⟩
  · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, norm_zero]
    have := (norm_nonneg _).trans (hB z)
    positivity

end Pointwise

/-- **Integration by parts** for the jets of one-forms in `y^s H¹₀`, `3/2 < s`, against `ψ / y`. -/
theorem integral_jet {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Submonoid 𝔸} {𝒰 : Atlas (bundle G) orientation} {s : ℝ}
    {j : Fin 𝒰.size → Coord → OneJet 𝔸} (hj : 𝒰.IsWeightedForm s j) (hs : 3 / 2 < s)
    {c : Fin 𝒰.size} (hm : MemLp (j c) 2 (volume.restrict (𝒰.region c))) {ψ : Coord → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψ𝒰 : tsupport ψ ∩ {z | 0 < z 3} ⊆ 𝒰.region c) (h4 : ∀ z ∈ tsupport ψ, z 3 ≤ 1 / 4)
    (μ : Fin 4) :
    IntegrableOn (fun z => fderiv ℝ (fun w => ψ w / w 3) z (Pi.single μ 1) •
        (unweight s (z 3) (j c z)).1 + (ψ z / z 3) • (unweight s (z 3) (j c z)).2 μ)
        (𝒰.region c) ∧
      ∫ z in 𝒰.region c, (fderiv ℝ (fun w => ψ w / w 3) z (Pi.single μ 1) •
        (unweight s (z 3) (j c z)).1 + (ψ z / z 3) • (unweight s (z 3) (j c z)).2 μ) = 0 := by
  have hO := 𝒰.isOpen_region c
  have h3 : ∀ z ∈ 𝒰.region c, 0 < z 3 := fun z hz => hz.2
  obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hc
  obtain ⟨B', hB'⟩ := ((hψ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (Pi.single μ 1 : Coord)))).bounded_above_of_compact_support
      (hc.fderiv_apply ℝ _)
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hB0' := (norm_nonneg _).trans (hB' 0)
  obtain ⟨l1, l2⟩ := Atlas.locallyIntegrableOn_unweight (lam := s) hm
  have hp : MemLp (fun z : Coord => z 3 ^ (s - 2)) 2 (volume.restrict (𝒰.region c)) :=
    memLp_of_norm_le (C := 1) (p := s - 2) ((continuous_apply 3).continuousOn.rpow_const fun z hz =>
      Or.inl (h3 z hz).ne') (by linarith) fun z hz => by
        rw [one_mul, norm_of_nonneg (rpow_nonneg (h3 z hz).le _)]
  have hm1 : MemLp (fun z => (j c z).1) 2 (volume.restrict (𝒰.region c)) :=
    (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)).comp_memLp' hm
  have hm2 : MemLp (fun z => (j c z).2 μ) 2 (volume.restrict (𝒰.region c)) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))).comp_memLp' hm
  have key : ∀ {f : Coord → Fin 4 → 𝔸}, MemLp f 2 (volume.restrict (𝒰.region c)) →
      IntegrableOn (fun z => z 3 ^ (s - 2) * ‖f z‖) (𝒰.region c) := fun hf =>
    hp.integrable_mul hf.norm
  refine (hj.isWeakGradientOn hm).integral_singular hO h3
    (hψ.contDiffOn.div (contDiff_apply ℝ ℝ 3).contDiffOn fun z hz => (h3 z hz).ne') hc hψ𝒰
    (fun z _ hz => by simp [image_eq_zero_of_notMem_tsupport hz]) (C := B + B') (fun z hz => ?_)
    (fun z hz => ?_) l1.aestronglyMeasurable (l2 μ).aestronglyMeasurable ?_ ?_
  · rw [norm_div, norm_of_nonneg (h3 z hz).le]
    exact div_le_div_of_nonneg_right (by linarith [hB z]) (h3 z hz).le
  · have hz3 := h3 z hz
    by_cases h : z ∈ tsupport ψ
    · rw [fderiv_div_height (hψ.differentiable (by simp) z) hz3]
      have h1 : ‖(Pi.single μ 1 : Coord) 3‖ ≤ 1 :=
        (norm_le_pi_norm _ 3).trans_eq (by rw [Pi.norm_single, norm_one])
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_mul, norm_pow, norm_of_nonneg hz3.le, add_div, add_comm]
      refine add_le_add ?_ ?_
      · exact div_le_div_of_nonneg_right ((mul_le_mul (hB z) h1 (norm_nonneg _) hB0).trans_eq
          (mul_one B)) (by positivity)
      · exact div_le_div₀ hB0' (hB' z) (by positivity) (by nlinarith [h4 z h])
    · have h0 : (fun w => ψ w / w 3) =ᶠ[𝓝 z] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 h).mono fun w hw => by simp [hw]
      rw [h0.fderiv_eq]
      simp
      positivity
  · refine (key hm1).congr_fun (fun z hz => ?_) hO.measurableSet
    have hz3 := h3 z hz
    show z 3 ^ (s - 2) * ‖(j c z).1‖ = ‖z 3 ^ s • (j c z).1‖ / z 3 ^ 2
    rw [norm_smul, norm_of_nonneg (rpow_nonneg hz3.le _), rpow_sub hz3, rpow_two]
    ring
  · refine (key (hm2.add (hm1.const_smul (if μ = 3 then s else (0 : ℝ))))).congr_fun
      (fun z hz => ?_) hO.measurableSet
    have hz3 := h3 z hz
    show z 3 ^ (s - 2) * ‖(j c z).2 μ + (if μ = 3 then s else 0) • (j c z).1‖ =
      ‖z 3 ^ (s - 1) • ((j c z).2 μ + (if μ = 3 then s else 0) • (j c z).1)‖ / z 3
    rw [norm_smul, norm_of_nonneg (rpow_nonneg hz3.le _), show s - 2 = s - 1 - 1 by ring,
      rpow_sub_one hz3.ne' (s - 1)]
    ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {𝒰 : Atlas (bundle G) orientation} {s : ℝ} {t : Fin 3 → 𝔸}
  {F : Fields (bundle G)}

/-- **The functionals.** -/
theorem exists_functional (h𝒰 : ∀ c, ∃ σ, IsFlatChart σ (𝒰.chart c))
    (hF : ∀ c, ∀ z ∈ 𝒰.region c, F.connectionIn (𝒰.chart c) (𝒰.triv c) z = connection t (z 3) ∧
      F.higgsIn (𝒰.chart c) (𝒰.triv c) z = pole t (z 3))
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (hs : 3 / 2 < s)
    {T : EdgeSobolev 𝒰 s →L[ℝ] EdgeLebesgue 𝒰 (s - 1)} (hT : IsLinearisationOn flatMetric F T)
    {ι : EdgeSobolev 𝒰 s →L[ℝ] EdgeSobolev 𝒰 1}
    (hι : ∀ u c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      unweight 1 (z 3) ((ι u).rep c z).1 = unweight s (z 3) (u.rep c z).1 ∧
        unweight 1 (z 3) ((ι u).rep c z).2 = unweight s (z 3) (u.rep c z).2)
    {c : Fin 𝒰.size} {ψ : Coord → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hψ𝒰 : tsupport ψ ∩ {z | 0 < z 3} ⊆ 𝒰.region c) (h4 : ∀ z ∈ tsupport ψ, z 3 ≤ 1 / 4)
    {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) :
    ∃ ζ : EdgeSobolev 𝒰 1 →L[ℝ] ℝ, ∀ u,
      ∫ z in 𝒰.region c, ψ z * z 3 ^ (s - 2) * covector τ t ((T u).rep c z) = ζ (ι u) := by
  obtain ⟨σ, hσ⟩ := h𝒰 c
  have hO := 𝒰.isOpen_region c
  have hz01 : ∀ z ∈ 𝒰.region c, z 3 ∈ Ioo (0 : ℝ) 1 := fun z hz => hσ.mem_Ioo hz.1.1 hz.2
  have hco : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V},
      ContDiffOn ℝ ∞ f (Ioo 0 1) → ContinuousOn (fun z : Coord => f (z 3)) (𝒰.region c) :=
    fun hf => hf.continuousOn.comp (continuous_apply 3).continuousOn hz01
  have h3 : ContinuousOn (fun z : Coord => (z 3)⁻¹) (𝒰.region c) :=
    (continuous_apply 3).continuousOn.inv₀ fun z hz => (hz01 z hz).1.ne'
  -- the remainder is a functional on `y H¹₀`
  obtain ⟨C, hC⟩ := norm_remainder_le (τ := τ) (t := t) hψ hc h4
  have hN : MemLp (remainder τ t ψ) 2 (volume.restrict (𝒰.region c)) := by
    refine memLp_of_norm_le (C := C) (p := 0) ?_ (by norm_num) fun z hz => by
      simpa using hC z (hz01 z hz).1
    refine (hψ.continuous.continuousOn.smul ((zeroPart τ t).continuous.comp_continuousOn
      ((hco (contDiffOn_profiles t).1).prodMk ((hco (contDiffOn_profiles t).2.1).sub
        (h3.smul continuousOn_const))))).sub (continuousOn_finsetSum _ fun μ _ =>
          (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.smul
            continuousOn_const))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Lp ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) 2 (volume.restrict (𝒰.region c)) →L[ℝ] ℝ,
      ∀ v, Φ v = ∫ z in 𝒰.region c, remainder τ t ψ z (v z) := by
    obtain ⟨Φ, hΦ⟩ := exists_linearMap_eq_integral_apply
      (LinearMap.toSpanSingleton ℝ _ (remainder τ t ψ)) fun r => hN.const_smul r
    exact ⟨Φ 1, fun v => by simpa using hΦ 1 v⟩
  let pr : OneJet 𝔸 × OneJet 𝔸 →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
    (ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.fst ℝ _ _)
  let ζ : (edgeSobolevSubmodule 𝒰 1) →L[ℝ] ℝ :=
    Φ ∘L pr.compLpL 2 _ ∘L ContinuousLinearMap.proj c ∘L (edgeSobolevSubmodule 𝒰 1).subtypeL
  refine ⟨ζ, fun u => ?_⟩
  set q : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun z => (((ι u).rep c z).1.1, ((ι u).rep c z).2.1)
  have hζ : ∫ z in 𝒰.region c, remainder τ t ψ z (q z) = ζ (ι u) :=
    ((hΦ _).trans (integral_congr_ae (by
      filter_upwards [pr.coeFn_compLpL ((ι u).1 c)] with z hz
      exact congrArg (remainder τ t ψ z) hz))).symm
  have hq : MemLp q 2 (volume.restrict (𝒰.region c)) := pr.comp_memLp' (Lp.memLp ((ι u).1 c))
  have i0 : IntegrableOn (fun z => remainder τ t ψ z (q z)) (𝒰.region c) :=
    (hN.norm.integrable_mul hq.norm).mono ((ContinuousLinearMap.id ℝ
      ((Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hN.1 hq.1)
      (Eventually.of_forall fun z => ((remainder τ t ψ z).le_opNorm _).trans_eq (by simp))
  -- the derivatives are integrated by parts
  obtain ⟨w1, w2⟩ := u.isWeightedForm_rep
  have hj : MemLp (u.rep c) 2 (volume.restrict (𝒰.region c)) := Lp.memLp (u.1 c)
  have m1 : MemLp (fun z => (u.rep c z).1) 2 (volume.restrict (𝒰.region c)) :=
    (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' hj
  have m2 : MemLp (fun z => (u.rep c z).2) 2 (volume.restrict (𝒰.region c)) :=
    (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' hj
  let D : (Coord → OneJet 𝔸) → Fin 4 → Coord → Fin 4 → 𝔸 := fun j μ z =>
    fderiv ℝ (fun w => ψ w / w 3) z (Pi.single μ 1) • (unweight s (z 3) (j z)).1 +
      (ψ z / z 3) • (unweight s (z 3) (j z)).2 μ
  have p1 : ∀ μ, IntegrableOn (D (fun z => (u.rep c z).1) μ) (𝒰.region c) ∧
      ∫ z in 𝒰.region c, D (fun z => (u.rep c z).1) μ z = 0 :=
    integral_jet w1 hs m1 hψ hc hψ𝒰 h4
  have p2 : ∀ μ, IntegrableOn (D (fun z => (u.rep c z).2) μ) (𝒰.region c) ∧
      ∫ z in 𝒰.region c, D (fun z => (u.rep c z).2) μ z = 0 :=
    integral_jet w2 hs m2 hψ hc hψ𝒰 h4
  let L : Fin 4 → (Fin 4 → 𝔸) →L[ℝ] ℝ := fun μ => symbol τ t μ ∘L ContinuousLinearMap.inl ℝ _ _
  let R : Fin 4 → (Fin 4 → 𝔸) →L[ℝ] ℝ := fun μ => symbol τ t μ ∘L ContinuousLinearMap.inr ℝ _ _
  have i1 : ∀ μ, IntegrableOn (fun z => L μ (D (fun z => (u.rep c z).1) μ z) +
      R μ (D (fun z => (u.rep c z).2) μ z)) (𝒰.region c) := fun μ =>
    ((L μ).integrable_comp (p1 μ).1).add ((R μ).integrable_comp (p2 μ).1)
  have e1 : ∫ z in 𝒰.region c, ∑ μ, (L μ (D (fun z => (u.rep c z).1) μ z) +
      R μ (D (fun z => (u.rep c z).2) μ z)) = 0 := by
    rw [integral_finsetSum _ fun μ _ => i1 μ]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [integral_add ((L μ).integrable_comp (p1 μ).1) ((R μ).integrable_comp (p2 μ).1),
      (L μ).integral_comp_comm (p1 μ).1, (R μ).integral_comp_comm (p2 μ).1, (p1 μ).2, (p2 μ).2,
      map_zero, map_zero, add_zero]
  refine Eq.trans ?_ hζ
  refine (integral_congr_ae ?_).trans ((integral_add i0
    (integrable_finsetSum _ fun μ _ => i1 μ)).trans (by rw [e1, add_zero]))
  filter_upwards [hT u c, hι u c, ae_restrict_mem hO.measurableSet] with z h1 h2 hz
  have hz3 := (hz01 z hz).1
  have hJ : ((unweight s (z 3) (u.rep c z).1).1, (unweight s (z 3) (u.rep c z).2).1) =
      z 3 • q z := by
    rw [← h2.1, ← h2.2]
    simp [unweight, q]
  have hL := covector_eq_remainder_add hτ h01 h12 h20 (hψ.differentiable (by simp) z) hz3
    (unweight s (z 3) (u.rep c z).1, unweight s (z 3) (u.rep c z).2) hJ
  obtain ⟨a1, a2⟩ := hF c z hz
  rw [h1, linearization, a1, a2, hσ.gram_eq_one hz.1.1, hσ.divCoeff_eq_zero hz.1.1, map_smul,
    smul_eq_mul]
  have hy : z 3 ^ (s - 2) * z 3 ^ (1 - s) = (z 3)⁻¹ := by
    rw [← rpow_add hz3, ← rpow_neg_one]
    ring_nf
  refine Eq.trans (by rw [mul_assoc, ← mul_assoc (z 3 ^ (s - 2)), hy]; ring) (hL.trans
    (congrArg _ (Finset.sum_congr rfl fun μ _ => Eq.trans (congrArg (symbol τ t μ) ?_)
      (map_add (symbol τ t μ) _ _))))
  exact Prod.ext (by simp [D]) (by simp [D])

end NahmSlab

end KapustinWitten

end
