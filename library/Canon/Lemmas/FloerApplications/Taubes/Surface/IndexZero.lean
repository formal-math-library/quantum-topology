/-
An operator of Cauchy-Riemann type with a large mass on a punctured surface has the index zero.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSolution

/-!
# An operator of index zero on a punctured surface

The operator `f ↦ df(X) + i df(iX) + r f̄` with a large mass `r` is bijective on the functions that
decay exponentially at the positive ends and grow less than every exponential at the negative ones.

## Main result

* `FarFloer.Taubes.exists_forall_hasSurfaceIndex_zero`
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ} {H : v.Domain → ℝ}
  {p : v.Domain}

/-- An operator that is bijective on the fields has the index zero. -/
theorem hasSurfaceIndex_zero (h : ∀ g ∈ surfaceFields v σ, ∃! f, f ∈ surfaceFields v σ ∧
    surfaceOperator v X T f = g) : HasSurfaceIndex v σ X T 0 := by
  refine ⟨⟨0, 0, fun j => j.elim0, fun _ i => i.elim0, 0⟩, ⟨fun j => j.elim0, fun i => i.elim0,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, fun g hg y => ?_⟩,
    rfl⟩
  obtain ⟨f, ⟨hf, hfg⟩, h1⟩ := h g hg
  refine ⟨(f, y), ⟨hf, Prod.ext ?_ (Subsingleton.elim _ _)⟩, fun ⟨f', y'⟩ ⟨hf', h2⟩ =>
    Prod.ext (h1 f' ⟨hf', ?_⟩) (Subsingleton.elim _ _)⟩
  · simpa [SingularInstanton.Border.extend] using hfg
  · simpa [SingularInstanton.Border.extend] using congrArg Prod.fst h2

/-- Exponential bounds are bounds with a weight. -/
private theorem isBigO_exp_iff_eventually {s : ℤˣ} {H : v.Domain → ℝ} {a : ℝ}
    (hH : ∀ᶠ z in 𝓝[≠] p, H z = a * (endCoordinate v p s z).re) :
    (f =O[𝓝[≠] p] fun z => Real.exp (-a * (endCoordinate v p s z).re)) ↔
      ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖Real.exp (H z) • f z‖ ≤ C := by
  rw [isBigO_iff]
  refine exists_congr fun C => eventually_congr (hH.mono fun z hz => ?_)
  rw [hz, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), mul_comm]

/-- The functions with a weight. -/
private def weightedFields (v : Parametrisation M) (H : v.Domain → ℝ) : Set (v.Domain → ℂ) :=
  {f | (∀ p ∈ v.punctures, f p = 0) ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
    ∃ C, ∀ z, ‖Real.exp (H z) • f z‖ ≤ C}

/-- Two heights, at the positive and at the negative ends, near a puncture. -/
private theorem eventually_height {H H' : v.Domain → ℝ}
    (hH : IsHeight v σ (fun p => if σ p = 1 then 1 else 0) H)
    (hH' : IsHeight v σ (fun p => if σ p = 1 then 0 else 1) H') (hp : p ∈ v.punctures) (δ ε : ℝ) :
    ∀ᶠ z in 𝓝[≠] p, δ * H z + ε * H' z =
      (if σ p = 1 then δ else ε) * (endCoordinate v p (σ p) z).re := by
  filter_upwards [hH.eventually_eq p hp, hH'.eventually_eq p hp] with z h1 h2
  rw [h1, h2]
  split_ifs <;> ring

/-- The fields have all small weights at the positive ends and all weights at the negative ones. -/
private theorem eventually_mem_weightedFields [CompactSpace v.Domain] [T2Space v.Domain]
    {H H' : v.Domain → ℝ} (hH : IsHeight v σ (fun p => if σ p = 1 then 1 else 0) H)
    (hH' : IsHeight v σ (fun p => if σ p = 1 then 0 else 1) H') (hf : f ∈ surfaceFields v σ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ε > 0, f ∈ weightedFields v fun z => δ * H z + ε * H' z := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ v.punctures, σ p = 1 →
      f =O[𝓝[≠] p] fun z => Real.exp (-δ * (endCoordinate v p (σ p) z).re) := by
    refine (eventually_all_finset _).2 fun p hp => ?_
    by_cases hσ : σ p = 1
    · obtain ⟨δ₀, hδ₀, h2⟩ := (hf.2.2 p hp).1 hσ
      filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ _
      refine h2.trans (.of_bound 1 ?_)
      filter_upwards [(tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop 0] with z hz
      rw [hσ, Units.val_one, Int.cast_one, one_mul] at hz
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
        Real.exp_le_exp, hσ]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hδ.2) hz
    · exact Eventually.of_forall fun _ h => absurd h hσ
  filter_upwards [h1] with δ hδ ε hε
  refine ⟨hf.1, hf.2.1, exists_norm_le_of_punctures ?_ fun p hp => ?_⟩
  · exact (Real.continuous_exp.comp_continuousOn ((hH.contMDiffOn.continuousOn.const_mul δ).add
      (hH'.contMDiffOn.continuousOn.const_mul ε))).smul hf.2.1.continuousOn
  · refine (isBigO_exp_iff_eventually (eventually_height hH hH' hp δ ε)).1 ?_
    by_cases hσ : σ p = 1
    · simpa only [if_pos hσ] using hδ p hp hσ
    · simpa only [if_neg hσ] using (hf.2.2 p hp).2 ((Int.units_eq_one_or _).resolve_left hσ) ε hε

/-- Functions with all these weights are fields. -/
private theorem mem_surfaceFields [T1Space v.Domain]
    {H H' : v.Domain → ℝ} (hH : IsHeight v σ (fun p => if σ p = 1 then 1 else 0) H)
    (hH' : IsHeight v σ (fun p => if σ p = 1 then 0 else 1) H') {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ ε ∈ Ioc (0 : ℝ) 1, f ∈ weightedFields v fun z => δ * H z + ε * H' z) :
    f ∈ surfaceFields v σ := by
  have h1 := hf 1 ⟨one_pos, le_rfl⟩
  have h2 (p) (hp : p ∈ v.punctures) (ε) (hε : ε ∈ Ioc (0 : ℝ) 1) : f =O[𝓝[≠] p] fun z =>
      Real.exp (-(if σ p = 1 then δ else ε) * (endCoordinate v p (σ p) z).re) :=
    (isBigO_exp_iff_eventually (eventually_height hH hH' hp δ ε)).2
      ((hf ε hε).2.2.imp fun C hC => .of_forall hC)
  refine ⟨h1.1, h1.2.1, fun p hp => ⟨fun hσ => ⟨δ, hδ, ?_⟩, fun hσ ε hε => ?_⟩⟩
  · simpa only [if_pos hσ] using h2 p hp 1 ⟨one_pos, le_rfl⟩
  · have h3 := h2 p hp (min ε 1) ⟨lt_min hε one_pos, min_le_right _ _⟩
    rw [if_neg (by rw [hσ]; decide)] at h3
    refine h3.trans (.of_bound 1 ?_)
    filter_upwards [(tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop 0] with z hz
    rw [hσ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      Real.exp_le_exp, hσ]
    linarith [mul_le_mul_of_nonneg_right (min_le_left ε 1) hz]

/-- At the negative ends the weight `1` is the weakest. -/
private theorem weightedFields_one [CompactSpace v.Domain] [T1Space v.Domain]
    {H H' : v.Domain → ℝ} (hH' : IsHeight v σ (fun p => if σ p = 1 then 0 else 1) H') {δ ε : ℝ}
    (hε : ε ≤ 1) (hf : f ∈ weightedFields v fun z => δ * H z + ε * H' z) :
    f ∈ weightedFields v fun z => δ * H z + 1 * H' z := by
  obtain ⟨h1, h2, C, hC⟩ := hf
  obtain ⟨D, hD⟩ := exists_norm_le_of_punctures (F := fun z => Real.exp ((1 - ε) * H' z))
    (Real.continuous_exp.comp_continuousOn (hH'.contMDiffOn.continuousOn.const_mul (1 - ε)))
    fun p hp => ⟨1, by
      filter_upwards [hH'.eventually_eq p hp,
        (tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop 0] with z h3 h4
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, h3]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hε) ?_
      split_ifs with hσ
      · rw [zero_mul]
      · rw [(Int.units_eq_one_or _).resolve_left hσ, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_one_mul] at h4
        rw [one_mul, (Int.units_eq_one_or _).resolve_left hσ]
        linarith⟩
  refine ⟨h1, h2, D * C, fun z => ?_⟩
  have h3 : Real.exp (δ * H z + 1 * H' z) • f z =
      Real.exp ((1 - ε) * H' z) • Real.exp (δ * H z + ε * H' z) • f z := by
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [h3, norm_smul]
  exact mul_le_mul (hD z) (hC z) (norm_nonneg _) ((norm_nonneg _).trans (hD z))

/-- The derivative of a height is bounded. -/
private theorem IsHeight.exists_norm_surfaceOperator_le [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) {a : v.Domain → ℝ}
    (hH : IsHeight v σ a H) :
    ∃ C : ℝ, ∀ z, ‖surfaceOperator v X 0 (fun z => (H z : ℂ)) z‖ ≤ C := by
  refine exists_norm_le_of_punctures (contMDiffOn_surfaceOperator
    (fun z hz => exists_isCoordinate hX hz) contMDiffOn_const
      (ofRealCLM.contMDiff.comp_contMDiffOn hH.contMDiffOn)).continuousOn fun p hp => ⟨|a p|, ?_⟩
  filter_upwards [hH.eventually_surfaceOperator hX hp] with z hz
  rw [hz, norm_mul, norm_real, norm_conj, norm_endTurn, mul_one, Real.norm_eq_abs]

/-- **The operator with a large mass** has the index zero. -/
theorem exists_forall_hasSurfaceIndex_zero [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, HasSurfaceIndex v σ X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) 0 := by
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun p => if σ p = 1 then 1 else 0
  obtain ⟨H', hH'⟩ := exists_isHeight v σ fun p => if σ p = 1 then 0 else 1
  obtain ⟨K, hK⟩ := hH.exists_norm_surfaceOperator_le hX
  obtain ⟨K', hK'⟩ := hH'.exists_norm_surfaceOperator_le hX
  obtain ⟨r₀, hr₀⟩ := exists_forall_existsUnique_weighted hX (K + K')
  refine ⟨r₀, fun r hr => hasSurfaceIndex_zero fun g hg => ?_⟩
  -- solutions with weights
  have h1 {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
      (hg : g ∈ weightedFields v fun z => δ * H z + ε * H' z) :
      ∃! f, f ∈ (weightedFields v fun z => δ * H z + ε * H' z) ∧
        surfaceOperator v X (fun _ => r • (conjCLE : ℂ →L[ℝ] ℂ)) f = g := by
    refine hr₀ r hr _ ?_ (fun z hz => ?_) g hg.1 hg.2.1 hg.2.2
    · exact (contMDiffOn_const.mul hH.contMDiffOn).add (contMDiffOn_const.mul hH'.contMDiffOn)
    · have h2 {H : v.Domain → ℝ} (hH : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H v.interior) :
          ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (H z : ℂ)) z := fun z =>
        mdifferentiableAt_of_contMDiffOn (ofRealCLM.contMDiff.comp_contMDiffOn hH)
      have h3 : (fun z => ((δ * H z + ε * H' z : ℝ) : ℂ)) =
          δ • (fun z => (H z : ℂ)) + ε • fun z => (H' z : ℂ) := by
        funext z
        simp
      rw [h3, surfaceOperator_add
        (fun z hz => (h2 hH.contMDiffOn z hz).const_smul δ)
        (fun z hz => (h2 hH'.contMDiffOn z hz).const_smul ε),
        surfaceOperator_smul (h2 hH.contMDiffOn), surfaceOperator_smul (h2 hH'.contMDiffOn)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hδ.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans (hK z)
      · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hε.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hε.2).trans (hK' z)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨δ, hδ, hgδ⟩ := (h2.and (eventually_mem_weightedFields hH hH' hg)).exists
  obtain ⟨f, ⟨hf, hfg⟩, h3⟩ := h1 hδ ⟨one_pos, le_rfl⟩ (hgδ 1 one_pos)
  have hfs : f ∈ surfaceFields v σ := mem_surfaceFields hH hH' hδ.1 fun ε hε => by
    obtain ⟨f', ⟨hf', hfg'⟩, -⟩ := h1 hδ hε (hgδ ε hε.1)
    rwa [← h3 f' ⟨weightedFields_one hH' hε.2 hf', hfg'⟩]
  refine ⟨f, ⟨hfs, hfg⟩, fun f' ⟨hfs', hfg'⟩ => ?_⟩
  obtain ⟨δ, ⟨hδ, hgδ⟩, hfδ, hfδ'⟩ := ((h2.and (eventually_mem_weightedFields hH hH' hg)).and
    ((eventually_mem_weightedFields hH hH' hfs).and
      (eventually_mem_weightedFields hH hH' hfs'))).exists
  exact (h1 hδ ⟨one_pos, le_rfl⟩ (hgδ 1 one_pos)).unique ⟨hfδ' 1 one_pos, hfg'⟩ ⟨hfδ 1 one_pos, hfg⟩

end FarFloer.Taubes
