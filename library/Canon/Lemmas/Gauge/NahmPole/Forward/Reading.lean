/-
Cut-off readings of elements of the weighted space through systems on an inner product space.
-/
import Canon.Lemmas.Gauge.NahmPole.Forward.WeakGradient
import Canon.Lemmas.Gauge.NahmPole.JetChange
import Canon.Lemmas.Gauge.NahmPole.Refine.Bounds
import Canon.Lemmas.Analysis.NahmPole.WeightedSobolev
import Canon.Lemmas.Gauge.NahmPole.Complete

/-!
# Cut-off readings in a system on an inner product space

Let `N` read pairs of one-forms in a chart as values in an inner product space on which the
linearisation is a first order system `∑ a ∂ + b`.  For a cut-off `χ` the reading `χ N (a, ϕ)` of
an element of `y^λ H¹₀` is a function on `y > 0` with weak gradient, finite weighted norms and
image bounded by the linearisation and the derivative of the cut-off.

## Main definitions

* `KapustinWitten.EdgeSobolev.pairs`, `KapustinWitten.EdgeSobolev.pairDerivs`: the forms and
  their derivatives in a chart.
* `KapustinWitten.EdgeSobolev.cutReading`, `KapustinWitten.EdgeSobolev.cutDeriv`: the readings.
* `KapustinWitten.IsBlockSystem`: the system reads the linearisation.

## Main results

* `KapustinWitten.EdgeSobolev.isWeakGradientOn_cutReading`: the weak gradient.
* `KapustinWitten.IsBlockSystem.norm_system_le`: the image of the cut-off reading.
* `KapustinWitten.EdgeSobolev.exists_norm_rep_le`: where the cut-off is one the reading gives back
  the element.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

namespace EdgeSobolev

/-- The pair of one-forms `(a, ϕ)` of an element in a chart. -/
def pairs (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) (z : Coord) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
  ((unweight lam (z 3) (f.rep c z).1).1, (unweight lam (z 3) (f.rep c z).2).1)

/-- The partial derivatives of the pair of one-forms of an element in a chart. -/
def pairDerivs (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) (μ : Fin 4) (z : Coord) :
    (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
  ((unweight lam (z 3) (f.rep c z).1).2 μ, (unweight lam (z 3) (f.rep c z).2).2 μ)

variable (N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X)

/-- The pair of one-forms read by `N` and cut off by `χ`. -/
def cutReading (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) (χ : Coord → ℝ) : Coord → X :=
  (𝒰.region c).indicator fun z => χ z • N z (f.pairs c z)

/-- The derivatives of the cut-off reading. -/
def cutDeriv (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) (χ : Coord → ℝ) (μ : Fin 4) : Coord → X :=
  (𝒰.region c).indicator fun z =>
    χ z • (N z (f.pairDerivs c μ z) + fderiv ℝ N z (Pi.single μ 1) (f.pairs c z)) +
      fderiv ℝ χ z (Pi.single μ 1) • N z (f.pairs c z)

variable {N}

omit [FiniteDimensional ℝ 𝔸] in
theorem memLp_rep (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) :
    MemLp (f.rep c) 2 (volume.restrict (𝒰.region c)) :=
  Lp.memLp (f.1 c)

omit [FiniteDimensional ℝ 𝔸] in
/-- The forms and their derivatives take values in the Lie algebra. -/
theorem pairs_mem_fieldValues (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), f.pairs c z ∈ fieldValues G ∧
      ∀ μ, f.pairDerivs c μ z ∈ fieldValues G := by
  filter_upwards [f.isWeightedForm_rep.1.1 c, f.isWeightedForm_rep.2.1 c] with z h1 h2
  exact ⟨fun ν => ⟨Submodule.smul_mem _ _ (h1.1 ν), Submodule.smul_mem _ _ (h2.1 ν)⟩, fun μ ν =>
    ⟨Submodule.smul_mem _ _ (add_mem (h1.2 μ ν) (Submodule.smul_mem _ _ (h1.1 ν))),
      Submodule.smul_mem _ _ (add_mem (h2.2 μ ν) (Submodule.smul_mem _ _ (h2.1 ν)))⟩⟩

/-- The forms and their derivatives are locally integrable on the region. -/
theorem locallyIntegrableOn_pairs (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) :
    LocallyIntegrableOn (f.pairs c) (𝒰.region c) ∧
      ∀ μ, LocallyIntegrableOn (f.pairDerivs c μ) (𝒰.region c) := by
  obtain ⟨a1, a2⟩ := Atlas.locallyIntegrableOn_unweight (lam := lam)
    ((ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c))
  obtain ⟨b1, b2⟩ := Atlas.locallyIntegrableOn_unweight (lam := lam)
    ((ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c))
  have hprod : ∀ {p q : Coord → Fin 4 → 𝔸}, LocallyIntegrableOn p (𝒰.region c) →
      LocallyIntegrableOn q (𝒰.region c) →
      LocallyIntegrableOn (fun z => (p z, q z)) (𝒰.region c) := fun hp hq x hx => by
    obtain ⟨s, hs, hps⟩ := hp x hx
    obtain ⟨s', hs', hqs⟩ := hq x hx
    exact ⟨s ∩ s', inter_mem hs hs',
      (hps.mono_set inter_subset_left).prodMk (hqs.mono_set inter_subset_right)⟩
  exact ⟨hprod a1 b1, fun μ => hprod (a2 μ) (b2 μ)⟩

/-- The recorded derivatives are the weak gradient of the forms. -/
theorem isWeakGradientOn_pairs (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) :
    IsWeakGradientOn (𝒰.region c) (f.pairs c) (f.pairDerivs c) := by
  intro χ hχ hc hs μ
  obtain ⟨hp, hq⟩ := f.locallyIntegrableOn_pairs c
  have i1 := integrable_test_smul ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (Pi.single μ 1)) ((tsupport_fderiv_apply_subset ℝ _).trans hs) hp
  have i2 := integrable_test_smul hχ.continuous hc hs (hq μ)
  have h1 := f.isWeightedForm_rep.1.isWeakGradientOn (c := c)
    ((ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c)) χ hχ hc hs μ
  have h2 := f.isWeightedForm_rep.2.isWeakGradientOn (c := c)
    ((ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c)) χ hχ hc hs μ
  refine Prod.ext ?_ ?_
  · rw [fst_integral i1, Prod.fst_neg, fst_integral i2]
    exact h1
  · rw [snd_integral i1, Prod.snd_neg, snd_integral i2]
    exact h2

/-- **The weak gradient of the cut-off reading** on `y > 0`. -/
theorem isWeakGradientOn_cutReading (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size)
    (hN : ContDiffOn ℝ ∞ N (𝒰.region c)) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ∩ {z | 0 < z 3} ⊆ 𝒰.region c) :
    IsWeakGradientOn {z | 0 < z 3} (f.cutReading N c χ) (f.cutDeriv N c χ) := by
  have hO := 𝒰.isOpen_region c
  obtain ⟨hp, hq⟩ := f.locallyIntegrableOn_pairs c
  have hL := (f.isWeakGradientOn_pairs c).clm_apply hO
    (L := fun z => χ z • N z) (hχ.contDiffOn.smul hN) hp hq
  refine (hL.congr_ae (f' := f.cutReading N c χ) (g' := f.cutDeriv N c χ)
    (Eventually.of_forall fun z hz => by simp [cutReading, indicator_of_mem hz])
    fun μ => Eventually.of_forall fun z hz => ?_).extend hO (isClosed_tsupport χ) hχU ?_ ?_
  · simp only [cutDeriv, indicator_of_mem hz]
    rw [fderiv_fun_smul ((hχ.differentiable (by simp)) z)
      ((hN.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
    simp [smul_add]
    abel
  · intro z hz
    simp [cutReading, image_eq_zero_of_notMem_tsupport hz]
  · intro μ z hz
    simp [cutDeriv, image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
/-- A jet is bounded by its weighted value and derivatives. -/
theorem _root_.KapustinWitten.norm_le_unweight (lam : ℝ) {y : ℝ} (hy : 0 < y) (j : OneJet 𝔸) :
    ‖j‖ ≤ (1 + |lam|) * (y ^ (-lam) * ‖(unweight lam y j).1‖ +
      ∑ μ, y ^ (1 - lam) * ‖(unweight lam y j).2 μ‖) := by
  conv_lhs => rw [← weightJet_unweight lam hy j]
  generalize unweight lam y j = k
  have hA : 0 ≤ y ^ (-lam) * ‖k.1‖ := by positivity
  have hB : ∀ μ, 0 ≤ y ^ (1 - lam) * ‖k.2 μ‖ := fun μ => by positivity
  have hl := abs_nonneg lam
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_⟩
  · simp only [weightJet, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy _)]
    nlinarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => hB μ]
  · simp only [weightJet]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy _)]
    have h1 : y ^ (1 - lam) * ‖k.2 μ ν‖ ≤ ∑ μ, y ^ (1 - lam) * ‖k.2 μ‖ :=
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (k.2 μ) ν) (by positivity)).trans
        (Finset.single_le_sum (fun μ _ => hB μ) (Finset.mem_univ μ))
    have h2 : |if μ = 3 then lam else 0| ≤ |lam| := by split_ifs <;> simp
    have h3 : |if μ = 3 then lam else 0| * (y ^ (-lam) * ‖k.1 ν‖) ≤
        |lam| * (y ^ (-lam) * ‖k.1‖) :=
      mul_le_mul h2 (mul_le_mul_of_nonneg_left (norm_le_pi_norm k.1 ν) (by positivity))
        (by positivity) hl
    nlinarith [Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) => hB μ]

omit [FiniteDimensional ℝ 𝔸] in
/-- An element is bounded in a chart by its weighted forms and derivatives. -/
theorem norm_rep_le_pairs (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) {z : Coord} (hz : 0 < z 3) :
    ‖f.rep c z‖ ≤ (1 + |lam|) * (z 3 ^ (-lam) * ‖f.pairs c z‖ +
      ∑ μ, z 3 ^ (1 - lam) * ‖f.pairDerivs c μ z‖) :=
  norm_prod_le_iff.2
    ⟨(norm_le_unweight lam hz _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (norm_fst_le (f.pairs c z)) (by positivity))
        (Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left
          (norm_fst_le (f.pairDerivs c μ z)) (by positivity))) (by positivity)),
      (norm_le_unweight lam hz _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (norm_snd_le (f.pairs c z)) (by positivity))
        (Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left
          (norm_snd_le (f.pairDerivs c μ z)) (by positivity))) (by positivity))⟩

omit [FiniteDimensional ℝ 𝔸] in
/-- The weighted forms and derivatives are bounded by the element. -/
theorem norm_pairs_le (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size) {z : Coord} (hz : 0 < z 3) :
    z 3 ^ (-lam) * ‖f.pairs c z‖ ≤ ‖f.rep c z‖ ∧
      ∀ μ, z 3 ^ (1 - lam) * ‖f.pairDerivs c μ z‖ ≤ (1 + |lam|) * ‖f.rep c z‖ := by
  have e1 : z 3 ^ (-lam) * z 3 ^ lam = 1 := by
    rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero]
  have e2 : z 3 ^ (1 - lam) * z 3 ^ (lam - 1) = 1 := by
    rw [← Real.rpow_add hz, show 1 - lam + (lam - 1) = 0 by ring, Real.rpow_zero]
  set u : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := ((f.rep c z).1.1, (f.rep c z).2.1)
  set q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := fun μ => ((f.rep c z).1.2 μ, (f.rep c z).2.2 μ)
  have hu : ‖u‖ ≤ ‖f.rep c z‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le (f.rep c z).1).trans (norm_fst_le (f.rep c z)),
      (norm_fst_le (f.rep c z).2).trans (norm_snd_le (f.rep c z))⟩
  have hq : ∀ μ, ‖q μ‖ ≤ ‖f.rep c z‖ := fun μ => norm_prod_le_iff.2
    ⟨((norm_le_pi_norm (f.rep c z).1.2 μ).trans (norm_snd_le (f.rep c z).1)).trans
        (norm_fst_le (f.rep c z)),
      ((norm_le_pi_norm (f.rep c z).2.2 μ).trans (norm_snd_le (f.rep c z).2)).trans
        (norm_snd_le (f.rep c z))⟩
  have hP : f.pairs c z = z 3 ^ lam • u := rfl
  have hQ : ∀ μ, f.pairDerivs c μ z =
      z 3 ^ (lam - 1) • (q μ + (if μ = 3 then lam else 0) • u) := fun μ => rfl
  refine ⟨?_, fun μ => ?_⟩
  · rw [hP, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz _), ← mul_assoc, e1,
      one_mul]
    exact hu
  · rw [hQ, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz _), ← mul_assoc, e2,
      one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : |if μ = 3 then lam else 0| ≤ |lam| := by split_ifs <;> simp
    nlinarith [mul_le_mul h2 hu (norm_nonneg u) (abs_nonneg lam), hq μ]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- A weighted function supported in the region and bounded there by square integrable ones is
square integrable. -/
theorem memLp_weighted_indicator [NormedSpace ℝ X] {c : Fin 𝒰.size} {s : ℝ} {h : Coord → X}
    {φ : Coord → ℝ} (hh : AEStronglyMeasurable h (volume.restrict (𝒰.region c)))
    (hφ : MemLp φ 2 (volume.restrict (𝒰.region c)))
    (hle : ∀ᵐ z ∂volume.restrict (𝒰.region c), z 3 ^ s * ‖h z‖ ≤ φ z) :
    MemLp ((𝒰.region c).indicator fun z => z 3 ^ s • h z) 2 volume := by
  rw [memLp_indicator_iff_restrict (𝒰.isOpen_region c).measurableSet]
  have hs : AEStronglyMeasurable (fun z : Coord => z 3 ^ s) (volume.restrict (𝒰.region c)) :=
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.rpow_const fun z hz =>
      Or.inl (show (0 : ℝ) < z 3 from hz.2).ne').aestronglyMeasurable (𝒰.isOpen_region c).measurableSet
  refine hφ.of_le (hs.smul hh) ?_
  filter_upwards [hle, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzc
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hzc.2 _)]
  exact hz.trans (le_abs_self _)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- Weighting a function cut to the region. -/
theorem weighted_indicator (c : Fin 𝒰.size) (s : ℝ) (h : Coord → X) :
    NahmPole.weighted (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) s
        ((𝒰.region c).indicator h) = (𝒰.region c).indicator fun z => z 3 ^ s • h z := by
  funext z
  by_cases hz : z ∈ 𝒰.region c
  · simp [NahmPole.weighted, indicator_of_mem hz, show 0 < z 3 from hz.2]
  · simp [NahmPole.weighted_eq_zero, indicator_of_notMem hz]

omit [FiniteDimensional ℝ X] in
/-- The cut-off reading and its derivatives have finite weighted norms. -/
theorem memLp_weighted_cutReading (f : EdgeSobolev 𝒰 lam) (c : Fin 𝒰.size)
    (hN : ContDiffOn ℝ ∞ N (𝒰.region c)) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {B : ℝ}
    (hB : ∀ z ∈ tsupport χ ∩ 𝒰.region c,
      ‖N z‖ ≤ B ∧ ∀ μ : Fin 4, ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B) :
    MemLp (NahmPole.weighted (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) (-lam)
        (f.cutReading N c χ)) 2 volume ∧
      ∀ μ, MemLp (NahmPole.weighted (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)
        (1 - lam) (f.cutDeriv N c χ μ)) 2 volume := by
  have hO := 𝒰.isOpen_region c
  obtain ⟨hp, hq⟩ := f.locallyIntegrableOn_pairs c
  have hdχ : ∀ μ, Continuous fun z => fderiv ℝ χ z (Pi.single μ 1) := fun μ =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M₀, hM₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  choose M₁ hM₁ using fun μ : Fin 4 => (hdχ μ).bounded_above_of_compact_support
    (hχc.fderiv_apply ℝ (Pi.single μ 1))
  obtain ⟨R, hR⟩ := hχc.isCompact.exists_bound_of_continuousOn
    (continuous_apply (3 : Fin 4)).continuousOn
  have hdN : ∀ μ, ContinuousOn (fun z => fderiv ℝ N z (Pi.single μ 1)) (𝒰.region c) := fun μ =>
    (hN.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hm : ∀ {L : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X}
      {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}, ContinuousOn L (𝒰.region c) →
      LocallyIntegrableOn u (𝒰.region c) →
      AEStronglyMeasurable (fun z => L z (u z)) (volume.restrict (𝒰.region c)) := fun hL hu =>
    (locallyIntegrableOn_clm_apply hO hL hu).aestronglyMeasurable
  have hrep := (f.memLp_rep c).norm
  refine ⟨?_, fun μ => ?_⟩
  · rw [cutReading, weighted_indicator]
    refine memLp_weighted_indicator (hχ.continuous.aestronglyMeasurable.smul
      (hm hN.continuousOn hp)) (hrep.const_mul (|M₀| * |B|)) ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    have hz3 : 0 < z 3 := hz.2
    by_cases hs : z ∈ tsupport χ
    · rw [norm_smul, mul_assoc]
      calc z 3 ^ (-lam) * (‖χ z‖ * ‖N z (f.pairs c z)‖)
          ≤ z 3 ^ (-lam) * (|M₀| * (|B| * ‖f.pairs c z‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ((hM₀ z).trans (le_abs_self _)) ?_
              (norm_nonneg _) (abs_nonneg _)) (by positivity)
            exact ((N z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              ((hB z ⟨hs, hz⟩).1.trans (le_abs_self _)) (norm_nonneg _))
        _ = |M₀| * (|B| * (z 3 ^ (-lam) * ‖f.pairs c z‖)) := by ring
        _ ≤ |M₀| * (|B| * ‖f.rep c z‖) := by gcongr; exact (f.norm_pairs_le c hz3).1
    · simp only [image_eq_zero_of_notMem_tsupport hs, zero_smul, norm_zero, mul_zero]
      positivity
  · rw [cutDeriv, weighted_indicator]
    refine memLp_weighted_indicator ((hχ.continuous.aestronglyMeasurable.smul
      ((hm hN.continuousOn (hq μ)).add (hm (hdN μ) hp))).add
      ((hdχ μ).aestronglyMeasurable.smul (hm hN.continuousOn hp)))
      (hrep.const_mul (|B| * (|M₀| * (1 + |lam| + |R|) + |M₁ μ| * |R|))) ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    have hz3 : 0 < z 3 := hz.2
    by_cases hs : z ∈ tsupport χ
    · obtain ⟨hP, hQ⟩ := f.norm_pairs_le c hz3
      have hPy : z 3 ^ (1 - lam) * ‖f.pairs c z‖ ≤ |R| * ‖f.rep c z‖ := by
        rw [show (1 - lam) = 1 + -lam by ring, Real.rpow_add hz3, Real.rpow_one, mul_assoc]
        exact mul_le_mul ((le_abs_self _).trans ((hR z hs).trans (le_abs_self _))) hP
          (by positivity) (abs_nonneg _)
      have hop : ∀ {L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X} (p), ‖L‖ ≤ B →
          ‖L p‖ ≤ |B| * ‖p‖ := fun {L} p hL =>
        (L.le_opNorm p).trans (mul_le_mul_of_nonneg_right (hL.trans (le_abs_self _)) (norm_nonneg _))
      obtain ⟨hB1, hB2⟩ := hB z ⟨hs, hz⟩
      calc z 3 ^ (1 - lam) * ‖χ z • (N z (f.pairDerivs c μ z) +
              fderiv ℝ N z (Pi.single μ 1) (f.pairs c z)) +
              fderiv ℝ χ z (Pi.single μ 1) • N z (f.pairs c z)‖
          ≤ z 3 ^ (1 - lam) * (|M₀| * (|B| * ‖f.pairDerivs c μ z‖ + |B| * ‖f.pairs c z‖) +
              |M₁ μ| * (|B| * ‖f.pairs c z‖)) := by
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
              (by positivity) <;> rw [norm_smul]
            · exact mul_le_mul ((hM₀ z).trans (le_abs_self _))
                ((norm_add_le _ _).trans (add_le_add (hop _ hB1) (hop _ (hB2 μ))))
                (norm_nonneg _) (abs_nonneg _)
            · exact mul_le_mul ((hM₁ μ z).trans (le_abs_self _)) (hop _ hB1) (norm_nonneg _)
                (abs_nonneg _)
        _ = |B| * (|M₀| * (z 3 ^ (1 - lam) * ‖f.pairDerivs c μ z‖) +
              (|M₀| + |M₁ μ|) * (z 3 ^ (1 - lam) * ‖f.pairs c z‖)) := by ring
        _ ≤ |B| * (|M₀| * ((1 + |lam|) * ‖f.rep c z‖) +
              (|M₀| + |M₁ μ|) * (|R| * ‖f.rep c z‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (hQ μ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hPy (by positivity))) (abs_nonneg _)
        _ = _ := by ring
    · simp only [image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs,
        _root_.zero_apply, zero_smul, add_zero, norm_zero, mul_zero]
      positivity

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ X] in
/-- **Where the cut-off is one the reading gives back the element.** -/
theorem exists_norm_rep_le {c : Fin 𝒰.size} {B R : ℝ}
    {M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hMN : ∀ z ∈ 𝒰.region c, ∀ p ∈ fieldValues G, M z (N z p) = p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EdgeSobolev 𝒰 lam) (χ : Coord → ℝ), ∀ z ∈ 𝒰.region c, z 3 ≤ R →
      χ =ᶠ[𝓝 z] 1 → ‖M z‖ ≤ B → (∀ μ : Fin 4, ‖fderiv ℝ N z (Pi.single μ 1)‖ ≤ B) →
      f.pairs c z ∈ fieldValues G → (∀ μ, f.pairDerivs c μ z ∈ fieldValues G) →
      ‖f.rep c z‖ ≤ C * (z 3 ^ (-lam) * ‖f.cutReading N c χ z‖ +
        ∑ μ, z 3 ^ (1 - lam) * ‖f.cutDeriv N c χ μ z‖) := by
  refine ⟨(1 + |lam|) * (|B| + 4 * |B| ^ 3 * |R| + 4 * |B| ^ 2 * |R| + 1) * (|B| + 1),
    by positivity, fun f χ z hz hzR hχ hM hN hp hq => ?_⟩
  have hz3 : 0 < z 3 := hz.2
  have hχ1 : χ z = 1 := hχ.eq_of_nhds
  have hdχ : fderiv ℝ χ z = 0 := by rw [hχ.fderiv_eq]; exact fderiv_const_apply 1
  set p := f.pairs c z
  set a := z 3 ^ (-lam) * ‖f.cutReading N c χ z‖
  set b := fun μ => z 3 ^ (1 - lam) * ‖f.cutDeriv N c χ μ z‖
  have ha : 0 ≤ a := by positivity
  have hb : ∀ μ, 0 ≤ b μ := fun μ => by positivity
  have ev : f.cutReading N c χ z = N z p := by simp [cutReading, indicator_of_mem hz, hχ1, p]
  have ew : ∀ μ, f.cutDeriv N c χ μ z =
      N z (f.pairDerivs c μ z) + fderiv ℝ N z (Pi.single μ 1) p := fun μ => by
    simp [cutDeriv, indicator_of_mem hz, hχ1, hdχ, p]
  have h1 : z 3 ^ (-lam) * ‖p‖ ≤ |B| * a := by
    conv_lhs => rw [← hMN z hz p hp, ← ev]
    calc z 3 ^ (-lam) * ‖M z (f.cutReading N c χ z)‖
        ≤ z 3 ^ (-lam) * (|B| * ‖f.cutReading N c χ z‖) := by
          gcongr
          exact ((M z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hM.trans (le_abs_self _)) (norm_nonneg _))
      _ = |B| * a := by simp only [a]; ring
  have h2 : ∀ μ, z 3 ^ (1 - lam) * ‖f.pairDerivs c μ z‖ ≤ |B| * b μ + |B| ^ 3 * |R| * a := by
    intro μ
    have e : f.pairDerivs c μ z =
        M z (f.cutDeriv N c χ μ z - fderiv ℝ N z (Pi.single μ 1) p) := by
      rw [ew, add_sub_cancel_right, hMN z hz _ (hq μ)]
    rw [e]
    calc z 3 ^ (1 - lam) * ‖M z (f.cutDeriv N c χ μ z - fderiv ℝ N z (Pi.single μ 1) p)‖
        ≤ z 3 ^ (1 - lam) * (|B| * (‖f.cutDeriv N c χ μ z‖ + |B| * ‖p‖)) := by
          refine mul_le_mul_of_nonneg_left (((M z).le_opNorm _).trans (mul_le_mul
            (hM.trans (le_abs_self _)) ((norm_sub_le _ _).trans (add_le_add le_rfl
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                ((hN μ).trans (le_abs_self _)) (norm_nonneg _))))) (norm_nonneg _)
            (abs_nonneg _))) (by positivity)
      _ = |B| * b μ + |B| ^ 2 * (z 3 * (z 3 ^ (-lam) * ‖p‖)) := by
          simp only [b]
          rw [show (1 - lam) = 1 + -lam by ring, Real.rpow_add hz3, Real.rpow_one]
          ring
      _ ≤ |B| * b μ + |B| ^ 2 * (|R| * (|B| * a)) := by
          gcongr
          exact hzR.trans (le_abs_self _)
      _ = _ := by ring
  refine (f.norm_rep_le_pairs c hz3).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 (Finset.sum_le_sum fun μ _ => h2 μ))
    (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  show _ ≤ _ * (a + ∑ μ, b μ)
  have hs : 0 ≤ ∑ μ, b μ := Finset.sum_nonneg fun μ _ => hb μ
  set Q := |B| + 4 * |B| ^ 3 * |R| + 4 * |B| ^ 2 * |R| + 1
  have hQ : |B| + 4 * (|B| ^ 3 * |R|) ≤ Q * (|B| + 1) := by
    nlinarith [abs_nonneg B, mul_nonneg (pow_nonneg (abs_nonneg B) 2) (abs_nonneg R),
      mul_nonneg (pow_nonneg (abs_nonneg B) 3) (abs_nonneg R),
      mul_nonneg (pow_nonneg (abs_nonneg B) 4) (abs_nonneg R)]
  have hQ' : |B| ≤ Q * (|B| + 1) := by
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg B) 3) (abs_nonneg R)]
  rw [mul_assoc (1 + |lam|), mul_assoc (1 + |lam|)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hQ ha, mul_le_mul_of_nonneg_right hQ' hs]

end EdgeSobolev

/-- On the region of the chart `c` the system `∑ a ∂ + b` on `X` reads the linearisation through
`N` on pairs of one-forms with values in the Lie algebra and `I` on the values; `M` inverts
`N`. -/
structure IsBlockSystem (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (Fl : Fields P) (c : Fin 𝒰.size) (N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X)
    (M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (a : Fin 4 → Coord → X →L[ℝ] X)
    (b : Coord → X →L[ℝ] X) (I : Coord → Target 𝔸 →L[ℝ] X) : Prop where
  /-- The reading is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ N (𝒰.region c)
  /-- The symbols are smooth. -/
  contDiffOn_symbol : ∀ μ, ContDiffOn ℝ ∞ (a μ) (𝒰.region c)
  /-- The zero order term is continuous. -/
  continuousOn_zero : ContinuousOn b (𝒰.region c)
  /-- The inverse reading is continuous. -/
  continuousOn_inv : ContinuousOn M (𝒰.region c)
  /-- The reading of values is continuous. -/
  continuousOn_value : ContinuousOn I (𝒰.region c)
  /-- The reading is injective on the forms with values in the Lie algebra. -/
  left_inv : ∀ z ∈ 𝒰.region c, ∀ p ∈ fieldValues G, M z (N z p) = p
  /-- The system reads the linearisation. -/
  system : ∀ z ∈ 𝒰.region c, ∀ p ∈ fieldValues G, ∀ q : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸),
    (∀ μ, q μ ∈ fieldValues G) →
      ∑ μ, a μ z (N z (q μ) + fderiv ℝ N z (Pi.single μ 1) p) + b z (N z p) =
        I z (linearization g Fl (𝒰.chart c) (𝒰.triv c) z
          ((p.1, fun μ => (q μ).1), (p.2, fun μ => (q μ).2)))

omit [FiniteDimensional ℝ 𝔸] [FiniteDimensional ℝ X] in
/-- **The image of the cut-off reading** is bounded by the linearisation and the derivative of
the cut-off. -/
theorem IsBlockSystem.norm_system_le {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {Fl : Fields P} {c : Fin 𝒰.size} {N : Coord → ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] X}
    {M : Coord → X →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {a : Fin 4 → Coord → X →L[ℝ] X}
    {b : Coord → X →L[ℝ] X} {I : Coord → Target 𝔸 →L[ℝ] X}
    (h : IsBlockSystem g Fl c N M a b I) {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (hT : IsLinearisationOn g Fl T) (f : EdgeSobolev 𝒰 lam) (χ : Coord → ℝ) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c),
      z 3 ^ (1 - lam) * ‖∑ μ, a μ z (f.cutDeriv N c χ μ z) + b z (f.cutReading N c χ z)‖ ≤
        |χ z| * ‖I z‖ * ‖(T f).rep c z‖ + (∑ μ, |fderiv ℝ χ z (Pi.single μ 1)| * ‖a μ z‖) *
          ‖N z‖ * (z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) := by
  filter_upwards [hT f c, f.pairs_mem_fieldValues c,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hTz ⟨hp, hq⟩ hz
  have hz3 : 0 < z 3 := hz.2
  set p := f.pairs c z
  have e1 : z 3 ^ (1 - lam) • ∑ μ, a μ z (f.cutDeriv N c χ μ z) +
      z 3 ^ (1 - lam) • b z (f.cutReading N c χ z) = χ z • I z ((T f).rep c z) +
        ∑ μ, (fderiv ℝ χ z (Pi.single μ 1) * z 3 ^ (1 - lam)) • a μ z (N z p) := by
    rw [hTz, map_smul, ← smul_add, smul_comm (χ z)]
    have hs := h.system z hz p hp (fun μ => f.pairDerivs c μ z) hq
    rw [show (unweight lam (z 3) (f.rep c z).1, unweight lam (z 3) (f.rep c z).2) =
      ((p.1, fun μ => (f.pairDerivs c μ z).1), (p.2, fun μ => (f.pairDerivs c μ z).2)) from rfl,
      ← hs]
    simp only [EdgeSobolev.cutDeriv, EdgeSobolev.cutReading, indicator_of_mem hz, map_add, map_smul,
      Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
      mul_comm (fderiv ℝ χ z _) (z 3 ^ (1 - lam))]
    abel
  have hP : ‖p‖ = z 3 ^ lam * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖ := by
    rw [show p = z 3 ^ lam • ((f.rep c z).1.1, (f.rep c z).2.1) from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz3 _)]
  have hy : z 3 ^ (1 - lam) * z 3 ^ lam = z 3 := by
    rw [← Real.rpow_add hz3, sub_add_cancel, Real.rpow_one]
  calc z 3 ^ (1 - lam) * ‖∑ μ, a μ z (f.cutDeriv N c χ μ z) + b z (f.cutReading N c χ z)‖
      = ‖χ z • I z ((T f).rep c z) +
          ∑ μ, (fderiv ℝ χ z (Pi.single μ 1) * z 3 ^ (1 - lam)) • a μ z (N z p)‖ := by
        rw [← e1, ← smul_add, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hz3 _)]
    _ ≤ |χ z| * ‖I z‖ * ‖(T f).rep c z‖ +
          ∑ μ, |fderiv ℝ χ z (Pi.single μ 1)| * ‖a μ z‖ * ‖N z‖ * (z 3 ^ (1 - lam) * ‖p‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => ?_)))
        · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((I z).le_opNorm _) (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz3 _)]
          calc _ ≤ |fderiv ℝ χ z (Pi.single μ 1)| * z 3 ^ (1 - lam) *
                (‖a μ z‖ * (‖N z‖ * ‖p‖)) := by
                gcongr
                exact ((a μ z).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left ((N z).le_opNorm _) (norm_nonneg _))
            _ = _ := by ring
    _ = _ := by rw [hP, ← mul_assoc (z 3 ^ (1 - lam)), hy, Finset.sum_mul, Finset.sum_mul]

end KapustinWitten

end
