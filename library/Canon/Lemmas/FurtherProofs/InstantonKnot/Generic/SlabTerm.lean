/-
Perturbations of the Chern-Simons function of a slice on a slab of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedSmoothTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LineTerm

/-!
# Weighted slice terms on a slab

A part of a four-manifold is a slab if it is a part of a cylinder.  A perturbation of the
Chern-Simons function on the slices of a slab, multiplied by a function of the time with compact
support, is a perturbation of the equation of anti-self-duality on the four-manifold.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isWeightedTermAlong`: the perturbation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [CompactSpace N] {T' : MetricFrame J N 3}
  {j : OpenPartialHomeomorph (ℝ × N) M} {K O : Set ℝ}

/-- The derivatives of a smooth function with compact support. -/
private theorem exists_iteratedDeriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (m : ℕ) : ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C := by
  obtain ⟨C, hC⟩ := (hφ.continuous_iteratedFDeriv (m := m)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv m)
  refine ⟨C, fun t => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC t

/-- A function of the time on a cylinder as a cut-off on the manifold. -/
private theorem exists_isSharedCutoff (h : T'.cylinder.IsIdentification T j) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOj : ∀ t ∈ O, ∀ y, (t, y) ∈ j.source) :
    ∃ (ρ : ℝ → ℝ) (δ : ℝ) (χ' : M → ℝ), ContDiff ℝ ∞ ρ ∧ IsCompact (tsupport ρ) ∧ tsupport ρ ⊆ O ∧
      T'.cylinder.IsSharedCutoff T j δ (fun p => ρ p.1) χ' ∧
        ∀ p : ℝ × N, p.1 ∈ K → (fun p => ρ p.1) =ᶠ[𝓝 p] 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨ρ, h1, h0, hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ) (n := ⊤)
    hK.isClosed hKL
  have hs : tsupport ρ ⊆ L :=
    closure_minimal (fun t ht => by_contra fun h => ht (h0 _ h)) hL.isClosed
  have hs' : tsupport (fun p : ℝ × N => ρ p.1) ⊆ tsupport ρ ×ˢ univ :=
    fun p hp => ⟨tsupport_comp_subset_preimage ρ continuous_fst hp, mem_univ _⟩
  have hρc := hL.of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨δ, χ', hχ⟩ := h.exists_isSharedCutoff (χ := fun p : ℝ × N => ρ p.1)
    (ρ.contMDiff.comp contMDiff_fst) ((hρc.prod isCompact_univ).of_isClosed_subset
      (isClosed_tsupport _) hs') (fun p hp => hOj _ (hLO (hs (hs' hp).1)) _)
    fun p => abs_le.2 ⟨by linarith [(hρ p.1).1], (hρ p.1).2⟩
  exact ⟨ρ, δ, χ', ρ.contMDiff.contDiff, hρc, hs.trans hLO, hχ, fun p hp =>
    continuous_fst.continuousAt.eventually (h1.filter_mono (nhds_le_nhdsSet hp))⟩

variable {F : QuaternionBundle T} [FiniteDimensional ℝ E'] [J.Boundaryless]
  {G : QuaternionBundle T'}
  (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j) (hO : IsOpen O)
  (hOj : ∀ t ∈ O, ∀ y, (t, y) ∈ j.source) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
  (hc : HasCompactSupport φ) (h0 : tsupport φ ⊆ O)
include hj hO hOj hφ hc h0

/-- The derivatives of forms on a slab which are cut off. -/
private theorem exists_orderSize_le (m : ℕ) : ∃ B : ℝ≥0, ∀ a, F.IsConnection a → ∀ p : ℝ × N,
    G.cylinder.forms.orderSize m (fun p => φ p.1 • a (j p)) p ≤
      B * j.source.indicator (F.forms.orderSize m a ∘ j) p := by
  obtain ⟨ρ, D, χ', -, -, -, hρ, h1⟩ := exists_isSharedCutoff hj.toIsIdentification hc hO h0 hOj
  obtain ⟨B, hB⟩ := T'.exists_orderSize_smul_le m hφ (exists_iteratedDeriv_le hφ hc)
  refine ⟨B, fun a ha p => ?_⟩
  by_cases hp : p.1 ∈ tsupport φ
  · have h2 : (fun p => ρ p.1 • a (j p)) =ᶠ[𝓝 p] a ∘ j := by
      filter_upwards [h1 p hp] with q hq
      rw [hq, Pi.one_apply, one_smul, Function.comp_apply]
    have h3 := hB _ G.cylinder.forms _ (hρ.isSmooth_smul_comp hj.forms ha.1) p
    rw [MetricBundle.orderSize_congr_of_eventuallyEq m h2] at h3
    rw [indicator_of_mem (hOj _ (h0 hp) _)]
    refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans_le (h3.trans_eq (congrArg _
      (hj.forms.orderSize_comp m (hOj _ (h0 hp) _) (ha.1.isSmoothAt _))))
    filter_upwards [h2] with q hq
    rw [hq, Function.comp_apply]
  · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m]
    · exact zero_le
    · exact fun h' => hp (tsupport_comp_subset_preimage φ continuous_fst
        (tsupport_smul_subset_left (fun p : ℝ × N => φ p.1) _ h'))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace N] [BorelSpace N] [T2Space N]

/-- **Weighted slice terms on a slab are perturbations**, and these are smooth if the terms are. -/
theorem exists_isWeightedTermAlong (S : SliceTerm G) :
    ∃ P : Perturbation F, F.IsWeightedTermAlong j S φ O P.toFun ∧
      P.support = j '' (Prod.fst ⁻¹' tsupport φ) ∧ (S.IsSmoothTerm → P.HasSmoothBounds) := by
  have := J.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have hφ' := exists_iteratedDeriv_le hφ hc
  have hS {f g : ℝ × N → ℝ≥0∞} (hfg : EqOn f g (Prod.fst ⁻¹' tsupport φ)) :
      EqOn ((S.perturbation φ hφ hφ').majorant.toFun f)
        ((S.perturbation φ hφ hφ').majorant.toFun g) (Prod.fst ⁻¹' tsupport φ) := fun p hp =>
    S.majorant_perturbation_congr hφ hφ' fun _ y =>
      hfg (show (p.1, y) ∈ Prod.fst ⁻¹' tsupport φ from hp)
  obtain ⟨ρ, δ, χ', hρ, hρc, hρO, hχ, h1⟩ :=
    exists_isSharedCutoff hj.toIsIdentification hc hO h0 hOj
  have hC := (isClosed_tsupport φ).preimage (continuous_fst (X := ℝ) (Y := N))
  obtain ⟨P, hP, hPJ, hPA⟩ := hχ.exists_perturbation (F' := G.cylinder)
    (Q := S.perturbation φ hφ hφ') (C := Prod.fst ⁻¹' tsupport φ) h1 hj (fun _ _ => hS) hC
      subset_rfl
  obtain ⟨B, hB⟩ := exists_orderSize_le (F := F) hj hO hOj hρ hρc hρO 2
  refine ⟨P, fun A _ t ht y => ?_, hP, fun hS' => hχ.hasSmoothBounds h1 hj (fun _ _ => hS) hC
    (hS'.hasSmoothBounds_perturbation hφ hφ') hB hP hPJ hPA⟩
  rw [hPA, indicator_of_mem (j.map_source (hOj t ht y)), j.left_inv (hOj t ht y)]
  refine (S.perturbation_toFun hφ hφ' _ _).trans ?_
  by_cases ht' : t ∈ tsupport φ
  · refine congrArg (fun b => φ t • headForm 3 ℍ[ℝ] (S.toFun b y)) (funext fun z =>
      PiLp.ext fun i => ?_)
    show ρ t • A (j (t, z)) i.succ = A (j (t, z)) i.succ
    rw [(h1 (t, z) ht').eq_of_nhds, Pi.one_apply, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport ht', zero_smul, zero_smul]

end FurtherProofs.InstantonKnot.QuaternionBundle
