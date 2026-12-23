/-
Averages of differential forms on spaces of sections over the points of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.IntegralForm

/-!
# Averages of forms on spaces of sections

Forms on a space of sections which depend smoothly on a point of a manifold, such as a time or a
point of the base, are averaged with a smooth weight of compact support.  The exterior derivative of
the average is the average of the exterior derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothForm F J 𝒟 O Ω`: the forms `Ω q` depend
  smoothly on the point `q` in `O`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.integral`: the exterior derivative of an
  average.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]

namespace MetricBundle

/-- The forms `Ω q` on the sections in `𝒟` depend smoothly on the point `q` in `O`. -/
def IsSmoothForm (F : MetricBundle T V) (J : ModelWithCorners ℝ E' H') (𝒟 : Set (M → V))
    (O : Set Q) (Ω : Q → SectionForm M V k) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → V}, IsOpen U → F.IsSmoothFamily U B → MapsTo B U 𝒟 → ∀ v,
      ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ) ∞ (fun z : P × Q => (Ω z.2).pullback B z.1 v) (U ×ˢ O)

variable {F : MetricBundle T V} {𝒟 : Set (M → V)} {O : Set Q} {Ω : Q → SectionForm M V k}
  {Ω' : Q → SectionForm M V (k + 1)} {χ : Q → ℝ}

/-- Multiples by a function with support in `O` are smooth everywhere. -/
theorem IsSmoothForm.smul (hΩ : F.IsSmoothForm J 𝒟 O Ω) (hO : IsOpen O)
    (hχ : ContMDiff J 𝓘(ℝ) ∞ χ) (hχO : tsupport χ ⊆ O) :
    F.IsSmoothForm J 𝒟 univ fun q => χ q • Ω q := fun {P _ _ _ U B} hU hB h𝒟 v z hz => by
  by_cases h : z.2 ∈ O
  · have h1 := ((hΩ hU hB h𝒟 v).contMDiffAt ((hU.prod hO).mem_nhds ⟨hz.1, h⟩))
    exact ((hχ.comp contMDiff_snd).contMDiffAt.smul h1).contMDiffWithinAt
  · have h1 : ∀ᶠ z' : P × Q in 𝓝 z, χ z'.2 = 0 :=
      continuous_snd.continuousAt.eventually
        ((notMem_tsupport_iff_eventuallyEq.1 fun h' => h (hχO h')))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
    filter_upwards [h1] with z' hz'
    show χ z'.2 * _ = 0
    rw [hz', zero_mul]

variable [IsManifold J ∞ Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] {μ : Measure Q}
  [IsFiniteMeasureOnCompacts μ]

private theorem IsExtDeriv.integral_aux {K : Set Q} (h : ∀ q, F.IsExtDeriv 𝒟 (Ω q) (Ω' q))
    (hΩ : F.IsSmoothForm J 𝒟 univ Ω) (hK : IsCompact K) (h0 : ∀ q ∉ K, Ω q = 0) :
    F.IsExtDeriv 𝒟 (.integral μ Ω) (.integral μ Ω') := by
  refine isExtDeriv_of_apply fun {P _ _ _ U B} hU hB h𝒟 => ?_
  have hs := hΩ hU hB h𝒟
  have h0' (p : P) (v : Fin k → P) : ∀ q ∉ K, (Ω q).pullback B p v = 0 := fun q hq => by
    rw [h0 q hq]
    rfl
  have h1 (v : Fin k → P) {p : P} (hp : p ∈ U) :
      (SectionForm.integral μ Ω).pullback B p v = ∫ q, (Ω q).pullback B p v ∂μ :=
    SectionForm.integral_apply (((hs v).continuousOn.comp_continuous (Continuous.prodMk_right p)
      fun q => ⟨hp, mem_univ q⟩).integrable_of_hasCompactSupport (HasCompactSupport.intro hK
        (h0' p v)))
  refine ⟨fun v => (contDiffOn_integral_of_compact hU (hs v) hK fun p => h0' p v).congr
    fun p hp => h1 v hp, fun p hp v => ?_⟩
  have h2 (v : Fin k → P) (w : P) : _root_.fderiv ℝ
      (fun p => (SectionForm.integral μ Ω).pullback B p v) p w =
        ∫ q, _root_.fderiv ℝ (fun p => (Ω q).pullback B p v) p w ∂μ := by
    rw [← fderiv_integral_of_compact hU (hs v) hK (fun p => h0' p v) hp]
    have h3 : (fun p => (SectionForm.integral μ Ω).pullback B p v) =ᶠ[𝓝 p]
        fun p => ∫ q, (Ω q).pullback B p v ∂μ :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun p hp => h1 v hp
    rw [h3.fderiv_eq]
  have h3 (v : Fin k → P) (w : P) :
      Integrable (fun q => _root_.fderiv ℝ (fun p => (Ω q).pullback B p v) p w) μ :=
    (((ParametricManifoldIntegral.contMDiffOn_fderiv hU (hs v)).continuousOn.comp_continuous
      (Continuous.prodMk_right p) fun q => ⟨hp, mem_univ q⟩).clm_apply
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun q hq => by
          have h4 : (fun p => (Ω q).pullback B p v) = fun _ => 0 := funext fun p => h0' p v q hq
          exact congrArg (· w) ((congrArg (_root_.fderiv ℝ · p) h4).trans
            (congrFun (fderiv_fun_const _) p)))
  have h4 (q : Q) : ∑ i : Fin (k + 1), (((-1 : ℤ) ^ i.val : ℤ) : ℝ) *
      _root_.fderiv ℝ (fun p => (Ω q).pullback B p (i.removeNth v)) p (v i) =
        (Ω' q).pullback B p v := by
    rw [← (h q).extDeriv_eq hU hB h𝒟 p hp, extDeriv_apply ((h q).differentiableAt hU hB h𝒟 hp)]
    simp only [zsmul_eq_mul]
  have h5 : Integrable (fun q => (Ω' q).pullback B p v) μ := by
    simp only [← h4]
    exact integrable_finsetSum _ fun i _ => (h3 _ _).const_mul _
  refine Eq.trans ?_ (SectionForm.integral_apply h5).symm
  simp only [h2, zsmul_eq_mul, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (h3 _ _).const_mul _]
  exact integral_congr_ae (ae_of_all _ h4)

/-- **The exterior derivative of an average.** -/
theorem IsExtDeriv.integral (h : ∀ q ∈ O, F.IsExtDeriv 𝒟 (Ω q) (Ω' q))
    (hΩ : F.IsSmoothForm J 𝒟 O Ω) (hO : IsOpen O) (hχ : ContMDiff J 𝓘(ℝ) ∞ χ)
    (hχ' : HasCompactSupport χ) (hχO : tsupport χ ⊆ O) :
    F.IsExtDeriv 𝒟 (.integral μ fun q => χ q • Ω q) (.integral μ fun q => χ q • Ω' q) := by
  have h0 {q : Q} (hq : q ∉ tsupport χ) : χ q = 0 := image_eq_zero_of_notMem_tsupport hq
  refine IsExtDeriv.integral_aux (fun q => ?_) (hΩ.smul hO hχ hχO) hχ' fun q hq => by
    rw [h0 hq, zero_smul]
  by_cases hq : q ∈ O
  · exact (h q hq).const_smul (χ q)
  · rw [h0 fun h' => hq (hχO h'), zero_smul, zero_smul]
    exact isExtDeriv_of_apply fun {P _ _ _ U B} _ _ _ => ⟨fun v => contDiffOn_const (c := (0 : ℝ)),
      fun p _ v => (Finset.sum_eq_zero fun i _ => by
        have h1 : (fun q => (0 : SectionForm M V k).pullback B q (i.removeNth v)) =
          fun _ => 0 := rfl
        rw [h1, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, smul_zero])⟩

end MetricBundle

end FurtherProofs.InstantonKnot
