/-
Smooth families of sections over orbifolds as smooth maps to the sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.SmoothFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FieldFamily

/-!
# Smooth families of sections of class `L²_1` over orbifolds

Smooth sections with support in one compact set which depend smoothly on finitely many parameters
are a smooth map from the parameters to the sections of class `L²_1`: they are the images of one
function under a smooth family of fields of linear maps.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_contDiff_isJet`,
  `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.contDiff_jets`: the map is smooth.
* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.isJet_iteratedDeriv`: its derivatives.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

/-- The derivative of a path in a Lebesgue space is the pointwise derivative. -/
private theorem ae_eq_of_hasDerivAt {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ → Lp V 2 μ} {v : Lp V 2 μ} {f : ℝ → X → V}
    {g : X → V} {r : ℝ} (hu : HasDerivAt u v r) (h : ∀ s, u s =ᵐ[μ] f s)
    (hf : ∀ x, HasDerivAt (fun s => f s x) (g x) r) : v =ᵐ[μ] g := by
  obtain ⟨t, -, ht0, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht' : Tendsto (fun k => r + t k) atTop (𝓝[≠] r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using ht.const_add r, .of_forall fun k => ?_⟩
    simpa using (ht0 k).ne'
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hasDerivAt_iff_tendsto_slope.1 hu).comp ht')).exists_seq_tendsto_ae
  have h1 (k : ℕ) : slope u r (r + t k) =ᵐ[μ] fun x => slope (fun s => f s x) r (r + t k) := by
    simp only [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r + t k - r)⁻¹ (u (r + t k) - u r),
      Lp.coeFn_sub (u (r + t k)) (u r), h (r + t k), h r] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4]
  filter_upwards [hlim, ae_all_iff.2 h1] with x h2 h3
  refine tendsto_nhds_unique h2 ?_
  have h4 := (hasDerivAt_iff_tendsto_slope.1 (hf x)).comp (ht'.comp hns.tendsto_atTop)
  exact h4.congr fun k => (h3 (ns k)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → X → V} {K : Set X}

/-- Multiples of a section with a smooth function of the parameter. -/
theorem IsSmooth.isSmoothFamily_smul {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) {v : X → V}
    (hv : F.IsSmooth v) : F.IsSmoothFamily univ fun p x => φ p • v x :=
  InstantonKnot.MetricBundle.IsSmooth.isSmoothFamily_smul hφ hv

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [FiniteDimensional ℝ V] (hf : F.IsSmoothFamily univ f) (hK : IsCompact K)
  (h0 : ∀ p, ∀ x ∉ K, f p x = 0)
include hf hK h0

/-- The members of the family are of class `L²_1`. -/
theorem IsSmoothFamily.exists_isJet (p : P) : ∃ J : F.jets, F.IsJet J.1 (f p) :=
  (hf.isSmooth (mem_univ p)).exists_isJet (HasCompactSupport.intro hK (h0 p))

variable [FiniteDimensional ℝ P]

/-- A smooth family of sections with support in a compact set is a smooth map to the sections of
class `L²_1`. -/
theorem exists_contDiff_isJet :
    ∃ J : P → F.jets, ContDiff ℝ ∞ J ∧ ∀ p, F.IsJet (J p).1 (f p) := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have hA : (trivial T ℝ).IsFieldFamily F K fun p x => .toSpanSingleton ℝ (f p x) :=
    ⟨hK, fun p x hx => by rw [h0 p x hx, ContinuousLinearMap.toSpanSingleton_zero], fun hw =>
      F.cover.isParallelPairing_smul.isSmoothFamily hw.isSmoothFamily hf⟩
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ, hθ1, hθ0, -⟩ := exists_isSmoothFunction_one_nhds I hK.isClosed hKK
  obtain ⟨J, hJ⟩ := (isSmooth_trivial (T := T).2 hθ).exists_isJet (HasCompactSupport.intro hK' hθ0)
  refine ⟨fun p => hA.jetMap p J, hA.contDiff_jetMap.clm_apply contDiff_const, fun p => ?_⟩
  convert hA.isJet_jetMap hJ p using 1
  funext x
  by_cases hx : x ∈ K
  · simp [hθ1.self_of_nhdsSet x hx]
  · simp [h0 p x hx]

/-- **A smooth family of sections** with support in a compact set is a smooth map to the sections of
class `L²_1`. -/
theorem IsSmoothFamily.contDiff_jets {J : P → F.jets} (hJ : ∀ p, F.IsJet (J p).1 (f p)) :
    ContDiff ℝ ∞ J := by
  obtain ⟨J', h, hJ'⟩ := exists_contDiff_isJet hf hK h0
  rwa [funext fun p => Subtype.ext ((hJ p).eq (hJ' p))]

omit hf hK h0 in
/-- **The derivatives of a family with one parameter.** -/
theorem IsSmoothFamily.isJet_iteratedDeriv {f : ℝ → X → V} (hf : F.IsSmoothFamily univ f)
    (hK : IsCompact K) (h0 : ∀ r, ∀ x ∉ K, f r x = 0) {J : ℝ → F.jets}
    (hJ : ∀ r, F.IsJet (J r).1 (f r)) (m : ℕ) (r : ℝ) :
    F.IsJet (iteratedDeriv m J r).1 fun x => iteratedDeriv m (fun s => f s x) r := by
  induction m generalizing f J with
  | zero => simpa using hJ r
  | succ m ih =>
    have h1 : F.IsSmoothFamily univ fun r x => _root_.deriv (fun s => f s x) r :=
      hf.fderiv isOpen_univ 1
    have h2 (r x) (hx : x ∉ K) : _root_.deriv (fun s => f s x) r = 0 := by simp [h0 _ x hx]
    simp only [iteratedDeriv_succ']
    refine ih h1 h2 fun r => ?_
    have h3 := ((hf.contDiff_jets hK h0 hJ).differentiable (by simp) r).hasDerivAt
    refine ⟨h1.isSmooth (mem_univ r), ?_, ?_⟩
    · exact ae_eq_of_hasDerivAt (F.jetValue.hasFDerivAt.comp_hasDerivAt r h3)
        (fun s => (hJ s).fst_ae_eq) fun x =>
          ((contDiffOn_univ.1 (hf.contDiffOn x)).differentiable (by simp) r).hasDerivAt
    · refine ae_eq_of_hasDerivAt (F.jetGradient.hasFDerivAt.comp_hasDerivAt r h3)
        (fun s => (hJ s).snd_ae_eq) fun x => ?_
      have h4 := ((contDiffOn_univ.1 ((hf.gradient isOpen_univ).contDiffOn x)).differentiable
        (by simp) r).hasDerivAt
      convert h4 using 1
      refine PiLp.ext fun i => ?_
      have h5 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).hasFDerivAt.comp_hasDerivAt r h4
      exact (hf.fderiv_deriv isOpen_univ (mem_univ r) 1 i x).symm.trans h5.deriv

end FurtherProofs.Orbifold.MetricBundle
