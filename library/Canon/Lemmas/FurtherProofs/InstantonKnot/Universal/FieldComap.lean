/-
Fields of connections over a part of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionField

/-!
# Fields of connections over a part of a manifold

Let an open set of the manifold `L` be identified with an open set of the manifold `M`.  Sections
over `M` are cut off and carried to `L`.  A field of connections over `L` which sees the sections
only where the cut-off does not change them gives a field over `M`.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.cutSection`: sections carried to `L`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.exists_comap`: the field over `M`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {j : OpenPartialHomeomorph L M}

/-- **Smooth families are carried along identifications.** -/
theorem MetricBundle.IsIdentification.isSmoothFamilyAt_comp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : F'.IsIdentification F j)
    {f : P → M → V} {p : P} {x : L} (hx : x ∈ j.source) (hf : F.IsSmoothFamilyAt f p (j x)) :
    F'.IsSmoothFamilyAt (fun q => f q ∘ j) p x := by
  have h1 := h.symm.contMDiffAt_transition (k := T'.index x) (l := T.index (j x))
    (j.map_source hx) (by rw [j.left_inv hx]; exact T'.mem_source_index x) (T.mem_source_index _)
  have h2 : ContMDiffAt (𝓘(ℝ, P).prod I') (𝓘(ℝ, P).prod I) ∞ (Prod.map id j) (p, x) :=
    contMDiffAt_id.prodMap (h.contMDiffAt hx)
  have h3 : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, V) ∞
      ((fun z : P × M => F.read (T.index (j x)) (f z.1) z.2) ∘ Prod.map id j) (p, x) :=
    ContMDiffAt.comp (p, x) hf h2
  have h4 := h1.comp (p, x) ((h.contMDiffAt hx).comp (p, x) (contMDiffAt_snd (I := 𝓘(ℝ, P))))
  refine (h4.clm_apply h3).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (j.open_source.mem_nhds hx)] with z hz
  have hz' : j.symm (j z.2) = z.2 := j.left_inv hz
  simp [MetricBundle.transition_apply, MetricBundle.read, hz']

namespace QuaternionBundle

/-- Sections over `M` are restricted to `L` and cut off by `χ`. -/
def cutSection (j : OpenPartialHomeomorph L M) (χ : L → ℝ) (V : Type*) [AddCommGroup V]
    [Module ℝ V] : (M → V) →ₗ[ℝ] L → V where
  toFun f x := χ x • f (j x)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

section Cut

variable {χ : L → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Where the cut-off is one, sections do not change. -/
theorem cutSection_eventuallyEq {x : L} (hx : χ =ᶠ[𝓝 x] 1) (f : M → V) :
    cutSection j χ V f =ᶠ[𝓝 x] f ∘ j := by
  filter_upwards [hx] with y hy
  exact (congrArg (· • f (j y)) hy).trans (one_smul ℝ _)

variable [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  (h : F'.IsIdentification F j) (hχ : ContMDiff I' 𝓘(ℝ) ∞ χ) (hχj : tsupport χ ⊆ j.source)
include h hχ hχj

/-- Smooth sections are carried to smooth sections. -/
theorem isSmooth_cutSection {f : M → V} (hf : F.IsSmooth f) :
    F'.IsSmooth (cutSection j χ V f) := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ j.source
  · exact .smul (hχ x) ((h.isSmoothAt_comp_iff hx).2 (hf.isSmoothAt _))
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hx' => hx (hχj hx')] with y hy
    exact (congrArg (· • f (j y)) hy).trans (zero_smul ℝ _)

/-- Smooth families are carried to smooth families. -/
theorem isSmoothFamily_cutSection {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {B : P → M → V} (hU : IsOpen U) (hB : F.IsSmoothFamily U B) :
    F'.IsSmoothFamily U (fun p => cutSection j χ V (B p)) ∧ ∀ p ∈ U,
      variation (fun p => cutSection j χ V (B p)) p = cutSection j χ V ∘ₗ variation B p := by
  refine ⟨(MetricBundle.isSmoothFamily_iff_forall hU).2 fun p hp x => ?_, fun p hp =>
    LinearMap.ext fun v => funext fun x => ?_⟩
  · by_cases hx : x ∈ j.source
    · exact (h.isSmoothFamilyAt_comp hx
        ((MetricBundle.isSmoothFamily_iff_forall hU).1 hB p hp _)).smul (hχ x)
    · refine ((MetricBundle.isSmoothFamily_iff_forall hU).1
        MetricBundle.isSmooth_zero.isSmoothFamily p hp x).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        (notMem_tsupport_iff_eventuallyEq.1 fun hx' => hx (hχj hx'))] with z hz
      exact (congrArg (· • B z.1 (j z.2)) hz).trans (zero_smul ℝ _)
  · exact congrArg (· v) (((((hB.contDiffOn (j x)).contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt).const_smul (χ x)).fderiv

end Cut

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'}

section Values

variable {χ : L → ℝ} (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {x : L}
  (hx : x ∈ j.source) (hχx : χ =ᶠ[𝓝 x] 1)
include h hx hχx

private theorem cutSection_gaugeTransform {u : M → ℍ[ℝ]} {u' : L → ℍ[ℝ]} (hu : F.IsSmooth u)
    (hu' : u' =ᶠ[𝓝 x] u ∘ j) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    cutSection j χ _ (F.gaugeTransform u A) x = F'.gaugeTransform u' (cutSection j χ _ A) x := by
  refine (cutSection_eventuallyEq hχx _).eq_of_nhds.trans (PiLp.ext fun i => ?_)
  rw [gaugeTransform_apply, MetricBundle.deriv_congr_of_eventuallyEq hu',
    h.deriv_comp hx (hu.isDiffAt _), (cutSection_eventuallyEq hχx A).eq_of_nhds, hu'.eq_of_nhds]
  rfl

private theorem cutSection_covForm {ξ : M → ℍ[ℝ]} (hξ : F.IsSmooth ξ)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : cutSection j χ _ (F.covForm A ξ) x =
      F'.covForm (cutSection j χ _ A) (cutSection j χ _ ξ) x := by
  refine (cutSection_eventuallyEq hχx _).eq_of_nhds.trans (PiLp.ext fun i => ?_)
  rw [covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq (cutSection_eventuallyEq hχx ξ),
    h.deriv_comp hx (hξ.isDiffAt _), (cutSection_eventuallyEq hχx A).eq_of_nhds,
    (cutSection_eventuallyEq hχx ξ).eq_of_nhds]
  rfl

omit [IsManifold I ∞ M] [IsManifold I' ∞ L] h hx in
private theorem cutSection_conjForm {u : M → ℍ[ℝ]} {u' : L → ℍ[ℝ]} (hu' : u' =ᶠ[𝓝 x] u ∘ j)
    (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    cutSection j χ _ (conjForm u a) x = conjForm u' (cutSection j χ _ a) x := by
  refine (cutSection_eventuallyEq hχx _).eq_of_nhds.trans (PiLp.ext fun i => ?_)
  show _ = (u' x)⁻¹ * cutSection j χ _ a x i * u' x
  rw [(cutSection_eventuallyEq hχx a).eq_of_nhds, hu'.eq_of_nhds]
  rfl

end Values

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **A field of connections over a part of a manifold** is one over the manifold. -/
theorem ConnectionField.exists_comap (h : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    {χ : L → ℝ} (hχ : ContMDiff I' 𝓘(ℝ) ∞ χ) (hχj : tsupport χ ⊆ j.source) {K O' : Set L}
    (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] 1)
    (hu : ∀ u ∈ F.gaugeGroup, ∃ u' ∈ F'.gaugeGroup, ∀ x ∈ K, u' =ᶠ[𝓝 x] u ∘ j)
    {𝒟' : Set (L → PiLp 2 fun _ : Fin n => ℍ[ℝ])} (hO'K : O' ⊆ K)
    (θ' : F'.ConnectionField 𝒟' O') (hθ' : θ'.SeesOnly K) :
    ∃ θ : F.ConnectionField {A | F.IsConnection A ∧ cutSection j χ _ A ∈ 𝒟'} (j '' O'),
      ∀ x ∈ O', (θ.toFun (j x)).support = j '' (θ'.toFun x).support ∧ ∀ A,
        (θ.toFun (j x)).form A = (θ'.toFun x).form (cutSection j χ _ A) ∘ₗ cutSection j χ _ ∧
        (θ.toFun (j x)).curvature A =
          ((θ'.toFun x).curvature (cutSection j χ _ A)).compLinearMap (cutSection j χ _) := by
  have hKj : K ⊆ j.source := fun x hx => hχj (subset_tsupport _ (by
    rw [Function.mem_support, (hK x hx).eq_of_nhds]
    exact one_ne_zero))
  have hj {y : M} (hy : y ∈ j '' O') : j.symm y ∈ O' ∧ j (j.symm y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [j.left_inv (hKj (hO'K hx))]
    exact ⟨hx, rfl⟩
  set C := cutSection j χ (PiLp 2 fun _ : Fin n => ℍ[ℝ])
  have key {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U)
      (hB : F.forms.IsSmoothFamily U B) (x : L) : ∀ p ∈ U,
        parameterForm (fun A => (θ'.toFun x).form (C A) ∘ₗ C) B p =
          parameterForm (θ'.toFun x).form (fun p => C (B p)) p := fun p hp => by
    rw [parameterForm, parameterForm, (isSmoothFamily_cutSection h.forms hχ hχj hU hB).2 p hp]
    rfl
  have hC {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) : F'.IsConnection (C A) :=
    ⟨isSmooth_cutSection h.forms hχ hχj hA.1, fun x i => by
      show (χ x • A (j x) i).re = 0
      rw [Quaternion.re_smul, hA.2, smul_zero]⟩
  have hE {A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {S : Set L} (hA : EqOn A A' (j '' S)) :
      EqOn (C A) (C A') S := fun x hx => congrArg (χ x • ·) (hA (mem_image_of_mem j hx))
  let θ (y : M) : F.PointConnection
      {A | A ∈ {A | F.IsConnection A ∧ C A ∈ 𝒟'} ∧ y ∈ j '' O'} y :=
    { form A := (θ'.toFun (j.symm y)).form (C A) ∘ₗ C
      curvature A := ((θ'.toFun (j.symm y)).curvature (C A)).compLinearMap C
      support := j '' (θ'.toFun (j.symm y)).support
      contDiffOn hU hB h𝒟 := ((θ'.toFun (j.symm y)).contDiffOn hU
        (isSmoothFamily_cutSection h.forms hχ hχj hU hB).1
          fun p hp => ⟨(h𝒟 hp).1.2, (hj (h𝒟 hp).2).1⟩).congr (key hU hB _)
      curvature_eq {P _ _ _ U B} hU hB h𝒟 p hp v := by
        obtain ⟨h1, h2⟩ := isSmoothFamily_cutSection h.forms hχ hχj hU hB
        have h3 := (θ'.toFun (j.symm y)).curvature_eq hU h1
          (fun p hp => ⟨(h𝒟 hp).1.2, (hj (h𝒟 hp).2).1⟩) p hp v
        rw [h2 p hp] at h3
        refine h3.trans (localCurvature_congr ?_ (mem_univ p) _ _).symm
        rw [nhdsWithin_univ]
        exact Filter.eventually_of_mem (hU.mem_nhds hp) (key hU hB _)
      form_gaugeTransform {A b u} hA hA' hu0 hb := by
        obtain ⟨u', hu', hu''⟩ := hu u hu0
        obtain ⟨hx, hxy⟩ := hj hA.2
        have hS := hθ' _ hx
        have h1 := (θ'.toFun (j.symm y)).form_gaugeTransform ⟨hA.1.2, hx⟩ (hC hA') hu' (hC hb)
        rw [(hu'' _ (hO'K hx)).eq_of_nhds, Function.comp_apply, hxy] at h1
        exact ((θ'.toFun (j.symm y)).form_congr
          (fun z hz => cutSection_gaugeTransform h (hKj (hS hz)) (hK z (hS hz)) hu0.1
            (hu'' z (hS hz)) A)
          fun z hz => cutSection_conjForm (hK z (hS hz)) (hu'' z (hS hz)) b).trans h1
      curvature_gaugeTransform {A u b} hA hA' hu0 hb := by
        obtain ⟨u', hu', hu''⟩ := hu u hu0
        obtain ⟨hx, hxy⟩ := hj hA.2
        have hS := hθ' _ hx
        have h1 := (θ'.toFun (j.symm y)).curvature_gaugeTransform ⟨hA.1.2, hx⟩ (hC hA') hu'
          fun i => hC (hb i)
        rw [(hu'' _ (hO'K hx)).eq_of_nhds, Function.comp_apply, hxy] at h1
        exact ((θ'.toFun (j.symm y)).curvature_congr
          (fun z hz => cutSection_gaugeTransform h (hKj (hS hz)) (hK z (hS hz)) hu0.1
            (hu'' z (hS hz)) A)
          fun i z hz => cutSection_conjForm (hK z (hS hz)) (hu'' z (hS hz)) (b i)).trans h1
      form_covForm {A ξ} hA hA' hξ hξ' := by
        obtain ⟨hx, hxy⟩ := hj hA.2
        have hS := hθ' _ hx
        have h1 := (θ'.toFun (j.symm y)).form_covForm ⟨hA.1.2, hx⟩ (hC hA')
          (isSmooth_cutSection h hχ hχj hξ) fun x => by
            show (χ x • ξ (j x)).re = 0
            rw [Quaternion.re_smul, hξ', smul_zero]
        rw [(cutSection_eventuallyEq (hK _ (hO'K hx)) ξ).eq_of_nhds, Function.comp_apply, hxy] at h1
        exact ((θ'.toFun (j.symm y)).form_congr (fun _ _ => rfl) fun z hz =>
          cutSection_covForm h (hKj (hS hz)) (hK z (hS hz)) hξ A).trans h1
      curvature_eq_zero {A ξ b i} hA hA' hξ hξ' hb := by
        obtain ⟨hx, hxy⟩ := hj hA.2
        have hS := hθ' _ hx
        have h1 := (θ'.toFun (j.symm y)).curvature_eq_zero (i := i)
          (b := Function.update (fun i => C (b i)) i (F'.covForm (C A) (cutSection j χ _ ξ)))
          ⟨hA.1.2, hx⟩ (hC hA') (isSmooth_cutSection h hχ hχj hξ) (fun x => by
            show (χ x • ξ (j x)).re = 0
            rw [Quaternion.re_smul, hξ', smul_zero]) (Function.update_self _ _ _)
        refine ((θ'.toFun (j.symm y)).curvature_congr (fun _ _ => rfl) fun k z hz => ?_).trans h1
        rcases eq_or_ne k i with rfl | hk
        · rw [Function.update_self, hb]
          exact cutSection_covForm h (hKj (hS hz)) (hK z (hS hz)) hξ A
        · rw [Function.update_of_ne hk]
      form_congr hA hb := (θ'.toFun (j.symm y)).form_congr (hE hA) (hE hb)
      curvature_congr hA hb := (θ'.toFun (j.symm y)).curvature_congr (hE hA) fun i => hE (hb i) }
  refine ⟨{ toFun := θ, isConnection := fun hA => hA.1, isSmoothAt := ?_, isSmoothFamilyAt := ?_ },
    fun x hx => ?_⟩
  · rintro A b _ hA hb ⟨x, hx, rfl⟩
    refine (h.isSmoothAt_comp_iff (hKj (hO'K hx))).1
      ((θ'.isSmoothAt hA.2 (hC hb) hx).congr_of_eventuallyEq ?_)
    filter_upwards [j.open_source.mem_nhds (hKj (hO'K hx))] with z hz
    exact congrArg (fun z => (θ'.toFun z).form (C A) (C b)) (j.left_inv hz)
  · intro P _ _ _ U B hU hB hB' p hp y hy v
    obtain ⟨h1, h2⟩ := isSmoothFamily_cutSection h.forms hχ hχj hU hB
    obtain ⟨hx, hxy⟩ := hj hy
    refine (h.symm.isSmoothFamilyAt_comp (hxy ▸ j.map_source (hKj (hO'K hx)))
      (θ'.isSmoothFamilyAt hU h1 (fun p hp => (hB' hp).2) p hp _ hx v)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (hU.mem_nhds hp)] with z hz
    exact (congrArg (fun f => (θ'.toFun (j.symm z.2)).form (C (B z.1)) (f v)) (h2 z.1 hz)).symm
  · have hx' := j.left_inv (hKj (hO'K hx))
    exact ⟨congrArg (fun x => j '' (θ'.toFun x).support) hx', fun A =>
      ⟨congrArg (fun x => (θ'.toFun x).form (C A) ∘ₗ C) hx',
        congrArg (fun x => ((θ'.toFun x).curvature (C A)).compLinearMap C) hx'⟩⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
