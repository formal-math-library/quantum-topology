/-
Smooth families of fields of linear maps between bundles over orbifolds, on spaces of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.FieldFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Difference
import Canon.Lemmas.FurtherProofs.Orbifold.Section
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Smooth families of fields of linear maps over orbifolds

Let fields of linear maps between the fibres of two bundles over an orbifold vanish off a compact
set and depend smoothly on a parameter and the point together, on the manifold over the orbifold.
Then they are a smooth map of the parameter to the bounded operators on square integrable sections
and on sections of class `L²_1`.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily F F' K A`: smooth families of fields.
* `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily.gradient`: their covariant derivatives.
* `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily.lpMap`,
  `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily.jetMap`: the operators on square integrable
  sections and on sections of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily.exists_contDiff_lpTop`: the fields are a
  smooth map to the space of bounded fields.
* `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily.contDiff_lpMap`,
  `FurtherProofs.Orbifold.MetricBundle.IsFieldFamily.contDiff_jetMap`: the operators depend
  smoothly on the parameter.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → M → V}

/-- A family is smooth if its products with functions of compact support are. -/
theorem isSmoothFamily_of_smul (h : ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ → HasCompactSupport θ →
    F.IsSmoothFamily univ fun p x => θ x • f p x) : F.IsSmoothFamily univ f := fun k z hz => by
  obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction I z.2) := inferInstance
  refine (((h φ φ.contMDiff φ.hasCompactSupport k).contMDiffAt
    ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds hz)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.eventually φ.eventuallyEq_one] with y hy
  exact congrArg (F.turn k y.2) ((one_smul ℝ _).symm.trans (congrArg (· • f y.1 y.2) hy.symm))

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (contDiff_leibnizMap exists_leftInverse leibnizMap leibnizMap_apply mapForm)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The fields `A p` of linear maps, which vanish off the compact set `K`, carry smooth sections of
`F` on the manifold over the orbifold to smooth families of sections of `F'`. -/
structure IsFieldFamily (F : MetricBundle T V) (F' : MetricBundle T W) (K : Set X)
    (A : P → X → V →L[ℝ] W) : Prop where
  isCompact : IsCompact K
  eq_zero (p : P) {x : X} : x ∉ K → A p x = 0
  isSmoothFamily_cover {w : Cover I X → V} : F.cover.IsSmooth w →
    F'.cover.IsSmoothFamily univ fun p y => A p (proj y) (w y)

namespace IsFieldFamily

variable {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set X} {A : P → X → V →L[ℝ] W}
  (hA : F.IsFieldFamily F' K A)
include hA

/-- The fields carry smooth sections to smooth families. -/
theorem isSmoothFamily {w : X → V} (hw : F.IsSmooth w) :
    F'.IsSmoothFamily univ fun p x => A p x (w x) := hA.isSmoothFamily_cover hw

variable [FiniteDimensional ℝ W]

/-- The products with a function of compact support are a family of fields on the manifold. -/
theorem smul {θ : Cover I X → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) :
    F.cover.IsFieldFamily F'.cover (tsupport θ) fun p y => θ y • A p (proj y) where
  isCompact := hc
  eq_zero p y hy := by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  isSmoothFamily hw := F'.cover.isParallelPairing_smul.isSmoothFamily
    (InstantonKnot.MetricBundle.isSmooth_trivial.2 hθ).isSmoothFamily (hA.isSmoothFamily_cover hw)

variable [FiniteDimensional ℝ V]

/-- The fields in a gauge. -/
theorem contMDiffOn_comp (k : T.cover.Index) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞ (fun z : P × Cover I X =>
      (F'.cover.turn k z.2 : W →L[ℝ] W) ∘L A z.1 (proj z.2) ∘L
        ((F.cover.turn k z.2).symm : V →L[ℝ] V)) (univ ×ˢ T.cover.source k) := by
  intro z hz
  obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction I z.2) := inferInstance
  refine ((((hA.smul φ.contMDiff φ.hasCompactSupport).contMDiffOn_comp k).contMDiffAt
    ((isOpen_univ.prod (T.cover.isOpen_source k)).mem_nhds hz)).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.eventually φ.eventuallyEq_one] with y hy
  have h : φ y.2 • A y.1 (proj y.2) = A y.1 (proj y.2) :=
    (congrArg (· • A y.1 (proj y.2)) hy).trans (one_smul ℝ _)
  rw [h]

/-- **The fields are a smooth map** of the parameter to the space of bounded fields. -/
theorem exists_contDiff_lpTop [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ P]
    (μ : Measure X) :
    ∃ a : P → Lp (V →L[ℝ] W) ∞ μ, ContDiff ℝ ∞ a ∧ ∀ p, a p =ᵐ[μ] A p := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := Cover I X)
  obtain ⟨s, hs, hps, L, hL, hKL⟩ := exists_measurable_section (I := I) hA.isCompact
  obtain ⟨L', hL', hLL⟩ := exists_compact_superset hL
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hL.isClosed hLL
  obtain ⟨a, ha, h⟩ := (hA.smul θ.contMDiff (.intro hL' hθ0)).exists_contDiff_lpTop (μ.map s)
  let C : Lp (V →L[ℝ] W) ∞ (μ.map s) →ₗᵢ[ℝ] Lp (V →L[ℝ] W) ∞ μ :=
    Lp.compMeasurePreservingₗᵢ ℝ s (hs.measurePreserving μ)
  refine ⟨fun p => C (a p), C.contDiff.comp ha, fun p => ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (a p) (hs.measurePreserving μ),
    (hs.measurePreserving μ).quasiMeasurePreserving.ae (h p)] with x h1 h2
  refine h1.trans (h2.trans ?_)
  by_cases hx : x ∈ K
  · rw [hθ1.self_of_nhdsSet _ (hKL hx), one_smul, hps]
  · rw [hps, hA.eq_zero p hx, smul_zero]

/-- The fields act on the components of one-forms. -/
theorem forms : F.forms.IsFieldFamily F'.forms K
    fun p x => (mapForm n (A p x).toLinearMap).toContinuousLinearMap where
  isCompact := hA.isCompact
  eq_zero p x hx := by
    rw [hA.eq_zero p hx]
    exact ContinuousLinearMap.ext fun a => PiLp.ext fun i => rfl
  isSmoothFamily_cover {a} ha := by
    refine InstantonKnot.MetricBundle.isSmoothFamily_of_smul fun θ hθ hc => ?_
    exact ((hA.smul hθ hc).forms.isSmoothFamily ha).congr fun p _ y => PiLp.ext fun i => rfl

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [T2Space X]

private theorem exists_gradient : ∃ D : P → X → V →L[ℝ] PiLp 2 fun _ : Fin n => W,
    F.IsFieldFamily F'.forms K D ∧ ∀ p y (w : Cover I X → V), F.cover.IsDiffAt w y →
      F'.cover.gradient (fun z => A p (proj z) (w z)) y =
        mapForm n (A p (proj y)).toLinearMap (F.cover.gradient w y) + D p (proj y) (w y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (p : P) := exists_deriv_field_of_isCompact (F := F) (F' := F') (T' := T)
    (S := fun _ => 1) (Y := A p)
    (fun w hw => (hA.isSmoothFamily_cover hw).isSmooth (p := p) (mem_univ p))
    (fun i y => by simp [Matrix.one_apply]) (fun _ _ => stronglyMeasurable_const)
    (fun _ _ => ⟨1, fun x _ i l => by rw [Matrix.one_apply]; split_ifs <;> simp⟩)
    hA.isCompact fun y hy w _ i => ?_
  · choose R _ _ h0 hR using h1
    let D (p : P) (x : X) : V →L[ℝ] PiLp 2 fun _ : Fin n => W :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i => R p i x
    have hD (p : P) (y : Cover I X) (w : Cover I X → V) (hw : F.cover.IsDiffAt w y) :
        F'.cover.gradient (fun z => A p (proj z) (w z)) y =
          mapForm n (A p (proj y)).toLinearMap (F.cover.gradient w y) + D p (proj y) (w y) := by
      refine PiLp.ext fun i => (hR p y w hw i).trans ?_
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rfl
    refine ⟨D, ⟨hA.isCompact, fun p x hx => ?_, fun {w} hw => ?_⟩, hD⟩
    · refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
      exact congrArg (fun L : V →L[ℝ] W => L v) (h0 p x hx i)
    · have h2 := ((hA.isSmoothFamily_cover hw).gradient isOpen_univ).sub
        (hA.forms.isSmoothFamily_cover (InstantonKnot.MetricBundle.isSmooth_gradient hw))
      refine h2.congr fun p _ y => ?_
      rw [hD p y w (hw.isDiffAt y)]
      exact (add_sub_cancel_left _ _).symm
  · have h2 : (fun z => A p (proj z) (w z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_proj.continuousAt.eventually
        (hA.isCompact.isClosed.isOpen_compl.mem_nhds hy)] with z hz
      rw [hA.eq_zero p hz]
      rfl
    rw [InstantonKnot.MetricBundle.deriv_eq_zero_of_notMem_tsupport i
      (notMem_tsupport_iff_eventuallyEq.2 h2)]
    simp [hA.eq_zero p hy]

/-- The covariant derivative of the fields. -/
def gradient : P → X → V →L[ℝ] PiLp 2 fun _ : Fin n => W := hA.exists_gradient.choose

/-- The covariant derivatives are a family of fields. -/
theorem isFieldFamily_gradient : F.IsFieldFamily F'.forms K hA.gradient :=
  hA.exists_gradient.choose_spec.1

/-- **The rule of Leibniz**, on the manifold over the orbifold. -/
theorem gradient_cover_apply (p : P) {w : Cover I X → V} {y : Cover I X}
    (hw : F.cover.IsDiffAt w y) : F'.cover.gradient (fun z => A p (proj z) (w z)) y =
      mapForm n (A p (proj y)).toLinearMap (F.cover.gradient w y) + hA.gradient p (proj y) (w y) :=
  hA.exists_gradient.choose_spec.2 p y w hw

/-- **The rule of Leibniz.** -/
theorem gradient_apply (p : P) {w : X → V} {x : X} (hw : F.IsDiffAt w x) :
    F'.gradient (fun y => A p y (w y)) x =
      mapForm n (A p x).toLinearMap (F.gradient w x) + hA.gradient p x (w x) := by
  have h := hA.gradient_cover_apply p hw.lift
  rwa [Function.comp_apply, proj_lift] at h

variable [FiniteDimensional ℝ P] [MeasurableSpace E] [BorelSpace E]

omit [I.Boundaryless] [T2Space X] in
private theorem exists_lpMap : ∃ B : P → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume, ContDiff ℝ ∞ B ∧
    ∀ p f, B p f =ᵐ[T.volume] fun x => A p x (f x) := by
  obtain ⟨a, ha, h⟩ := hA.exists_contDiff_lpTop T.volume
  refine ⟨fun p => (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL T.volume ∞ 2 2 (a p),
    (ContinuousLinearMap.contDiff _).comp ha, fun p f => ?_⟩
  filter_upwards [(ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2) (a p) f, h p]
    with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

/-- The fields on square integrable sections. -/
def lpMap : P → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume := hA.exists_lpMap.choose

omit [I.Boundaryless] [T2Space X] in
/-- **The fields act smoothly on square integrable sections.** -/
theorem contDiff_lpMap : ContDiff ℝ ∞ hA.lpMap := hA.exists_lpMap.choose_spec.1

omit [I.Boundaryless] [T2Space X] in
theorem coeFn_lpMap (p : P) (f : Lp V 2 T.volume) :
    hA.lpMap p f =ᵐ[T.volume] fun x => A p x (f x) := hA.exists_lpMap.choose_spec.2 p f

/-- The fields on sections of class `L²_1`. -/
def jetMap (p : P) : F.jets →L[ℝ] F'.jets :=
  leibnizMap (exists_leftInverse F'.jets).choose F.jetValue F.jetGradient (hA.lpMap p)
    (hA.forms.lpMap p) (hA.isFieldFamily_gradient.lpMap p)

/-- **The fields act smoothly on sections of class `L²_1`.** -/
theorem contDiff_jetMap : ContDiff ℝ ∞ hA.jetMap :=
  contDiff_leibnizMap _ _ _ hA.contDiff_lpMap hA.forms.contDiff_lpMap
    hA.isFieldFamily_gradient.contDiff_lpMap

/-- The image of a smooth section. -/
theorem isJet_jetMap {J : F.jets} {w : X → V} (hJ : F.IsJet J.1 w) (p : P) :
    F'.IsJet (hA.jetMap p J).1 fun x => A p x (w x) := by
  have h0 : HasCompactSupport fun x => A p x (w x) :=
    HasCompactSupport.intro hA.isCompact fun x hx => by rw [hA.eq_zero p hx]; rfl
  obtain ⟨K', hK⟩ := ((hA.isSmoothFamily hJ.isSmooth).isSmooth (mem_univ p)).exists_isJet h0
  have h1 : hA.lpMap p (F.jetValue J) = F'.jetValue K' := by
    refine Lp.ext ?_
    filter_upwards [hA.coeFn_lpMap p (F.jetValue J), hJ.fst_ae_eq, hK.fst_ae_eq] with x h1 h2 h3
    exact h1.trans ((congrArg _ h2).trans h3.symm)
  have h2 : hA.forms.lpMap p (F.jetGradient J) + hA.isFieldFamily_gradient.lpMap p (F.jetValue J) =
      F'.jetGradient K' := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (hA.forms.lpMap p (F.jetGradient J))
        (hA.isFieldFamily_gradient.lpMap p (F.jetValue J)),
      hA.forms.coeFn_lpMap p (F.jetGradient J),
      hA.isFieldFamily_gradient.coeFn_lpMap p (F.jetValue J), hJ.fst_ae_eq, hJ.snd_ae_eq,
      hK.snd_ae_eq] with x h1 h2 h3 h4 h5 h6
    refine h1.trans ((congrArg₂ (· + ·) h2 h3).trans (Eq.trans ?_ h6.symm))
    rw [hA.gradient_apply p (hJ.isSmooth.isDiffAt x)]
    exact congrArg₂ (· + ·) (congrArg _ h5) (congrArg _ h4)
  have h3 : hA.jetMap p J = K' := (leibnizMap_apply _ _ _ _ _ _ J).trans
    ((congrArg _ (Prod.ext h1 h2)).trans ((exists_leftInverse F'.jets).choose_spec K'))
  exact h3 ▸ hK

theorem jetValue_jetMap (p : P) (J : F.jets) :
    F'.jetValue (hA.jetMap p J) = hA.lpMap p (F.jetValue J) := by
  refine jets_induction (P := fun J => F'.jetValue (hA.jetMap p J) = hA.lpMap p (F.jetValue J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [(hA.isJet_jetMap hJ p).fst_ae_eq, hA.coeFn_lpMap p (F.jetValue J), hJ.fst_ae_eq]
    with x h1 h2 h3
  exact h1.trans ((congrArg _ h3).symm.trans h2.symm)

end IsFieldFamily

end FurtherProofs.Orbifold.MetricBundle
