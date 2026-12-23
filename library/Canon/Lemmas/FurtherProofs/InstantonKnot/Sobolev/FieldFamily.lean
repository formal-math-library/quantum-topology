/-
Smooth families of fields of linear maps between bundles, on spaces of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Difference
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SmoothParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Smooth families of fields of linear maps

Let fields of linear maps between the fibres of two bundles vanish off a compact set and depend
smoothly on a parameter and the point together.  Then they are a smooth map of the parameter to the
bounded operators on square integrable sections and on sections of class `L²_1`.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily F F' K A`: smooth families of fields.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.gradient`: their covariant derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.lpMap`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.jetMap`: the operators on square
  integrable sections and on sections of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.contDiff_lpMap`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsFieldFamily.contDiff_jetMap`: the operators depend
  smoothly on the parameter.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Bounded

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A field of linear maps is measurable if its values on each vector are. -/
private theorem stronglyMeasurable_clm [FiniteDimensional ℝ Z] {A : X → Z →L[ℝ] Z'}
    (h : ∀ z, StronglyMeasurable fun x => A x z) : StronglyMeasurable A := by
  set b := Module.finBasis ℝ Z
  have hA : A = fun x => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (A x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hA]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ => (ContinuousLinearMap.smulRightL ℝ Z Z'
    (b.coord j).toContinuousLinearMap).continuous.comp_stronglyMeasurable (h _)

/-- A bounded field of linear maps acts on bounded functions. -/
private theorem exists_mul {R : X → Z →L[ℝ] Z'} (hR : StronglyMeasurable R) {C : ℝ}
    (hC : ∀ x, ‖R x‖ ≤ C) :
    ∃ L : Lp Z ∞ μ →L[ℝ] Lp Z' ∞ μ, ∀ v, L v =ᵐ[μ] fun x => R x (v x) := by
  have h := memLp_top_of_bound (μ := μ) hR.aestronglyMeasurable C (ae_of_all _ hC)
  refine ⟨(ContinuousLinearMap.id ℝ (Z →L[ℝ] Z')).holderL μ ∞ ∞ ∞ (h.toLp R), fun v => ?_⟩
  filter_upwards [(ContinuousLinearMap.id ℝ (Z →L[ℝ] Z')).coeFn_holder (r := ∞) (h.toLp R) v,
    h.coeFn_toLp] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

/-- Functions of a parameter and a point of a compact set are smooth maps to the space of bounded
functions if they are so near each point. -/
private theorem exists_contDiff_of_forall_nhds [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : P → X → Z} (h0 : ∀ p, ∀ x ∉ K, f p x = 0)
    (h : ∀ x ∈ K, ∃ S ∈ 𝓝 x, MeasurableSet S ∧ ∃ u : P → Lp Z ∞ μ, ContDiff ℝ ∞ u ∧
      ∀ p, u p =ᵐ[μ] S.indicator (f p)) :
    ∃ u : P → Lp Z ∞ μ, ContDiff ℝ ∞ u ∧ ∀ p, u p =ᵐ[μ] f p := by
  have h1 : ∃ S, K ⊆ S ∧ MeasurableSet S ∧ ∃ u : P → Lp Z ∞ μ, ContDiff ℝ ∞ u ∧
      ∀ p, u p =ᵐ[μ] S.indicator (f p) := by
    refine hK.induction_on (p := fun K => ∃ S, K ⊆ S ∧ MeasurableSet S ∧ ∃ u : P → Lp Z ∞ μ,
      ContDiff ℝ ∞ u ∧ ∀ p, u p =ᵐ[μ] S.indicator (f p)) ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, MeasurableSet.empty, 0, contDiff_const, fun s => ?_⟩
      simp only [indicator_empty, Pi.zero_apply]
      exact Lp.coeFn_zero _ _ _
    · exact fun K K' hK ⟨S, h1, h2⟩ => ⟨S, hK.trans h1, h2⟩
    · rintro K K' ⟨S, hS, hSm, u, hu, hu'⟩ ⟨S', hS', hSm', v, hv, hv'⟩
      obtain ⟨L, hL⟩ := exists_mul (μ := μ) (R := (S' \ S).indicator fun _ => .id ℝ Z)
        (stronglyMeasurable_const.indicator (hSm'.diff hSm)) (C := 1) fun x => by
          by_cases hx : x ∈ S' \ S
          · rw [indicator_of_mem hx]
            exact ContinuousLinearMap.norm_id_le
          · simp [indicator_of_notMem hx]
      refine ⟨S ∪ S', union_subset_union hS hS', hSm.union hSm', fun p => u p + L (v p),
        hu.add (L.contDiff.comp hv), fun p => ?_⟩
      filter_upwards [Lp.coeFn_add (u p) (L (v p)), hu' p, hv' p, hL (v p)] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h4, h3]
      by_cases hx : x ∈ S
      · simp [hx]
      · by_cases hx' : x ∈ S' <;> simp [hx, hx']
    · intro x hx
      obtain ⟨S, hSx, hSm, hS⟩ := h x hx
      exact ⟨S, mem_nhdsWithin_of_mem_nhds hSx, S, Subset.rfl, hSm, hS⟩
  obtain ⟨S, hKS, -, u, hu, hu'⟩ := h1
  refine ⟨u, hu, fun p => (hu' p).trans (ae_of_all _ fun x => ?_)⟩
  by_cases hx : x ∈ S
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, h0 p x fun h => hx (hKS h)]

end Bounded

section Restrict

variable {P X X₁ X₂ Y Y' Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
  [NormedSpace ℝ X₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- An operator on sections with their derivatives, by the rule of Leibniz. -/
def leibnizMap (L : Y × Y' →L[ℝ] Z) (i : X →L[ℝ] X₁) (j : X →L[ℝ] X₂) (a : X₁ →L[ℝ] Y)
    (b : X₂ →L[ℝ] Y') (d : X₁ →L[ℝ] Y') : X →L[ℝ] Z :=
  (L ∘L .inl ℝ Y Y') ∘L a ∘L i + (L ∘L .inr ℝ Y Y') ∘L (b ∘L j + d ∘L i)

theorem leibnizMap_apply (L : Y × Y' →L[ℝ] Z) (i : X →L[ℝ] X₁) (j : X →L[ℝ] X₂)
    (a : X₁ →L[ℝ] Y) (b : X₂ →L[ℝ] Y') (d : X₁ →L[ℝ] Y') (x : X) :
    leibnizMap L i j a b d x = L (a (i x), b (j x) + d (i x)) := by
  have h1 : L (a (i x), 0) + L (0, b (j x) + d (i x)) = L (a (i x), b (j x) + d (i x)) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h1

theorem contDiff_leibnizMap (L : Y × Y' →L[ℝ] Z) (i : X →L[ℝ] X₁) (j : X →L[ℝ] X₂)
    {a : P → X₁ →L[ℝ] Y} {b : P → X₂ →L[ℝ] Y'} {d : P → X₁ →L[ℝ] Y'}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ fun p => leibnizMap L i j (a p) (b p) (d p) :=
  (contDiff_const.clm_comp (ha.clm_comp contDiff_const)).add (contDiff_const.clm_comp
    ((hb.clm_comp contDiff_const).add (hd.clm_comp contDiff_const)))

/-- The projection to a closed subspace of pairs. -/
theorem exists_leftInverse {Y Y' : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y'] (S : Submodule ℝ (WithLp 2 (Y × Y')))
    [CompleteSpace S] : ∃ L : Y × Y' →L[ℝ] S, ∀ x : S, L (x.1.fst, x.1.snd) = x :=
  ⟨S.orthogonalProjectionOnto ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y').symm.toContinuousLinearMap, fun x =>
      Subtype.ext (Submodule.starProjection_eq_self_iff.2 x.2)⟩

end Restrict

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The fields `A p` of linear maps, which vanish off the compact set `K`, carry smooth sections of
`F` to smooth families of sections of `F'`. -/
structure IsFieldFamily (F : MetricBundle T V) (F' : MetricBundle T W) (K : Set M)
    (A : P → M → V →L[ℝ] W) : Prop where
  isCompact : IsCompact K
  eq_zero (p : P) {x : M} : x ∉ K → A p x = 0
  isSmoothFamily {w : M → V} : F.IsSmooth w → F'.IsSmoothFamily univ fun p x => A p x (w x)

section Projection

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] (F : MetricBundle T V)

/-- A section of class `L²_1` from its value and its derivative. -/
private theorem exists_ofValue :
    ∃ L : Lp V 2 T.volume × Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume →L[ℝ] F.jets,
      ∀ J, L (F.jetValue J, F.jetGradient J) = J :=
  exists_leftInverse F.jets

end Projection

namespace IsFieldFamily

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set M}
  {A : P → M → V →L[ℝ] W} (hA : F.IsFieldFamily F' K A)
include hA

/-- The fields in a gauge. -/
theorem contMDiffOn_comp (k : T.Index) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
    (fun z : P × M => (F'.turn k z.2 : W →L[ℝ] W) ∘L A z.1 z.2 ∘L
      ((F.turn k z.2).symm : V →L[ℝ] V)) (univ ×ˢ T.source k) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro z hz
  refine (contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun v => ?_).contMDiffWithinAt
  obtain ⟨w, hw, h1⟩ := F.exists_read_eventuallyEq hz.2 v
  refine ((hA.isSmoothFamily hw k).contMDiffAt
    ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually h1] with y hy
  have h2 : (F.turn k y.2).symm v = w y.2 := (F.turn k y.2).symm_apply_eq.2 hy.symm
  exact congrArg (fun p => F'.turn k y.2 (A y.1 y.2 p)) h2

variable [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ P] [FiniteDimensional ℝ W]

/-- **The fields are a smooth map** of the parameter to the space of bounded fields. -/
theorem exists_contDiff_lpTop (μ : Measure M) :
    ∃ a : P → Lp (V →L[ℝ] W) ∞ μ, ContDiff ℝ ∞ a ∧ ∀ p, a p =ᵐ[μ] A p := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  refine exists_contDiff_of_forall_nhds hA.isCompact (fun p x hx => hA.eq_zero p hx) fun x₀ _ => ?_
  set k := T.index x₀
  obtain ⟨K', hKx, hKk, hK'⟩ :=
    local_compact_nhds ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀))
  obtain ⟨u, hu, hu'⟩ := exists_contDiff_indicator (μ := μ) hK'
    (f := fun p x => (F'.turn k x : W →L[ℝ] W) ∘L A p x ∘L ((F.turn k x).symm : V →L[ℝ] V))
    fun p x hx => (hA.contMDiffOn_comp k).contMDiffAt
      ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ p, hKk hx⟩)
  let R (x : M) : (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W :=
    (ContinuousLinearMap.compL ℝ V W W ((F'.turn k x).symm : W →L[ℝ] W)) ∘L
      (ContinuousLinearMap.compL ℝ V V W).flip (F.turn k x : V →L[ℝ] V)
  have hR (x : M) (c : V →L[ℝ] W) (v : V) : R x c v = (F'.turn k x).symm (c (F.turn k x v)) := rfl
  obtain ⟨L, hL⟩ := exists_mul (μ := μ) (R := R) (stronglyMeasurable_clm fun c =>
    stronglyMeasurable_clm fun v => F'.stronglyMeasurable_turn_symm k
      (c.continuous.comp_stronglyMeasurable (F.stronglyMeasurable_turn k stronglyMeasurable_const)))
    (C := 1) fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        rw [hR, LinearIsometryEquiv.norm_map, one_mul]
        exact (c.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  refine ⟨K', hKx, hK'.measurableSet, fun p => L (u p), L.contDiff.comp hu, fun p => ?_⟩
  filter_upwards [hL (u p), hu' p] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ K'
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hR]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ P] in
/-- The fields act on the components of one-forms. -/
theorem forms : F.forms.IsFieldFamily F'.forms K
    fun p x => (mapForm n (A p x).toLinearMap).toContinuousLinearMap where
  isCompact := hA.isCompact
  eq_zero p x hx := by
    rw [hA.eq_zero p hx]
    exact ContinuousLinearMap.ext fun a => PiLp.ext fun i => rfl
  isSmoothFamily {a} ha := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    refine isSmoothFamily_forms_iff.2 fun k i => ?_
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => F.forms.read k a x i) (T.source k) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i).contMDiff.comp_contMDiffOn (ha k)
    refine ((hA.contMDiffOn_comp k).clm_apply
      (h1.comp contMDiffOn_snd fun z hz => hz.2)).congr fun z hz => ?_
    show _ = F'.turn k z.2 (A z.1 z.2 ((F.turn k z.2).symm (F.forms.turn k z.2 (a z.2) i)))
    rw [F.forms_turn_apply]
    simp only [map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rfl

variable [SigmaCompactSpace M]

omit [FiniteDimensional ℝ P] in
private theorem exists_gradient : ∃ D : P → M → V →L[ℝ] PiLp 2 fun _ : Fin n => W,
    F.IsFieldFamily F'.forms K D ∧ ∀ p w x, F.IsDiffAt w x →
      F'.gradient (fun y => A p y (w y)) x =
        mapForm n (A p x).toLinearMap (F.gradient w x) + D p x (w x) := by
  have h1 (p : P) := exists_deriv_field_of_isCompact (F := F) (F' := F') (T' := T)
    (S := fun _ => 1) (fun i x => by simp [Matrix.one_apply]) (fun _ _ => stronglyMeasurable_const)
    (fun _ _ => ⟨1, fun x _ i l => by rw [Matrix.one_apply]; split_ifs <;> simp⟩) (Y := A p)
    (fun w hw => (hA.isSmoothFamily hw).isSmooth (mem_univ p)) hA.isCompact fun x hx w _ i => ?_
  · choose R _ _ h0 hR using h1
    let D (p : P) (x : M) : V →L[ℝ] PiLp 2 fun _ : Fin n => W :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i => R p i x
    have hD (p : P) (w : M → V) (x : M) (hw : F.IsDiffAt w x) :
        F'.gradient (fun y => A p y (w y)) x =
          mapForm n (A p x).toLinearMap (F.gradient w x) + D p x (w x) := by
      refine PiLp.ext fun i => (hR p x w hw i).trans ?_
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rfl
    refine ⟨D, ⟨hA.isCompact, fun p x hx => ?_, fun {w} hw => ?_⟩, hD⟩
    · refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
      exact congrArg (fun L : V →L[ℝ] W => L v) (h0 p x hx i)
    · have h2 := ((hA.isSmoothFamily hw).gradient isOpen_univ).sub
        (hA.forms.isSmoothFamily (isSmooth_gradient hw))
      refine h2.congr fun p _ x => ?_
      rw [hD p w x (hw.isDiffAt x)]
      exact (add_sub_cancel_left _ _).symm
  · have h2 : (fun y => A p y (w y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hA.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hA.eq_zero p hy]
      rfl
    rw [deriv_eq_zero_of_notMem_tsupport i (notMem_tsupport_iff_eventuallyEq.2 h2)]
    simp [hA.eq_zero p hx]

/-- The covariant derivative of the fields. -/
def gradient : P → M → V →L[ℝ] PiLp 2 fun _ : Fin n => W := hA.exists_gradient.choose

omit [FiniteDimensional ℝ P] in
/-- The covariant derivatives are a family of fields. -/
theorem isFieldFamily_gradient : F.IsFieldFamily F'.forms K hA.gradient :=
  hA.exists_gradient.choose_spec.1

omit [FiniteDimensional ℝ P] in
/-- **The rule of Leibniz.** -/
theorem gradient_apply (p : P) {w : M → V} {x : M} (hw : F.IsDiffAt w x) :
    F'.gradient (fun y => A p y (w y)) x =
      mapForm n (A p x).toLinearMap (F.gradient w x) + hA.gradient p x (w x) :=
  hA.exists_gradient.choose_spec.2 p w x hw

variable [MeasurableSpace E] [BorelSpace E]

omit [SigmaCompactSpace M] in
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

omit [SigmaCompactSpace M] in
/-- **The fields act smoothly on square integrable sections.** -/
theorem contDiff_lpMap : ContDiff ℝ ∞ hA.lpMap := hA.exists_lpMap.choose_spec.1

omit [SigmaCompactSpace M] in
theorem coeFn_lpMap (p : P) (f : Lp V 2 T.volume) :
    hA.lpMap p f =ᵐ[T.volume] fun x => A p x (f x) := hA.exists_lpMap.choose_spec.2 p f

/-- The fields on sections of class `L²_1`. -/
def jetMap (p : P) : F.jets →L[ℝ] F'.jets :=
  leibnizMap F'.exists_ofValue.choose F.jetValue F.jetGradient (hA.lpMap p) (hA.forms.lpMap p)
    (hA.isFieldFamily_gradient.lpMap p)

/-- **The fields act smoothly on sections of class `L²_1`.** -/
theorem contDiff_jetMap : ContDiff ℝ ∞ hA.jetMap :=
  contDiff_leibnizMap _ _ _ hA.contDiff_lpMap hA.forms.contDiff_lpMap
    hA.isFieldFamily_gradient.contDiff_lpMap

variable [BoundarylessManifold I M]

/-- The image of a smooth section. -/
theorem isJet_jetMap {J : F.jets} {w : M → V} (hJ : F.IsJet J.1 w) (p : P) :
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
    ((congrArg _ (Prod.ext h1 h2)).trans (F'.exists_ofValue.choose_spec K'))
  exact h3 ▸ hK

theorem jetValue_jetMap (p : P) (J : F.jets) :
    F'.jetValue (hA.jetMap p J) = hA.lpMap p (F.jetValue J) := by
  refine jets_induction (P := fun J => F'.jetValue (hA.jetMap p J) = hA.lpMap p (F.jetValue J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [(hA.isJet_jetMap hJ p).fst_ae_eq, hA.coeFn_lpMap p (F.jetValue J), hJ.fst_ae_eq]
    with x h1 h2 h3
  exact h1.trans ((congrArg _ h3).symm.trans h2.symm)

end IsFieldFamily

end MetricBundle

end FurtherProofs.InstantonKnot
