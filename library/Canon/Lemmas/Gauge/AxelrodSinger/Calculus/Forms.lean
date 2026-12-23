/-
The derivative of forms with values in an adjoint bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.SectionChange
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Forms with values in the adjoint bundle of a flat bundle

An equivariant family is a smooth form as soon as it is smooth in one parallel section near each
point of the base, and the derivative of the reading in a section does not depend on the section.
This gives the twisted derivative of a smooth form as a form, with square zero.

## Main definitions

* `Gauge.AxelrodSinger.twistedDeriv`: the twisted derivative.

## Main results

* `Gauge.AxelrodSinger.isAdjointForm_of_cover`: smoothness read in one section at each point.
* `Gauge.AxelrodSinger.isTwistedDeriv_twistedDeriv`, `Gauge.IsTwistedDeriv.isTwistedDeriv_zero`.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {k : ℕ}

/-- Composing the values with a linear map composes the reading in a chart with it. -/
theorem formInChartB_comp_continuousLinearMap (L : V →L[ℝ] V₁)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x₀ : M) :
    formInChartB I x₀ (fun y => L.compContinuousAlternatingMap (η y)) =
      fun z => ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k) L
        (formInChartB I x₀ η z) := by
  funext z
  ext v
  rfl

/-- The exterior derivative commutes with a linear map of the values at a point where the form
read in the chart at the point is differentiable. -/
theorem extDeriv_comp_apply (L : V →L[ℝ] V₁) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {x : M} (hd : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x)) :
    extDeriv I (fun y => L.compContinuousAlternatingMap (η y)) x =
      L.compContinuousAlternatingMap (extDeriv I η x) := by
  have h := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V₁ (Fin k)
    L).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).fderivWithin
      (I.uniqueDiffOn (extChartAt I x x) (mem_range_self _))
  change extDerivWithin (formInChartB I x (fun y => L.compContinuousAlternatingMap (η y)))
      (range I) (extChartAt I x x) =
    L.compContinuousAlternatingMap (extDerivWithin (formInChartB I x η) (range I)
      (extChartAt I x x))
  rw [formInChartB_comp_continuousLinearMap]
  ext v
  simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact congrArg (fun T : E →L[ℝ] E [⋀^Fin k]→L[ℝ] V₁ => T (v i) (Fin.removeNth i v)) h

end Manifold

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {k : ℕ} {U : Set M} {s : M → P.E}

/-- The family changes by the adjoint action under the group. -/
def IsEquivariantFamily (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) : Prop :=
  ∀ (a : G) (p : P.E) (v : Fin k → EuclideanSpace ℝ (Fin 3)), η (op a • p) v = LieGroup.adjoint I G a⁻¹ (η p v)

/-- The adjoint action of an element of the group on the model space of the Lie algebra. -/
def adjointMap (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (a : G) : E →L[ℝ] E :=
  LieGroup.adjoint I G a

/-- The form is smooth at each point of the set, read in the chart at the point. -/
def IsSmoothFormOn (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E) (U : Set M) : Prop :=
  ∀ y ∈ U, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) y β) (range (𝓡 3))
    (extChartAt (𝓡 3) y y)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of the points of an open set in a chart are a neighbourhood within the range. -/
theorem chart_target_inter_mem_nhdsWithin (hU : IsOpen U) {y : M} (hy : y ∈ U) :
    (extChartAt (𝓡 3) y).target ∩ (extChartAt (𝓡 3) y).symm ⁻¹' U ∈
      𝓝[range (𝓡 3)] (extChartAt (𝓡 3) y y) :=
  inter_mem (extChartAt_target_mem_nhdsWithin y)
    ((continuousAt_extChartAt_symm y).continuousWithinAt.preimage_mem_nhdsWithin
      (hU.mem_nhds (by rwa [extChartAt_to_inv])))

/-- A smooth form is smooth along every parallel section. -/
theorem isSmoothFormOn_sectionForm {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η)
    (hs : IsParallelSection Θ U s) : IsSmoothFormOn (sectionForm η s) U := fun y hy =>
  (hη.2 U s hs y _ ⟨mem_extChartAt_target y,
    show (extChartAt (𝓡 3) y).symm (extChartAt (𝓡 3) y y) ∈ U by rwa [extChartAt_to_inv]⟩
    ).mono_of_mem_nhdsWithin (chart_target_inter_mem_nhdsWithin hs.1 hy)

/-- A family that changes by the adjoint action reads in two parallel sections as the same form
up to one element of the group near each common point. -/
theorem eventually_sectionForm_eq {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (he : IsEquivariantFamily I η) (hs : IsParallelSection Θ U s) {W : Set M} {t : M → P.E}
    (ht : IsParallelSection Θ W t) {x : M} (hxU : x ∈ U) (hxW : x ∈ W) :
    ∃ a : G, t x = op a • s x ∧ ∀ᶠ y in 𝓝 x, sectionForm η t y =
      (adjointMap I a⁻¹).compContinuousAlternatingMap
        (sectionForm η s y) := by
  obtain ⟨a, ha⟩ := hs.eventually_eq_smul ht hxU hxW
  refine ⟨a, ha.self_of_nhds.2.2, ha.mono fun y hy => ?_⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  show η (t y) v = _
  rw [hy.2.2]
  exact he a (s y) v

/-- **Smoothness read in one parallel section at each point.** -/
theorem isAdjointForm_of_cover {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (he : IsEquivariantFamily I η)
    (h : ∀ (W : Set M) (t : M → P.E), IsParallelSection Θ W t → ∀ x ∈ W,
      ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U ∧
        ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) x (sectionForm η s)) (range (𝓡 3))
          (extChartAt (𝓡 3) x x)) :
    IsAdjointForm Θ η := by
  refine ⟨he, fun W t ht x₀ z hz => ?_⟩
  set x := (extChartAt (𝓡 3) x₀).symm z with hx
  obtain ⟨U, s, hs, hxU, hsm⟩ := h W t ht x hz.2
  obtain ⟨a, -, ha⟩ := eventually_sectionForm_eq he hs ht hxU hz.2
  have h1 : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) x (sectionForm η t))
      (range (𝓡 3)) (extChartAt (𝓡 3) x x) := by
    have h2 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) E E (Fin k)
      (adjointMap I a⁻¹)).contDiff.comp_contDiffWithinAt hsm
    have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq
      (η := sectionForm η t) (η' := fun y =>
        (adjointMap I a⁻¹).compContinuousAlternatingMap (sectionForm η s y))
      x (mem_extChartAt_target x) (by rwa [extChartAt_to_inv])
    rw [Manifold.formInChartB_comp_continuousLinearMap] at hev
    exact h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))
  exact (Manifold.contDiffWithinAt_formInChart x₀ hz.1 h1).mono
    (inter_subset_left.trans (extChartAt_target_subset_range x₀))

/-! ### Sums and multiples -/

/-- The zero form is a smooth form. -/
theorem isAdjointForm_zero : IsAdjointForm Θ (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :=
  ⟨fun a _ _ => (map_zero (LieGroup.adjoint I G a⁻¹)).symm, fun U s _ x₀ => by
    refine (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E))).congr fun z _ => ?_
    exact congrFun (Manifold.formInChart_zero (I := 𝓡 3) (V := E) x₀) z⟩

/-- Sums of smooth forms are smooth forms. -/
theorem isAdjointForm_add {η ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η)
    (hζ : IsAdjointForm Θ ζ) : IsAdjointForm Θ (η + ζ) :=
  ⟨fun a p v => (congrArg₂ (fun c d : E => c + d) (hη.1 a p v) (hζ.1 a p v)).trans
      (map_add (LieGroup.adjoint I G a⁻¹) _ _).symm,
    fun U s hs x₀ => ((hη.2 U s hs x₀).add (hζ.2 U s hs x₀)).congr fun z _ =>
      congrFun (Manifold.formInChart_add x₀ (sectionForm η s) (sectionForm ζ s)) z⟩

/-- Multiples of smooth forms are smooth forms. -/
theorem isAdjointForm_smul (c : ℝ) {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsAdjointForm Θ (c • η) :=
  ⟨fun a p v => (congrArg (fun w : E => c • w) (hη.1 a p v)).trans
      (map_smul (LieGroup.adjoint I G a⁻¹) c _).symm,
    fun U s hs x₀ => ((hη.2 U s hs x₀).const_smul c).congr fun z _ =>
      congrFun (Manifold.formInChart_smul x₀ c (sectionForm η s)) z⟩

/-- The derivative of the zero form is zero. -/
theorem isTwistedDeriv_zero :
    IsTwistedDeriv Θ (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) 0 := fun U s _ x _ => by
  have h : sectionForm (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) s =
      (0 : ℝ) • sectionForm (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) s := (zero_smul ℝ _).symm
  rw [h, Manifold.extDeriv_smul, zero_smul]
  rfl

/-- The derivative is additive on smooth forms. -/
theorem isTwistedDeriv_add {η η' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    {ζ ζ' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (hη : IsAdjointForm Θ η) (hη' : IsAdjointForm Θ η')
    (h : IsTwistedDeriv Θ η ζ) (h' : IsTwistedDeriv Θ η' ζ') :
    IsTwistedDeriv Θ (η + η') (ζ + ζ') := fun U s hs x hx => by
  refine Eq.trans ?_ (Manifold.extDeriv_add_apply
    ((isSmoothFormOn_sectionForm hη hs x hx).differentiableWithinAt (by simp))
    ((isSmoothFormOn_sectionForm hη' hs x hx).differentiableWithinAt (by simp))).symm
  rw [← h U s hs x hx, ← h' U s hs x hx]
  rfl

/-! ### The derivative -/

/-- The exterior derivative of the reading in a section, as a form on three-space. -/
def readingDeriv (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (s : M → P.E) (x : M) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E :=
  Manifold.extDeriv (𝓡 3) (sectionForm η s) x

open scoped Classical in
/-- The twisted derivative of a family: at `p` the exterior derivative of its reading in a
parallel section through `p`, and zero when there is none. -/
def twistedDeriv (Θ : P.flatConnections I I' hP) (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E :=
  if h : ∃ c : Set M × (M → P.E),
      IsParallelSection Θ c.1 c.2 ∧ P.proj p ∈ c.1 ∧ c.2 (P.proj p) = p then
    readingDeriv η h.choose.2 (P.proj p)
  else 0

/-- In every parallel section the twisted derivative is the exterior derivative. -/
theorem twistedDeriv_apply {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η)
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) :
    twistedDeriv Θ η (s x) = Manifold.extDeriv (𝓡 3) (sectionForm η s) x := by
  have h : ∃ c : Set M × (M → P.E),
      IsParallelSection Θ c.1 c.2 ∧ P.proj (s x) ∈ c.1 ∧ c.2 (P.proj (s x)) = s x :=
    ⟨(U, s), hs, by rwa [(hs.2.2 x hx).1], by rw [(hs.2.2 x hx).1]⟩
  obtain ⟨hc, hmem, heq⟩ := h.choose_spec
  refine Eq.trans (b := readingDeriv η h.choose.2 (P.proj (s x))) (dif_pos h) ?_
  generalize h.choose = c at hc hmem heq ⊢
  rw [(hs.2.2 x hx).1] at hmem heq ⊢
  obtain ⟨a, ha, hev⟩ := eventually_sectionForm_eq hη.1 hs hc hx hmem
  have ha1 : a = 1 := P.eq_one_of_smul_eq (ha.symm.trans heq)
  subst ha1
  refine Manifold.extDeriv_congr_of_eventuallyEq (hev.mono fun y hy => hy.trans ?_)
  refine ContinuousAlternatingMap.ext fun v => ?_
  show LieGroup.adjoint I G (1 : G)⁻¹ (η (s y) v) = η (s y) v
  rw [← hη.1 1 (s y) v, op_one, one_smul]

/-- The twisted derivative of a smooth form is a derivative of it. -/
theorem isTwistedDeriv_twistedDeriv {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsTwistedDeriv Θ η (twistedDeriv Θ η) := fun _ _ hs _ hx => twistedDeriv_apply hη hs hx

/-- The twisted derivative of a smooth form is a smooth form. -/
theorem isAdjointForm_twistedDeriv {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsAdjointForm Θ (twistedDeriv Θ η) := by
  refine isAdjointForm_of_cover (fun a p v => ?_) fun W t ht x hx => ⟨W, t, ht, hx, ?_⟩
  · by_cases h : ∃ c : Set M × (M → P.E),
        IsParallelSection Θ c.1 c.2 ∧ P.proj p ∈ c.1 ∧ c.2 (P.proj p) = p
    · obtain ⟨⟨U, s⟩, hs : IsParallelSection Θ U s, hx : P.proj p ∈ U,
        hp : s (P.proj p) = p⟩ := h
      have h1 := twistedDeriv_apply hη (hs.smul a) hx
      have h2 := twistedDeriv_apply hη hs hx
      simp only [hp] at h1 h2
      have hev : ∀ᶠ y in 𝓝 (P.proj p), sectionForm η (fun y => op a • s y) y =
          (adjointMap I a⁻¹).compContinuousAlternatingMap
            (sectionForm η s y) :=
        Eventually.of_forall fun y => ContinuousAlternatingMap.ext fun w => hη.1 a (s y) w
      rw [Manifold.extDeriv_congr_of_eventuallyEq hev, Manifold.extDeriv_comp_apply _
        ((isSmoothFormOn_sectionForm hη hs _ hx).differentiableWithinAt (by simp)), ← h2] at h1
      rw [h1]
      rfl
    · have h' : ¬ ∃ c : Set M × (M → P.E), IsParallelSection Θ c.1 c.2 ∧
          P.proj (op a • p) ∈ c.1 ∧ c.2 (P.proj (op a • p)) = op a • p := by
        rintro ⟨⟨U, s⟩, hs : IsParallelSection Θ U s, hx : P.proj (op a • p) ∈ U,
          hp : s (P.proj (op a • p)) = op a • p⟩
        rw [P.proj_smul] at hx hp
        refine h ⟨(U, fun y => op a⁻¹ • s y), hs.smul a⁻¹, hx, ?_⟩
        show op a⁻¹ • s (P.proj p) = p
        rw [hp, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
      rw [twistedDeriv, twistedDeriv, dif_neg h, dif_neg h']
      exact (map_zero (LieGroup.adjoint I G a⁻¹)).symm
  · have hev : ∀ᶠ y in 𝓝 x, sectionForm (twistedDeriv Θ η) t y =
        Manifold.extDeriv (𝓡 3) (sectionForm η t) y :=
      eventually_of_mem (ht.1.mem_nhds hx) fun y hy => twistedDeriv_apply hη ht hy
    have hev' := Manifold.formInChart_eventuallyEq_of_eventuallyEq
      (η := sectionForm (twistedDeriv Θ η) t) x (mem_extChartAt_target x)
      (by rwa [extChartAt_to_inv])
    exact (Manifold.contDiffWithinAt_formInChart_extDeriv ht.1
      (isSmoothFormOn_sectionForm hη ht) hx).congr_of_eventuallyEq hev'
        (hev'.self_of_nhdsWithin (mem_range_self _))

/-- **The twisted derivative of a derivative of a smooth form is zero.** -/
theorem _root_.Gauge.IsTwistedDeriv.isTwistedDeriv_zero {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (h : IsTwistedDeriv Θ η ζ) (hη : IsAdjointForm Θ η) :
    IsTwistedDeriv Θ ζ 0 := fun U s hs x hx => by
  rw [Manifold.extDeriv_congr_of_eqOn hs.1 (η := sectionForm ζ s)
    (η' := Manifold.extDeriv (𝓡 3) (sectionForm η s)) (fun y hy => h U s hs y hy) hx]
  exact (Manifold.extDeriv_extDeriv_apply hs.1 (isSmoothFormOn_sectionForm hη hs) hx).symm

end Gauge.AxelrodSinger

end
