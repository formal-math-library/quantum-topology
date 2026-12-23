/-
The connection at a point which the horizontal vectors give, and its average over the points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Values

/-!
# The four-forms of the points of a manifold

The horizontal vectors at the irreducible connections of a closed manifold give a connection at each
point.  Its four-form is closed, and up to exact forms it does not depend on the point.  So the
integral of the four-forms over the manifold is a multiple of the four-form of any point.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.horizontalConnection`: the connection at a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.pointClassForm`: the integral of the four-forms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isExtDeriv_pointClassForm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.isBasic_pointClassForm`: the integral is closed
  and basic.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isExtDeriv_pointClassForm_sub`: the
  integral is a multiple of the four-form of one point.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The integral of forms through a partition of unity. -/
private theorem integral_sub_eq_sum {M V X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Fintype ι] {χ : ι → X → ℝ}
    (hχ : ∀ q, ∑ i, χ i q = 1) (Ω : X → SectionForm M V k) (Ω' : ι → SectionForm M V k)
    (Ω₀ : SectionForm M V k) : SectionForm.integral μ Ω - μ.real univ • Ω₀ = ∑ i,
      (SectionForm.integral μ (fun q => χ i q • (Ω q - Ω' i)) +
        linearIntegral μ (χ i) • (Ω' i - Ω₀)) := by
  funext A
  ext b
  refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' (fun Ω : SectionForm M V k => Ω A b) fun _ _ => rfl)
    _ _).symm
  have h1 (i : ι) : linearIntegral μ (fun q => χ i q * (Ω q A b - Ω' i A b)) +
      linearIntegral μ (χ i) * (Ω' i A b - Ω₀ A b) =
        linearIntegral μ (fun q => χ i q * Ω q A b) - linearIntegral μ (χ i) * Ω₀ A b := by
    have h : (fun q => χ i q * (Ω q A b - Ω' i A b)) =
        (fun q => χ i q * Ω q A b) - Ω' i A b • χ i := by
      funext q
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h, map_sub, map_smul, smul_eq_mul]
    ring
  have h2 : ∑ i, χ i = fun _ => 1 := funext fun q => (Finset.sum_apply _ _ _).trans (hχ q)
  have h3 : ∑ i, (fun q => χ i q * Ω q A b) = fun q => Ω q A b := funext fun q => by
    rw [Finset.sum_apply, ← Finset.sum_mul, hχ, one_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (h1 i).symm)
  rw [Finset.sum_sub_distrib, ← map_sum, h3, ← Finset.sum_mul, ← map_sum, h2,
    linearIntegral_apply (integrable_const 1), integral_const, smul_eq_mul, mul_one]
  rfl

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} [T.HasGreen]

section

variable {F : QuaternionBundle T} {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : A ∈ F.irreducibles)
  (hb : F.IsConnection b)
include hA hb

private theorem gaugeMap_eq : F.gaugeMap A b = F.gaugePart A b := by
  rw [gaugeMap_apply hA, smoothPart_apply hb]

private theorem horizontalMap_eq : F.horizontalMap A b = F.horizontalPart A b := by
  rw [horizontalMap_apply hA, smoothPart_apply hb]

end

private theorem isSmoothFamily_gaugeMap {F : QuaternionBundle T} {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hB' : MapsTo B U F.irreducibles) (v : P) :
    F.IsSmoothFamily U fun p => F.gaugeMap (B p) (variation B p v) :=
  (isSmoothFamily_gaugeForm hU hB (fun _ hp => (hB' hp).1.2) (fun _ hp => (hB' hp).2) v).congr
    fun _ hp => congrFun (gaugeMap_variation hU hB hB' hp v)

variable [I.Boundaryless] [T2Space M]

/-- The connection at the point `x` which the horizontal vectors give. -/
def horizontalConnection (F : QuaternionBundle T) (x : M) : F.PointConnection F.irreducibles x where
  form A := (LinearMap.proj x : (M → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]) ∘ₗ F.gaugeMap A
  curvature A := (LinearMap.proj x : (M → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]).compAlternatingMap
    (F.horizontalCurvatureForm A)
  support := univ
  contDiffOn {P _ _ _ U B} hU hB h𝒟 := contDiffOn_clm_apply.2 fun v =>
    (isSmoothFamily_gaugeMap hU hB h𝒟 v).contDiffOn x
  curvature_eq {P _ _ _ U B} hU hB h𝒟 p hp v := by
    have h : parameterForm (fun A => LinearMap.proj x ∘ₗ F.gaugeMap A) B =ᶠ[𝓝 p]
        fun q => F.gaugeForm B q x :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq =>
        ContinuousLinearMap.ext fun v => congrFun (gaugeMap_variation hU hB h𝒟 hq v) x
    refine (congrFun (horizontalCurvatureForm_variation hU hB h𝒟 hp v) x).trans ?_
    simp only [localCurvature, fderivWithin_univ, h.fderiv_eq, h.self_of_nhds]
  form_gaugeTransform hA _ hu hb := by
    have h := congrFun (gaugePart_gaugeTransform hA.1 hA.2 hu hb) x
    rwa [← gaugeMap_eq (mem_irreducibles_gaugeTransform hA hu) (hb.conjForm hu),
      ← gaugeMap_eq hA hb] at h
  curvature_gaugeTransform hA _ hu hb :=
    congrFun (horizontalCurvatureForm_gaugeTransform hA hu hb) x
  form_covForm hA hA' hξ hξ' := congrFun ((gaugeMap_eq hA (isConnection_covForm hA' hξ hξ')).trans
    (gaugePart_covForm hA' hA.2 hξ hξ')) x
  curvature_eq_zero hA _ hξ hξ' hb := congrFun (horizontalCurvatureForm_eq_zero hA
    ((congrArg _ hb).trans (horizontalMap_covForm hA hξ hξ'))) x
  form_congr h h' := by rw [(eqOn_univ _ _).1 h, (eqOn_univ _ _).1 h']
  curvature_congr h h' := by rw [(eqOn_univ _ _).1 h, funext fun i => (eqOn_univ _ _).1 (h' i)]

variable {F : QuaternionBundle T}

/-- **The values of the four-form** on smooth tangent vectors. -/
theorem fourForm_horizontalConnection {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : A ∈ F.irreducibles) {b : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : ∀ i, F.IsConnection (b i)) (x : M) :
    (F.horizontalConnection x).fourForm A b = F.pointValue A b x := by
  have h (i j) : (F.horizontalConnection x).curvature A ![b i, b j] =
      F.horizontalCurvature A (b i) (b j) x := by
    refine congrFun ((horizontalCurvatureForm_apply hA _).trans ?_) x
    exact congrArg₂ (F.verticalCurvature A) (horizontalMap_eq hA (hb i))
      (horizontalMap_eq hA (hb j))
  simp only [PointConnection.fourForm_apply, h, pointValue]

private theorem isSmoothForm_fourForm :
    F.forms.IsSmoothForm I F.irreducibles univ fun x => (F.horizontalConnection x).fourForm :=
  fun {P _ _ _ U B} hU hB hB' v => by
    have h1 (i j) := isSmoothFamily_localCurvature hU (isSmoothFamily_gaugeForm hU hB
      (fun _ hp => (hB' hp).1.2) fun _ hp => (hB' hp).2) (v i) (v j)
    have h2 (i j k l) := MetricBundle.isSmoothFamily_trivial.1
      (F.isParallelPairing_inner.isSmoothFamily (h1 i j) (h1 k l))
    refine (((h2 0 1 2 3).sub (h2 0 2 1 3)).add (h2 0 3 1 2)).congr fun z hz => ?_
    have h3 (i j) : (F.horizontalConnection z.2).curvature (B z.1)
        ![variation B z.1 (v i), variation B z.1 (v j)] =
          localCurvature (fun q => F.gaugeForm B q z.2) univ z.1 (v i) (v j) := by
      refine Eq.trans (congrArg _ ?_) (congrFun
        (horizontalCurvatureForm_variation hU hB hB' hz.1 ![v i, v j]) z.2)
      exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [SectionForm.pullback_apply, PointConnection.fourForm_apply]
    simp only [h3]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

variable (F) in
/-- The four-form of a point, integrated over the manifold. -/
def pointClassForm : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 4 :=
  .integral T.volume fun x => (F.horizontalConnection x).fourForm

theorem pointClassForm_apply {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : A ∈ F.irreducibles)
    {b : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : ∀ i, F.IsConnection (b i)) :
    F.pointClassForm A b = ∫ x, F.pointValue A b x ∂T.volume := by
  have h (x) := fourForm_horizontalConnection hA hb x
  have h1 (i j) : F.IsSmooth (F.horizontalCurvature A (b i) (b j)) := isSmooth_green _
  have h2 (i j k l) := (h1 i j).contMDiff_inner (h1 k l)
  have h3 : Continuous (F.pointValue A b) :=
    (((h2 _ _ _ _).sub (h2 _ _ _ _)).add (h2 _ _ _ _)).continuous
  refine (SectionForm.integral_apply ?_).trans (integral_congr_ae (ae_of_all _ h))
  simp only [h]
  exact h3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The integral of the four-forms is closed.** -/
theorem isExtDeriv_pointClassForm : F.forms.IsExtDeriv F.irreducibles F.pointClassForm 0 := by
  have h := MetricBundle.IsExtDeriv.integral (μ := T.volume) (χ := fun _ : M => 1)
    (fun x _ => (F.horizontalConnection x).isExtDeriv_fourForm) isSmoothForm_fourForm isOpen_univ
      contMDiff_const (HasCompactSupport.of_compactSpace _) (subset_univ _)
  have h0 : SectionForm.integral T.volume
      (fun _ : M => (0 : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 5)) = 0 :=
    funext fun A => AlternatingMap.ext fun b => map_zero (linearIntegral T.volume)
  simp only [one_smul] at h
  rwa [h0] at h

omit [CompactSpace M] in
theorem isBasic_pointClassForm : F.IsBasic F.irreducibles F.pointClassForm :=
  .integral _ fun x => (F.horizontalConnection x).isBasic_fourForm

/-- **The integral over the points is a multiple of the four-form of one point**, up to an exact
form. -/
theorem exists_isExtDeriv_pointClassForm_sub [ConnectedSpace M] (x : M) :
    ∃ β : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3, F.forms.IsExtDeriv F.irreducibles β
      (F.pointClassForm - T.volume.real univ • (F.horizontalConnection x).fourForm) ∧
        F.IsBasic F.irreducibles β := by
  let Ω (y : M) := (F.horizontalConnection y).fourForm
  let X : Submodule ℝ (SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 4) :=
    { carrier := {Ω | ∃ β, F.forms.IsExtDeriv F.irreducibles β Ω ∧ F.IsBasic F.irreducibles β}
      add_mem' := fun ⟨β, h1, h2⟩ ⟨β', h1', h2'⟩ => ⟨β + β', h1.add h1', h2.add h2'⟩
      zero_mem' := by
        have h := PointConnection.isExtDeriv_transgression (F.horizontalConnection x)
          (F.horizontalConnection x)
        rw [sub_self] at h
        exact ⟨_, h, PointConnection.isBasic_transgression _ _⟩
      smul_mem' := fun c _ ⟨β, h1, h2⟩ => ⟨c • β, h1.const_smul c, h2.const_smul c⟩ }
  have h1 (y : M) : Ω y - Ω x ∈ X := by
    obtain ⟨θ, hθ, -⟩ := (F.horizontalConnection y).exists_fourForm_eq (x' := x)
      (PreconnectedSpace.connectedComponent_eq_univ y ▸ mem_univ x)
      ⟨univ, isCompact_univ, subset_univ _⟩
    have h := PointConnection.isExtDeriv_transgression (F.horizontalConnection x) θ
    rw [hθ] at h
    exact ⟨_, h, PointConnection.isBasic_transgression _ _⟩
  let S (y : M) := (F.nonempty_segmentTransport y).some
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => interior (S y).source)
    fun y _ => interior_mem_nhds.2 (S y).source_mem
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun y : t => interior (S y).source) (fun _ => isOpen_interior)
    (ht.trans (iUnion₂_subset fun y hy => subset_iUnion (fun y : t => interior (S y).source)
      ⟨y, hy⟩))
  have h2 (y : t) : SectionForm.integral T.volume (fun q => f y q • (Ω q - Ω y)) ∈ X := by
    obtain ⟨θ, hθ, hθ'⟩ := PointConnection.exists_transport (S y) F.horizontalConnection
      fun {P _ _ _ U B} hU hB h𝒟 v => isSmoothFamily_gaugeMap hU hB h𝒟 v
    have h3 : PointConnection.IsSmoothOn I (interior (S y).source)
        fun _ : M => F.horizontalConnection (y : M) := fun {P _ _ _ U B} hU hB h𝒟 =>
      ((F.horizontalConnection y).contDiffOn hU hB h𝒟).contMDiffOn.comp contMDiffOn_fst
        fun z hz => hz.1
    have h4 : (fun q => f y q • (Ω q - Ω y)) = fun q => f y q • ((θ q).fourForm - Ω y) := by
      funext q
      by_cases hq : q ∈ (S y).source
      · rw [hθ' q hq]
      · have h5 : f y q = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hq (interior_subset (hf y h))
        rw [h5, zero_smul, zero_smul]
    have h5 := MetricBundle.IsExtDeriv.integral (μ := T.volume) (J := I) (F := F.forms)
      (fun q _ => PointConnection.isExtDeriv_transgression (F.horizontalConnection y) (θ q))
      (h3.transgression isOpen_interior hθ) isOpen_interior (f y).contMDiff
        (HasCompactSupport.of_compactSpace _) (hf y)
    rw [h4]
    exact ⟨_, h5, IsBasic.integral T.volume fun q =>
      (PointConnection.isBasic_transgression (F.horizontalConnection y) (θ q)).const_smul (f y q)⟩
  have h3 := integral_sub_eq_sum (μ := T.volume) (χ := fun y => f y) (fun q =>
    (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ q))) Ω (fun y : t => Ω y) (Ω x)
  exact h3 ▸ X.sum_mem fun y _ => X.add_mem (h2 y) (X.smul_mem _ (h1 y))

end QuaternionBundle

end FurtherProofs.InstantonKnot
