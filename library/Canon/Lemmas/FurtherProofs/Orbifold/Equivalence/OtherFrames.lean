/-
Families of equations over orbifolds with respect to the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.FamilyTerms

/-!
# Families of equations in other frames over orbifolds

A bundle of quaternion algebras over an orbifold with frames is the same bundle for the frames of
another metric, which is changed on a compact set.  So the identity is an equivalence of the two,
and a family of metrics and perturbations has an image, the same family in the other frames.  At
the singular points the derivative of the identity is determined only up to the isotropy, so the
frames are compared at the regular ones.

## Main definitions

* `FurtherProofs.Orbifold.Family.stretch`: **the family in the frames of another metric**.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isEquivalence_stretch`: the identity is an
  equivalence.
* `FurtherProofs.Orbifold.Family.isImage_stretch`: **the problems correspond**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (formMap formMap_one_id)

/-- The values of the equation are carried by linear maps between the fibres if the map of the
bundles is an isometry. -/
theorem QuaternionBundle.IsBundleMap.isFibreMap_values_of_isIsometry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] [I'.Boundaryless]
    {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : X' → Matrix (Fin 4) (Fin 4) ℝ} {b : X' → FormSpace} (h : F'.IsBundleMap F j U B b)
    (hj : T'.IsIsometry T j) :
    F'.values.IsFibreMap F.values j fun y => formMap (valueTurn (B y)) (U y).symm :=
  h.isFibreMap_values fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    exact he.derivMatrix_eq ▸ hj.derivMatrix_mem he.toIsLift he.lift_mem_source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {K : Set M}

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) {G : T.Stretch} [T2Space M]
  (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **The identity is an equivalence** between the bundles with the frames of two metrics. -/
theorem isEquivalence_stretch :
    (F.stretch G).IsEquivalence F (.refl M) (fun _ => .refl ℝ ℍ[ℝ]) K where
  source_eq := rfl
  target_eq := rfl
  isPositive x _ := ⟨_, isLift_refl x, contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun y _ => ⟨G.toFun (proj y), G.det_pos _, fun i => by
      show mfderiv I I id y (∑ l, G.toFun (proj y) i l • T.cover.frame l y) = _
      rw [mfderiv_id]
      rfl⟩⟩
  isCovered x _ := ⟨_, fun _ => .refl ℝ ℍ[ℝ], isLift_refl x,
    fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩
  map_mul _ _ _ := rfl
  isCompact := hK
  isIdentification := by
    have hU := hK.isClosed.isOpen_compl
    refine (F.toMetricBundle.isIdentification_stretch hU h).symm.of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    simp [hU.interior_eq]
  lift_eq _ := rfl

/-- At the regular points the derivative of the identity is given by the metric, and the connections
are the same. -/
private theorem eq_of_regular {x : M} (hx : lift (I := I) x ∈ regular) :
    (F.isEquivalence_stretch hK h).matrix x = G.toFun x ∧
      (F.isEquivalence_stretch hK h).shift x = 0 := by
  have h0 := F.isEquivalence_stretch hK h
  obtain ⟨e, W, C, c, he⟩ := h0.isBundleMap.exists_lift (h0.mem_source x)
  have h1 : e =ᶠ[𝓝 (lift x)] id := by
    obtain ⟨V, hV, hxV, -, hinj⟩ := exists_injOn_proj hx
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source, hV.mem_nhds hxV,
      he.tendsto_lift.eventually (hV.mem_nhds hxV)] with z hz hzV hze
      using hinj hze hzV (he.proj_apply hz)
  have h2 : W =ᶠ[𝓝 (lift x)] fun _ => .refl ℝ ℍ[ℝ] := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source, isOpen_regular.mem_nhds hx]
      with z hz hzr using (he.apply_eq hz (.inr hzr)).1
  have h3 : C (lift x) = G.toFun x := T.cover.eq_of_sum_smul_frame_eq (x := lift x) fun i => by
    have h4 := he.isBundleMap.mfderiv_frame i he.lift_mem_source
    rw [h1.mfderiv_eq, mfderiv_id] at h4
    refine (congrArg (fun z => (∑ l, C (lift x) i l • T.cover.frame l z : E))
      he.apply_lift).symm.trans (h4.symm.trans ?_)
    show ∑ l, G.toFun (proj (lift (I := I) x)) i l • T.cover.frame l (lift x) = _
    rw [proj_lift]
  have h4 : c (lift x) = 0 := PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (he.isBundleMap.re_eq_zero _ i) fun v => by
    set k := T.cover.index (lift x)
    let φ (y : Cover I M) : ℍ[ℝ] := (F.cover.turn k y).symm (F.cover.turn k (lift x) v)
    have hφ : φ (lift x) = v := (F.cover.turn k (lift x)).symm_apply_apply v
    have h5 : F.cover.IsSmoothAt φ (lift x) := (contMDiffAt_const
      (c := F.cover.turn k (lift x) v)).congr_of_eventuallyEq
        (.of_forall fun y => (F.cover.turn k y).apply_symm_apply _)
    have h6 := he.isBundleMap.deriv_comp i he.lift_mem_source (he.apply_lift ▸ h5.isDiffAt)
    have h7 : (fun y => (W y).symm (φ (e y))) =ᶠ[𝓝 (lift x)] φ := by
      filter_upwards [h1, h2] with y hy hy'
      rw [hy, hy']
      rfl
    have h8 := (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h7 i).symm.trans h6
    rw [h2.eq_of_nhds, h3, h1.eq_of_nhds] at h8
    have h9 : ∑ l, G.cover.toFun (lift x) i l • F.cover.deriv l φ (lift x) =
        ∑ l, G.toFun x i l • F.cover.deriv l φ (lift x) - ⁅c (lift x) i, φ (lift x)⁆ :=
      (F.cover.deriv_stretch G.cover i φ (lift x)).symm.trans h8
    rw [G.cover_toFun, Function.comp_apply, proj_lift, hφ] at h9
    exact sub_eq_self.1 h9.symm
  have h5 := (he.apply_eq he.lift_mem_source (mem_insert _ _)).2
  rw [proj_lift] at h5
  exact ⟨h5.1.symm.trans h3, h5.2.symm.trans h4⟩

/-- Connections have their components along the frames of the other metric. -/
theorem carry_stretch {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    (F.isEquivalence_stretch hK h).carry A = G.components A := by
  have h0 := F.isEquivalence_stretch hK h
  have h1 : h0.carry A ∘ proj = G.components A ∘ proj :=
    InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := (F.stretch G).forms.cover)
      (h0.isConnection_carry.2 hA).1 ((F.isConnection_components G).2 hA).1 dense_regular
        fun y hy => by
      obtain ⟨h2, h3⟩ := F.eq_of_regular hK h (x := proj y) (lift_mem_regular_iff.2 hy)
      rw [Function.comp_apply, h0.carry_apply, h2, h3, add_zero]
      exact PiLp.ext fun i =>
        (InstantonKnot.formMap_apply _ _ _ _).trans (G.components_apply A _ i).symm
  funext x
  have h2 := congrFun h1 (lift x)
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h2

end QuaternionBundle

private theorem valueTurn_one : valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  rw [InstantonKnot.valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, InstantonKnot.symbolMatrix]

namespace Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] (P : Family F Λ) {G : T.Stretch} (hK : IsCompact K)
  (h : ∀ x ∉ K, G.toFun x = 1)

/-- **The family in the frames of the metric `G`.** -/
def stretch : Family (F.stretch G) Λ where
  metric l := G.relative (P.metric l)
  isSmoothFamily_metric := P.isSmoothFamily_metric.relative G
  core := P.core ∪ K
  isCompact_core := P.isCompact_core.union hK
  metric_eq_one l x hx := G.relative_toFun_eq_one _
    ((P.metric_eq_one l fun h => hx (.inl h)).trans (h x fun h => hx (.inr h)).symm)
  fixedTerm := P.fixedTerm.stretch hK h
  Index := P.Index
  localTerm m := (P.localTerm m).stretch hK h
  hasCompactDomain m := (P.hasCompactDomain m).stretch hK h
  support_subset m := (P.support_subset m).trans subset_union_left
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient

/-- The terms are the same. -/
theorem term_stretch (l : Λ) (A : M → FormSpace) :
    (P.stretch hK h).term l (G.components A) = P.term l A := by
  funext x
  have h1 (Q : Perturbation F) : (Q.stretch hK h).toFun (G.components A) x = Q.toFun A x :=
    congrFun (Q.stretch_toFun hK h A) x
  exact congrArg₂ (· + ·) (h1 _) (Finset.sum_congr rfl fun m _ => congrArg _ (h1 _))

/-- At the regular points the frames of the metrics of the two families are the same. -/
theorem turn_stretch (l : Λ) {x : M} (hx : lift (I := I) x ∈ regular) :
    (F.isEquivalence_stretch hK h).turn ((P.stretch hK h).metric l) (P.metric l) x = 1 := by
  rw [QuaternionBundle.IsEquivalence.turn, (F.eq_of_regular hK h hx).1]
  show (P.metric l).toFun x * (G.toFun x)⁻¹ * G.toFun x * ((P.metric l).toFun x)⁻¹ = 1
  rw [Matrix.mul_assoc _ _ (G.toFun x), Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit, mul_one,
    Matrix.mul_nonsing_inv _ ((P.metric l).det_pos x).ne'.isUnit]

omit [T2Space M] in
/-- The identity is an isometry for the metrics of the two families. -/
private theorem isIsometry (l : Λ) : ((T.stretch G).stretch (G.relative (P.metric l))).IsIsometry
    (T.stretch (P.metric l)) (.refl M) :=
  (F.toMetricBundle.isIdentification_relative G (P.metric l)).toIsIdentification.isIsometry

/-- The values of the equation are carried by a rotation, which does not change them. -/
private theorem formMap_turn_eq (l : Λ) {τ : M → FormSpace} (hτ : F.values.IsSmooth τ) (x : M) :
    formMap (valueTurn ((F.isEquivalence_stretch hK h).turn ((P.stretch hK h).metric l)
      (P.metric l) x)) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm (τ x) = τ x := by
  have h0 := F.isEquivalence_stretch hK h
  have h1 := (h0.isBundleMap.stretch ((P.stretch hK h).metric l) (P.metric l) fun x _ =>
    (h0.turn_mul _ _ x).symm).isFibreMap_values_of_isIsometry (P.isIsometry l)
  have h2 (x : M) : F.values.IsSmoothAt (fun x => formMap (valueTurn ((F.isEquivalence_stretch
      hK h).turn ((P.stretch hK h).metric l) (P.metric l) x)) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm
        (τ x)) x := h1.isSmoothAt (mem_univ x) (hτ.isSmoothAt x)
  have h3 := InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F.values.cover)
    (MetricBundle.isSmooth_iff.2 h2) hτ dense_regular fun y hy => by
      rw [Function.comp_apply, P.turn_stretch hK h l (lift_mem_regular_iff.2 hy), valueTurn_one]
      exact congrArg (fun L : _ →L[ℝ] _ => L (τ (proj y))) formMap_one_id
  have h4 := congrFun h3 (lift x)
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h4

/-- **The problems correspond.** -/
theorem isImage_stretch : (F.isEquivalence_stretch hK h).IsImage (P.problem fun _ _ => ())
    ((P.stretch hK h).problem fun _ _ => ()) where
  isIsometry := P.isIsometry
  term_eq l A x hA := by
    rw [F.carry_stretch hK h hA]
    exact (congrFun (P.term_stretch hK h l A) x).trans
      (P.formMap_turn_eq hK h l (isSmooth_term hA) x).symm
  condition_eq _ _ := rfl

end Family

end FurtherProofs.Orbifold
