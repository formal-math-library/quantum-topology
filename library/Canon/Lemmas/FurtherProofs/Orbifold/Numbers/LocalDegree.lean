/-
Degrees of gauge transformations over orbifolds which have a part in common.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceExchange
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Join
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.GaugeDegree

/-!
# The degree of a gauge transformation is local

Open parts of two closed orbifolds of dimension three with bundles are identified.  Gauge
transformations which are the identity off a compact set in this part, and correspond on it, have
the same degree: the difference of the values of the Chern-Simons function is an integral over this
part, and the two spectral flows agree by excision.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.HasDegree.of_isIdentification`: the degree is local.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_hasDegree_of_isIdentification`: degrees exist if
  the part is also one of a quotient by involutions.
-/

open scoped Manifold Quaternion Topology
open Set MeasureTheory
open FurtherProofs.InstantonKnot (inner_pairSymbol isDiracSymbol_pairSymbol pairSymbol pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I' Y] {T' : MetricFrame I' Y 3} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X Y} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a' b' : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]} {u' : Y → ℍ[ℝ]} {K : Set X} {m : ℤ}

/-- The density of the difference vanishes where the connections agree. -/
private theorem transgression_pathForm_eq_zero {x : X} (h : a x = b x) :
    F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => b) (0, x) 0 = 0 := by
  have h1 := F.cylinder.abs_transgression_le (pathForm fun _ => a) (pathForm fun _ => b) (0, x) 0
  have h2 : pathForm (fun _ => b) (0, x) - pathForm (fun _ => a) (0, x) = 0 :=
    sub_eq_zero.2 (congrArg InstantonKnot.liftForm h.symm)
  rw [h2] at h1
  exact abs_nonpos_iff.1 (h1.trans_eq (by simp))

/-- The transform of the reference connection off the support of a gauge transformation. -/
private theorem gaugeTransform_zero_eq (hK : IsClosed K) (h1 : ∀ x ∉ K, u x = 1) {x : X}
    (hx : x ∉ K) : F.gaugeTransform u 0 x = 0 := by
  have h2 : u =ᶠ[𝓝 x] 1 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h1 y hy
  rw [gaugeTransform_congr h2, gaugeTransform_one, Pi.zero_apply]

variable [I.Boundaryless] [I'.Boundaryless]

/-- The density of the difference in a common part. -/
private theorem transgression_pathForm_comp (hj : F.IsIdentification F'.toMetricBundle j)
    (ha' : F'.IsConnection a') (hb' : F'.IsConnection b') (ha : EqOn a (a' ∘ j) j.source)
    (hb : EqOn b (b' ∘ j) j.source) {x : X} (hx : x ∈ j.source) :
    F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => b) (0, x) 0 =
      F'.cylinder.transgression (pathForm fun _ => a') (pathForm fun _ => b') (0, j x) 0 := by
  have hx' : ((0 : ℝ), x) ∈ ((OpenPartialHomeomorph.refl ℝ).prod j).source := ⟨mem_univ _, hx⟩
  have h {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {c' : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hc' : F'.IsConnection c') (h : EqOn c (c' ∘ j) j.source) (i l : Fin 4) :
      F.cylinder.curvature (pathForm fun _ => c) i l (0, x) =
        F'.cylinder.curvature (pathForm fun _ => c') i l (0, j x) := by
    refine (curvature_congr (B := (pathForm fun _ => c') ∘ (OpenPartialHomeomorph.refl ℝ).prod j)
      ?_ i l).trans (curvature_comp hj.cylinder hx'
        (hc'.path.isConnection_pathForm.1.isDiffAt _) i l)
    filter_upwards [((OpenPartialHomeomorph.refl ℝ).prod j).open_source.mem_nhds hx'] with p hp
      using congrArg InstantonKnot.liftForm (h hp.2)
  have h1 : pathForm (fun _ => a) (0, x) = pathForm (fun _ => a') (0, j x) :=
    congrArg InstantonKnot.liftForm (ha hx)
  have h2 : pathForm (fun _ => b) (0, x) = pathForm (fun _ => b') (0, j x) :=
    congrArg InstantonKnot.liftForm (hb hx)
  simp only [transgression, h ha' ha, h hb' hb, h1, h2]

/-- A gauge transformation in a common part is one of the other bundle. -/
private theorem mem_gaugeGroup_of_isIdentification (hj : F.IsIdentification F'.toMetricBundle j)
    (hu' : u' ∈ F'.gaugeGroup) (hK : IsClosed K) (hKj : K ⊆ j.source) (h1 : ∀ x ∉ K, u x = 1)
    (huu' : ∀ x ∈ j.source, u' (j x) = u x) : u ∈ F.gaugeGroup := by
  have h (x : X) : F.IsSmoothAt u x ∧ ‖u x‖ = 1 := by
    by_cases hx : x ∈ K
    · refine ⟨MetricBundle.IsSmoothAt.congr_of_eventuallyEq
        ((hj.isSmoothAt_comp_iff (hKj hx)).2 (hu'.1.isSmoothAt _)) ?_, ?_⟩
      · filter_upwards [j.open_source.mem_nhds (hKj hx)] with y hy using (huu' y hy).symm
      · rw [← huu' x (hKj hx), hu'.2]
    · refine ⟨MetricBundle.IsSmoothAt.congr_of_eventuallyEq ((one_mem F.gaugeGroup).1.isSmoothAt x)
        ?_, by rw [h1 x hx, norm_one]⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h1 y hy
  exact ⟨MetricBundle.isSmooth_iff.2 fun x => (h x).1, fun x => (h x).2⟩

/-- A gauge transformation near the points of a common part. -/
private theorem gaugeTransform_zero_comp (hj : F.IsIdentification F'.toMetricBundle j)
    (hu : u ∈ F.gaugeGroup) (huu' : ∀ x ∈ j.source, u' (j x) = u x) :
    EqOn (F.gaugeTransform u 0) (F'.gaugeTransform u' 0 ∘ j) j.source := fun x hx => by
  have h1 : u' =ᶠ[𝓝 (j x)] u ∘ j.symm := by
    filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
    rw [Function.comp_apply, ← huu' _ (j.map_target hy), j.right_inv hy]
  rw [Function.comp_apply, gaugeTransform_congr h1, gaugeTransform_comp hj hu (j.map_source hx),
    j.left_inv hx]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace Y] [BorelSpace Y]

/-- The values of the Chern-Simons function at two connections which differ in a common part. -/
private theorem chernSimonsDifference_eq_of_isIdentification
    (hj : F.IsIdentification F'.toMetricBundle j) (ha' : F'.IsConnection a')
    (hb' : F'.IsConnection b') (ha : EqOn a (a' ∘ j) j.source) (hb : EqOn b (b' ∘ j) j.source)
    (h : ∀ x ∉ j.source, a x = b x) (h' : ∀ y ∉ j.target, a' y = b' y) :
    F.chernSimonsDifference a b = F'.chernSimonsDifference a' b' := by
  have h1 := hj.toIsIdentification.integral_comp (f := fun y => F'.cylinder.transgression
    (pathForm fun _ => a') (pathForm fun _ => b') (0, y) 0)
    ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp_stronglyMeasurable
      ((isSmooth_transgression ha'.path.isConnection_pathForm
        hb'.path.isConnection_pathForm).stronglyMeasurable.comp_measurable
          measurable_prodMk_left)).aestronglyMeasurable
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    transgression_pathForm_eq_zero (h' y hy)] at h1
  rw [chernSimonsDifference, chernSimonsDifference, ← h1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := j.source) fun x hx =>
      transgression_pathForm_eq_zero (h x hx)]
  exact congrArg _ (setIntegral_congr_fun j.open_source.measurableSet fun x hx =>
    transgression_pathForm_comp hj ha' hb' ha hb hx)

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

/-- Conjugation by two gauge transformations which correspond. -/
private theorem conjPairs_apply (hu : u ∈ F.gaugeGroup) (hu' : u' ∈ F'.gaugeGroup) {x : X} {y : Y}
    (h : u' y = u x) {v : SmoothSection F.imaginaryPairs} {v' : SmoothSection F'.imaginaryPairs}
    {c : ℝ} (hv : v' y = c • v x) : conjPairs hu' v' y = c • conjPairs hu v x := by
  have h1 (q q' : ℍ[ℝ]) (hq : q' = c • q) :
      (u' y)⁻¹ * q' * u' y = c • ((u x)⁻¹ * q * u x) := by
    rw [hq, h, mul_smul_comm, smul_mul_assoc]
  have h2 : (v' y).1.fst = c • (v x).1.fst := congrArg (fun w => w.1.fst) hv
  have h3 (i : Fin 3) : (v' y).1.snd i = c • (v x).1.snd i := congrArg (fun w => w.1.snd i) hv
  exact Subtype.ext (WithLp.ofLp_injective 2
    (Prod.ext (h1 _ _ h2) (PiLp.ext fun i => h1 _ _ (h3 i))))

/-- Conjugation by the identity. -/
private theorem conjPairs_apply_of_eq_one (hu : u ∈ F.gaugeGroup) {x : X} (h : u x = 1)
    (v : SmoothSection F.imaginaryPairs) : conjPairs hu v x = v x := by
  have h1 (q : ℍ[ℝ]) : (u x)⁻¹ * q * u x = q := by rw [h, inv_one, one_mul, mul_one]
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (h1 _) (PiLp.ext fun i => h1 _)))

/-- The spectral flows to two gauge transforms of the reference connections. -/
private theorem isSliceFlow_of_isIdentification (hj : F.IsIdentification F'.toMetricBundle j)
    (hu : u ∈ F.gaugeGroup) (hu' : u' ∈ F'.gaugeGroup) (hK : IsCompact K) (hKj : K ⊆ j.source)
    (h1 : ∀ x ∉ K, u x = 1) (h1' : ∀ y ∉ j '' K, u' y = 1) (huu' : ∀ x ∈ j.source, u' (j x) = u x)
    (h : IsSliceFlow (F := F'.imaginaryPairs) pairSymbol
      (F'.hessian (isConnection_zero (F := F')).1)
      (F'.hessian ((isConnection_zero (F := F')).gaugeTransform hu').1) m) :
    IsSliceFlow (F := F.imaginaryPairs) pairSymbol (F.hessian (isConnection_zero (F := F)).1)
      (F.hessian ((isConnection_zero (F := F)).gaugeTransform hu).1) m := by
  have hF : F.imaginaryPairs.IsIdentification F'.imaginaryPairs j :=
    MetricBundle.IsIdentification.restrict
      (fun x hx => (hj x hx).imp fun _ h => h.prod h.forms) _ _
  rw [hessian_eq_operator] at h ⊢
  refine IsSliceFlow.of_isIdentification hF F.isParallelSymbol_imaginaryPairs
    F'.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol inner_pairSymbol
    (isSymmetric_hessian _) (isSymmetric_hessian _) ?_ h hK hKj
    (J := conjPairs hu) (J' := conjPairs hu')
    (fun v x hx => conjPairs_apply_of_eq_one hu (h1 x hx) v)
    (fun v y hy => conjPairs_apply_of_eq_one hu' (h1' y hy) v)
    (fun v v' c x hx hv => conjPairs_apply hu hu' (huu' x hx) hv) (fun v => ?_) fun v => ?_
  · exact exists_isExtension_hessian (isConnection_zero.gaugeTransform hu)
  · rw [← hessian_eq_operator isConnection_zero.1]
    exact hessian_gaugeTransform isConnection_zero hu v
  · rw [← hessian_eq_operator isConnection_zero.1]
    exact hessian_gaugeTransform isConnection_zero hu' v

/-- **The degree is local.**  Let a part of one orbifold with its bundle be a part of another one.
Gauge transformations which are the identity off a compact set in this part, and correspond on it,
have the same degree. -/
theorem HasDegree.of_isIdentification (hj : F.IsIdentification F'.toMetricBundle j)
    (h : F'.HasDegree u' m) (hK : IsCompact K) (hKj : K ⊆ j.source) (hu : ∀ x ∉ K, u x = 1)
    (hu' : ∀ y ∉ j '' K, u' y = 1) (huu' : ∀ x ∈ j.source, u' (j x) = u x) : F.HasDegree u m := by
  have hg := mem_gaugeGroup_of_isIdentification hj h.mem_gaugeGroup hK.isClosed hKj hu huu'
  refine hasDegree_of_isConnection hg isConnection_zero ?_
    (isSliceFlow_of_isIdentification hj hg h.mem_gaugeGroup hK hKj hu hu' huu'
      (h.isSliceFlow isConnection_zero))
  have hK' : IsClosed (j '' K) := (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
  rw [← h.chernSimonsDifference_eq isConnection_zero]
  refine chernSimonsDifference_eq_of_isIdentification hj isConnection_zero
    (isConnection_zero.gaugeTransform h.mem_gaugeGroup) (fun x hx => rfl)
    (gaugeTransform_zero_comp hj hg huu') (fun x hx => ?_) fun y hy => ?_
  · exact (gaugeTransform_zero_eq hK.isClosed hu fun h => hx (hKj h)).symm
  · exact (gaugeTransform_zero_eq hK' hu' fun h =>
      hy (image_subset_iff.2 (fun x hx => j.map_source (hKj hx)) h)).symm

/-- **Gauge transformations with small support** have degrees, if the small set is also a part of a
quotient by involutions. -/
theorem exists_hasDegree_of_isIdentification [IsInvolutive I' Y]
    (hj : F.IsIdentification F'.toMetricBundle j) (hu : u ∈ F.gaugeGroup) (hK : IsCompact K)
    (hKj : K ⊆ j.source) (h1 : ∀ x ∉ K, u x = 1) : ∃ m, F.HasDegree u m := by
  classical
  let u' : Y → ℍ[ℝ] := fun y => if y ∈ j.target then u (j.symm y) else 1
  have hu1 : ∀ y ∈ j.target, u' y = u (j.symm y) := fun y hy => if_pos hy
  have huu' : ∀ x ∈ j.source, u' (j x) = u x := fun x hx => by
    rw [hu1 _ (j.map_source hx), j.left_inv hx]
  have h1' : ∀ y ∉ j '' K, u' y = 1 := fun y hy => by
    by_cases h : y ∈ j.target
    · rw [hu1 y h, h1 _ fun h2 => hy ⟨_, h2, j.right_inv h⟩]
    · exact if_neg h
  obtain ⟨m, hm⟩ := exists_hasDegree (mem_gaugeGroup_of_isIdentification hj.symm hu
    (hK.image_of_continuousOn (j.continuousOn.mono hKj)).isClosed
    (image_subset_iff.2 fun x hx => j.map_source (hKj hx)) h1' fun y hy => (hu1 y hy).symm)
  exact ⟨m, hm.of_isIdentification hj hK hKj h1 h1' huu'⟩

end FurtherProofs.Orbifold.QuaternionBundle
