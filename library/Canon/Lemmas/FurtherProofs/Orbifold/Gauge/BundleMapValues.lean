/-
Maps of bundles over orbifolds of dimension four and the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint

/-!
# Maps of bundles carry values of the deformation operator

Let a map of two bundles of quaternion algebras over orbifolds of dimension four be given, whose
matrices are rotations.  Then it carries the values of the deformation operator of one bundle, the
pairs of a section and a self-dual two-form, to those of the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isFibreMap_values`: the linear maps between
  the fibres are smooth.
* `FurtherProofs.Orbifold.IsInvariant.isSmooth_values_quaternionBundle`: smooth values over an
  orbifold are those of the invariant bundle on the manifold.
-/

open scoped ContDiff Quaternion Topology Matrix
open Set Manifold
open FurtherProofs.InstantonKnot (formMap formMap_apply sum_smul_sum_smul transpose_mem
  transpose_mul_of_mem valueTurn_mul)
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']

section Manifold

variable {T : InstantonKnot.MetricFrame I (Cover I X) 4}
  {T' : InstantonKnot.MetricFrame I' (Cover I' X') 4} {F : InstantonKnot.QuaternionBundle T}
  {F' : InstantonKnot.QuaternionBundle T'} {j : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
  {U : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : Cover I' X' → Matrix (Fin 4) (Fin 4) ℝ}
  {b : Cover I' X' → FormSpace} (h : F'.IsBundleMap F j U B b)
  (hB : ∀ y ∈ j.source, B y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {x : Cover I' X'}
  (hx : x ∈ j.source)
include h hB hx

/-- The linear maps between the values over two manifolds are smooth in gauges. -/
private theorem exists_read_values {k : T.Index} {l : T'.Index} (hk : j x ∈ T.source k)
    (hl : x ∈ T'.source l) : ∃ L : Cover I' X' → FormSpace →L[ℝ] FormSpace,
      ContMDiffAt I' 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ L x ∧ ∀ᶠ y in 𝓝 x, ∀ v,
        F'.values.turn l y (formMap (valueTurn (B y)) (U y).symm v) =
          L y (F.values.turn k (j y) v) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.readMap F.toMetricBundle j U k l x) := contDiffAt_map_inverse _
  have h2 : j.target ∩ j.symm ⁻¹' T'.source l ∩ T.source k ∈ 𝓝 (j x) :=
    ((j.isOpen_inter_preimage_symm (T'.isOpen_source l)).inter (T.isOpen_source k)).mem_nhds
      ⟨⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩, hk⟩
  refine ⟨fun y => formMap (valueTurn (T'.pushMatrix T j k l (j y)))
      (F'.readMap F.toMetricBundle j U k l y).inverse,
    MetricBundle.contMDiffAt_formMap (PropertyP.contMDiffAt_valueTurn fun i m =>
      ((InstantonKnot.MetricFrame.contMDiffOn_pushMatrix h.contMDiffOn h.contMDiffOn_symm k l i
        m).contMDiffAt h2).comp x (h.contMDiffAt hx))
          (h1.comp_contMDiffAt (h.isCovered k l x hx hk hl)), ?_⟩
  filter_upwards [(j.isOpen_inter_preimage (T.isOpen_source k)).mem_nhds ⟨hx, hk⟩] with y hy v
  have h3 : T'.pushMatrix T j k l (j y) = T'.turn l y * B y * (T.turn k (j y))ᵀ := by
    have h4 := InstantonKnot.MetricFrame.pushMatrix_eq l hy.2 fun i =>
      (InstantonKnot.push_apply (T'.frame i) hy.1).trans (h.mfderiv_frame i hy.1)
    rwa [j.left_inv hy.1] at h4
  have h4 := T.turn_mem k (j y)
  have h5 : valueTurn (T'.pushMatrix T j k l (j y)) * valueTurn (T.turn k (j y)) =
      valueTurn (T'.turn l y) * valueTurn (B y) := by
    have h6 := T'.turn_mem l y
    rw [h3, ← valueTurn_mul (mul_mem (mul_mem h6 (hB y hy.1)) (transpose_mem h4)) h4,
      Matrix.mul_assoc, transpose_mul_of_mem h4, mul_one, valueTurn_mul h6 (hB y hy.1)]
  refine PiLp.ext fun i => (F'.values_turn_apply l y _ i).trans ?_
  rw [InstantonKnot.MetricBundle.readMap, ContinuousLinearMap.inverse_equiv, formMap_apply]
  simp only [F.values_turn_apply, formMap_apply, map_sum, map_smul, sum_smul_sum_smul, h5]
  simp

/-- Smooth values over a manifold are carried to smooth values. -/
private theorem isSmoothAt_values {a : Cover I X → FormSpace} (ha : F.values.IsSmoothAt a (j x)) :
    F'.values.IsSmoothAt (fun y => formMap (valueTurn (B y)) (U y).symm (a (j y))) x := by
  obtain ⟨L, hL, hL'⟩ := exists_read_values h hB hx (T.mem_source_index _) (T'.mem_source_index x)
  exact (hL.clm_apply (ContMDiffAt.comp x ha (h.contMDiffAt hx))).congr_of_eventuallyEq
    (hL'.mono fun y hy => hy _)

end Manifold

section Inverse

variable {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
include hR

theorem inv_mem_specialOrthogonalGroup : R⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.inv_eq_left_inv (transpose_mul_of_mem hR)]
  exact transpose_mem hR

/-- The matrices of values of a rotation and of its inverse. -/
theorem valueTurn_mul_valueTurn_inv : valueTurn R * valueTurn R⁻¹ = 1 := by
  rw [← valueTurn_mul hR (inv_mem_specialOrthogonalGroup hR), Matrix.mul_nonsing_inv _
    ((Matrix.mem_specialOrthogonalGroup_iff.1 hR).2 ▸ isUnit_one),
    InstantonKnot.valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, InstantonKnot.symbolMatrix]

/-- A change of frames of values and its inverse. -/
private theorem formMap_formMap_inv (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : FormSpace) :
    formMap (valueTurn R) (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap (valueTurn R⁻¹) (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v) = v := by
  refine PiLp.ext fun i => ?_
  simp [formMap_apply, sum_smul_sum_smul, valueTurn_mul_valueTurn_inv hR, Matrix.one_apply]

end Inverse

/-- Smooth values over a manifold in two frames. -/
private theorem isSmooth_values_iff {T T' : InstantonKnot.MetricFrame I (Cover I X) 4}
    {F : InstantonKnot.QuaternionBundle T} {F' : InstantonKnot.QuaternionBundle T'}
    {U : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : Cover I X → Matrix (Fin 4) (Fin 4) ℝ}
    {b : Cover I X → FormSpace} (h : F'.IsBundleMap F (.refl (Cover I X)) U B b)
    (hT : T'.IsPositive T (.refl (Cover I X)))
    (hB : ∀ y, B y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {a : Cover I X → FormSpace} :
    F'.values.IsSmooth a ↔
      F.values.IsSmooth fun y => formMap (valueTurn (B y)⁻¹) (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y) := by
  refine ⟨fun ha => InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_,
    fun ha => InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_⟩
  · exact isSmoothAt_values (h.symm hT) (fun y _ => inv_mem_specialOrthogonalGroup (hB y))
      (mem_univ y) (ha.isSmoothAt y)
  · exact (isSmoothAt_values h (fun y _ => hB y) (mem_univ y)
      (ha.isSmoothAt y)).congr_of_eventuallyEq (.of_forall fun z =>
        (formMap_formMap_inv (hB z) (U z) (a z)).symm)

section

variable [I'.Boundaryless] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin 4) (Fin 4) ℝ} {b : X' → FormSpace}

/-- Values are carried by linear maps between the fibres over a lift. -/
theorem QuaternionBundle.IsBundleMapLift.isFibreLift_values {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {C : Cover I' X' → Matrix (Fin 4) (Fin 4) ℝ} {c : Cover I' X' → FormSpace}
    (h : F'.IsBundleMapLift F j U B b x e W C c)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    F'.values.IsFibreLift F.values j (fun x => formMap (valueTurn (B x)) (U x).symm) x e
      fun y => formMap (valueTurn (C y)) (W y).symm where
  toIsLift := h.toIsLift
  exists_read := exists_read_values h.isBundleMap (h.mem_specialOrthogonalGroup hB)
    h.lift_mem_source (h.apply_lift ▸ T.cover.mem_source_index _) (T'.cover.mem_source_index _)
  apply_eq hy hy' := by rw [(h.apply_eq hy hy').1, (h.apply_eq hy hy').2.1]

/-- **Values are carried by linear maps** between the fibres. -/
theorem QuaternionBundle.IsBundleMap.isFibreMap_values (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    F'.values.IsFibreMap F.values j fun x => formMap (valueTurn (B x)) (U x).symm := fun x hx => by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact ⟨e, _, he.isFibreLift_values hB⟩

end

section Invariant

variable {T : InstantonKnot.MetricFrame I (Cover I X) 4}
  {hT : ∀ m : Move I X, T.IsIsometry T (move m)} {F : InstantonKnot.QuaternionBundle T}
  {U : Move I X → Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : IsInvariant hT F.toMetricBundle U)
  (hmul : ∀ m y p q, U m y (p * q) = U m y p * U m y q)

/-- **Smooth values** over the orbifold and in an invariant bundle. -/
theorem IsInvariant.isSmooth_values_quaternionBundle {a : X → FormSpace} :
    (hU.quaternionBundle hmul).values.IsSmooth a ↔ F.values.IsSmooth fun y =>
      formMap (valueTurn (spin hT (base y) y)⁻¹) (U (base y) (lift (proj y)) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (a (proj y)) :=
  isSmooth_values_iff (hU.isBundleMap hmul) (isPositive_coverFrame hT)
    fun y => spin_mem hT (base y) y

/-- **Values in the gauges** of the two bundles. -/
theorem IsInvariant.exists_read_values {k : (metricFrame hT).cover.Index} {l : T.Index}
    {x : Cover I X} (hk : x ∈ (metricFrame hT).cover.source k) (hl : x ∈ T.source l) :
    ∃ σ : Cover I X → FormSpace →L[ℝ] FormSpace,
      ContMDiffAt I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ σ x ∧ Function.Injective (σ x) ∧
        ∀ᶠ y in 𝓝 x, ∀ a : X → FormSpace,
          (hU.quaternionBundle hmul).values.cover.read k (a ∘ proj) y =
            σ y (F.values.turn l y (formMap (valueTurn (spin hT (base y) y)⁻¹)
              (U (base y) (lift (proj y)) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (proj y)))) := by
  have hB (y : Cover I X) := spin_mem hT (base y) y
  obtain ⟨σ, hσ, h1⟩ := Orbifold.exists_read_values (hU.isBundleMap hmul) (fun y _ => hB y)
    (mem_univ x) hl hk
  refine ⟨σ, hσ, (injective_iff_map_eq_zero _).2 fun w hw => ?_, h1.mono fun y hy a => ?_⟩
  · have h2 := h1.self_of_nhds ((F.values.turn l x).symm w)
    have h3 : σ x (F.values.turn l x ((F.values.turn l x).symm w)) = 0 := by
      rw [LinearIsometryEquiv.apply_symm_apply, hw]
    have h4 := (LinearIsometryEquiv.map_eq_zero_iff _).1 (h2.trans h3)
    have h5 := formMap_formMap_inv (inv_mem_specialOrthogonalGroup (hB x))
      (U (base x) (lift (proj x))).symm ((F.values.turn l x).symm w)
    have h6 : IsUnit (spin hT (base x) x).det :=
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hB x)).2 ▸ isUnit_one
    rw [Matrix.nonsing_inv_nonsing_inv _ h6, h4, map_zero] at h5
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h5.symm
  · refine Eq.trans (congrArg ((hU.quaternionBundle hmul).onCover.values.turn k y) ?_) (hy _)
    exact (formMap_formMap_inv (hB y) _ _).symm

end Invariant

end FurtherProofs.Orbifold
