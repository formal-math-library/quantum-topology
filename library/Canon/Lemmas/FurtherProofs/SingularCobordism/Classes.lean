/-
Classes of sections over a cobordism, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Volume

/-!
# Classes of sections over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  What
holds almost everywhere over the orbifold holds almost everywhere over the complement of the surface
and the sheet, so that the class of a section is determined by its components in the orthonormal
frame of the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.ae_of_ae`: sets of measure zero.
* `FurtherProofs.Orbifold.IsCobordism.valueAt_eq_of_readPath`,
  `FurtherProofs.Orbifold.IsCobordism.valueAt_eq_of_readValue`: the components.
* `FurtherProofs.Orbifold.IsCobordism.toClass_eq`: **the class of a section**.
-/

open scoped Quaternion
open SingularInstanton Set MeasureTheory
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (component readPath readValue)

noncomputable section

/-- An invertible matrix is injective on vectors of quaternions. -/
private theorem eq_of_sum_smul_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0)
    {a b : Fin m → ℍ[ℝ]} (h : ∀ i, ∑ j, A i j • a j = ∑ j, A i j • b j) : a = b := by
  have h1 (c : Fin m → ℍ[ℝ]) (j : Fin m) : ∑ i, A⁻¹ j i • ∑ k, A i k • c k = c j := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)]
    simp [Matrix.one_apply]
  funext j
  rw [← h1 a, ← h1 b]
  simp only [h]

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : QuaternionBundle T}
  {r : X → ℝ × ℍ[ℝ]}

/-- The map to `ℝ × S³` is a measurable embedding. -/
theorem measurableEmbedding (h : IsCobordism V G A₀ R F r) :
    MeasurableEmbedding fun x => ((r x).1, linearIsometryEquivTuple (r x).2) := by
  have hf : Continuous fun x => ((r x).1, linearIsometryEquivTuple (r x).2) :=
    h.continuous.fst.prodMk (linearIsometryEquivTuple.continuous.comp h.continuous.snd)
  have hi : Function.Injective fun x => ((r x).1, linearIsometryEquivTuple (r x).2) :=
    fun x y hxy => h.injective (Prod.ext (Prod.ext_iff.1 hxy).1
      (linearIsometryEquivTuple.injective (Prod.ext_iff.1 hxy).2))
  refine ⟨hi, hf.measurable, fun s hs => ?_⟩
  have h1 : s = ⋃ n, Subtype.val ''
      (Subtype.val ⁻¹' s : Set (proj '' compactCovering (Cover I X) n)) := by
    simp only [Subtype.image_preimage_coe, ← iUnion_inter, ← image_iUnion,
      iUnion_compactCovering, image_univ, (isOpenQuotientMap_proj I X).surjective.range_eq,
      univ_inter]
  rw [h1, image_iUnion]
  refine .iUnion fun n => ?_
  have h2 := (isCompact_compactCovering (Cover I X) n).image continuous_proj
  have h3 := isCompact_iff_compactSpace.1 h2
  rw [image_image]
  exact ((hf.comp continuous_subtype_val).isClosedEmbedding (hi.comp
    Subtype.val_injective)).measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe hs)

/-- What holds almost everywhere over the orbifold holds almost everywhere over the complement. -/
theorem ae_of_ae [I.Boundaryless] (h : IsCobordism V G A₀ R F r)
    {P : ℝ × EuclideanSpace ℝ (Fin 4) → Prop}
    (hP : ∀ᵐ x ∂T.volume, P ((r x).1, linearIsometryEquivTuple (r x).2)) :
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V p.1 → P p := by
  let f (x : X) : ℝ × EuclideanSpace ℝ (Fin 4) := ((r x).1, linearIsometryEquivTuple (r x).2)
  have h0 (x : X) : toQuaternion (f x).2 = (r x).2 := linearIsometryEquivTuple.symm_apply_apply _
  have hV : ∀ p ∈ {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V p.1}, ∃ x, f x = p :=
    fun p hp => by
      obtain ⟨x, hx⟩ := h.mem_range hp
      refine ⟨x, ?_⟩
      simp only [f, hx]
      exact Prod.ext rfl (linearIsometryEquivTuple.apply_symm_apply _)
  have hm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V p.1} := by
    have h1 : {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ V p.1} =
        f '' (r ⁻¹' {q | ‖q.2‖⁻¹ • q.2 ∈ V q.1}) := by
      refine Subset.antisymm (fun p hp => ?_) ?_
      · obtain ⟨x, rfl⟩ := hV p hp
        refine ⟨x, ?_, rfl⟩
        simpa [h.norm_eq_one x, h0] using hp
      · rintro _ ⟨x, hx, rfl⟩
        simpa [h.norm_eq_one x, h0] using hx
    exact h1 ▸ h.measurableEmbedding.measurableSet_image.2
      (h.isReading.isOpen.preimage h.continuous).measurableSet
  have h1 := (h.measurableEmbedding.ae_map_iff (p := P)).2 hP
  rw [h.map_volume, ae_withDensity_iff' (h.isReading.aemeasurable_density _ hm fun q hq => ?_),
    ae_restrict_iff' hm] at h1
  · filter_upwards [h1] with p hp hpV
    refine hp hpV (ENNReal.ofReal_pos.2 ?_).ne'
    rw [h.isReading.sqrt_det hpV]
    exact inv_pos.2 (h.isReading.det_pos hpV)
  · obtain ⟨x, rfl⟩ := hV q hq
    exact ⟨hq, h0 x ▸ h.norm_eq_one x⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The components of a one-form in the orthonormal frame determine its value. -/
theorem valueAt_eq_of_readPath (h : IsCobordism V G A₀ R F r) {x : X} (hx : (r x).2 ∈ V (r x).1)
    {u v : PairPath} (e : readPath R r u x = readPath R r v x) :
    valueAt u ((r x).1, linearIsometryEquivTuple (r x).2) =
      valueAt v ((r x).1, linearIsometryEquivTuple (r x).2) := by
  have h1 := eq_of_sum_smul_eq (h.isReading.det_pos hx).ne'
    (a := fun ν => component u ν (r x).1 (r x).2) (b := fun ν => component v ν (r x).1 (r x).2)
    fun μ => congrArg (fun q : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => q μ) e
  have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  simp only [valueAt, h2]
  exact Prod.ext (congrFun h1 0) (funext fun a => congrFun h1 a.succ)

omit [MeasurableSpace X] [BorelSpace X] in
/-- The components of a pair in the orthonormal frame determine its value. -/
theorem valueAt_eq_of_readValue (h : IsCobordism V G A₀ R F r) {x : X} (hx : (r x).2 ∈ V (r x).1)
    {u v : PairPath} (e : readValue R r u x = readValue R r v x) :
    valueAt u ((r x).1, linearIsometryEquivTuple (r x).2) =
      valueAt v ((r x).1, linearIsometryEquivTuple (r x).2) := by
  have h0 := (h.isReading.det_pos hx).ne'
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at h0
  simp only [h.isReading.apply_zero_succ _ hx, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero] at h0
  have h1 := eq_of_sum_smul_eq (right_ne_zero_of_mul h0) fun i => smul_right_injective _
    (left_ne_zero_of_mul h0) (congrArg (fun q : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => q i.succ) e)
  have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  simp only [valueAt, h2]
  exact Prod.ext (congrArg (fun q : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => q 0) e) h1

/-- The class of a section is determined by its values over the orbifold. -/
theorem toClass_eq [I.Boundaryless] (h : IsCobordism V G A₀ R F r) {ψ : PairPath}
    (hψ : ∀ t, ∀ x ∉ V t, (ψ t).1 x = 0 ∧ ∀ a, (ψ t).2 a x = 0) {u : SectionClass}
    (hu : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V p.1 → u p = 0)
    (e : ∀ᵐ x ∂T.volume, valueAt ψ ((r x).1, linearIsometryEquivTuple (r x).2) =
      valueAt (ofClass u) ((r x).1, linearIsometryEquivTuple (r x).2)) : toClass ψ = u := by
  have h1 : valueAt ψ =ᵐ[cylinderMeasure] u := by
    filter_upwards [hu, h.ae_of_ae (P := fun p => valueAt ψ p = valueAt (ofClass u) p) e]
      with p e1 e2
    by_cases hp : toQuaternion p.2 ∈ V p.1
    · exact (e2 hp).trans (congrArg u
        (Prod.ext rfl (linearIsometryEquivTuple.apply_symm_apply p.2)))
    · rw [e1 hp]
      exact Prod.ext (hψ _ _ hp).1 (funext (hψ _ _ hp).2)
  have h2 := u.aestronglyMeasurable.congr h1.symm
  rw [toClass, dif_pos h2]
  exact AEEqFun.ext ((AEEqFun.coeFn_mk _ h2).trans h1)

end FurtherProofs.Orbifold.IsCobordism
