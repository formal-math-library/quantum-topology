/-
Maps of bundles over orbifolds after a change of the frames or of the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge

/-!
# Changes of a map of bundles over orbifolds

A map of bundles of quaternion algebras over orbifolds stays one if the frames of the second
orbifold, the identifications of the fibres over it or the reference connection are changed.  If the
frames, the fibres and the connections correspond, then it is an identification.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.regauge`: other frames and fibres.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.recentre`: another connection.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isIdentification`: identifications.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MeasureTheory
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
include h

/-- A map of bundles is an isomorphism of the bundles. -/
theorem isCovered : F'.toMetricBundle.IsCovered F.toMetricBundle j U := fun x hx => by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact ⟨e, W, he.toIsLift, he.isBundleMap.isCovered, fun hy hy' => (he.apply_eq hy hy').1⟩

/-- A part of a map of bundles. -/
theorem restrOpen {s : Set X'} (hs : IsOpen s) : F'.IsBundleMap F (j.restrOpen s hs) U B b where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx.1
    exact ⟨_, W, C, c, he.toIsLift.restrOpen hs hx.2, he.isBundleMap.restrOpen _,
      fun hy => he.apply_eq hy.1⟩
  map_mul := h.map_mul
  re_eq_zero := h.re_eq_zero

/-- **Other frames** of the second orbifold and other identifications of the fibres over it. -/
theorem regauge {S : X → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun x => S x i j) {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((R (proj y)).symm p))
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q) :
    F'.IsBundleMap (F.regauge hS hm R hR hmul) j (fun x => (U x).trans (R (j x)))
      (fun x => B x * (S (j x))ᵀ) b where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    refine ⟨e, _, _, c, he.toIsLift, he.isBundleMap.regauge _ _ hR fun y => hmul (proj y),
      fun {y} hy hy' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := he.apply_eq hy hy'
    simp only [h1, h2, h3, he.proj_apply hy, and_self]
  map_mul x p q := by simp [h.map_mul, hmul]
  re_eq_zero := h.re_eq_zero

/-- **Another reference connection.** -/
theorem recentre {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    F'.IsBundleMap (F.recentre hA.1) j U B fun x => b x + formMap (B x) (U x).symm (A (j x)) where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    refine ⟨e, W, C, _, he.toIsLift, he.isBundleMap.recentre (isConnection_comp_proj_iff.2 hA),
      fun {y} hy hy' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := he.apply_eq hy hy'
    simp only [Function.comp_apply, h1, h2, h3, he.proj_apply hy, and_self]
  map_mul := h.map_mul
  re_eq_zero x i := by
    have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [h.map_mul])
    rw [PiLp.add_apply, InstantonKnot.formMap_apply_eq, Quaternion.re_add, h.re_eq_zero, zero_add,
      InstantonKnot.re_apply_of_map_mul h1]
    exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA.2]

/-- **Identifications** are the maps for which the frames, the fibres and the connections
correspond. -/
theorem isIdentification (hU : ∀ x ∈ j.source, U x = .refl ℝ ℍ[ℝ] ∧ B x = 1 ∧ b x = 0) :
    F'.toMetricBundle.IsIdentification F.toMetricBundle j := fun x hx => by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 {y : Cover I' X'} (hy : y ∈ e.source) (hy' : y ∈ insert (lift x) regular) :
      W y = .refl ℝ ℍ[ℝ] ∧ C y = 1 ∧ c y = 0 := by
    obtain ⟨h1, h2, h3⟩ := he.apply_eq hy hy'
    rw [h1, h2, h3]
    exact hU _ (he.proj_mem_source hy)
  refine ⟨e, ⟨he.toIsLift, fun i {y} hy hy' => ?_⟩,
    (he.isBundleMap.restrOpen isOpen_regular).isIdentification fun y hy => h1 hy.1 (.inr hy.2), ?_⟩
  · refine (he.isBundleMap.mfderiv_frame i hy).trans ?_
    simp [(h1 hy hy').2.1, Matrix.one_apply]
  · refine ⟨F'.cover.readMap F.cover e W (T.cover.index (lift (j x))) (T'.cover.index (lift x)),
      ?_, ?_⟩
    · filter_upwards [e.open_source.mem_nhds he.lift_mem_source, he.tendsto_lift.eventually
        ((T.cover.isOpen_source _).mem_nhds (T.cover.mem_source_index _)),
        (T'.cover.isOpen_source _).mem_nhds (T'.cover.mem_source_index _)] with y hy hk hl
        using he.isBundleMap.isCovered _ _ y hy hk hl
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (e.open_source.mem_nhds he.lift_mem_source)] with y hy hye
      rw [InstantonKnot.MetricBundle.readMap, (h1 hye hy).1]
      rfl

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
