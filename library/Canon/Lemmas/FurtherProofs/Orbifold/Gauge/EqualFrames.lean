/-
Frames over one orbifold which are equal off an open set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap

/-!
# Frames over one orbifold which are equal off an open set

Two frames over one orbifold are identified by the identity if they are so over an open set and are
equal off it.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isIdentification_frame`: maps of bundles
  which carry frames to frames.
* `FurtherProofs.Orbifold.MetricFrame.isIdentification_refl`
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y] {n : ℕ} {T T' : MetricFrame I X n}
  {S : MetricFrame J Y n} {O : Set X} {hO : IsOpen O}

/-- **Maps of bundles whose matrices are one** carry frames to frames. -/
theorem QuaternionBundle.IsBundleMap.isIdentification_frame {F : QuaternionBundle T}
    {F' : QuaternionBundle S} {j : OpenPartialHomeomorph Y X} {U : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : Y → Matrix (Fin n) (Fin n) ℝ} {b : Y → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U B b) (hB : ∀ y ∈ j.source, B y = 1) : S.IsIdentification T j :=
  fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    refine ⟨e, he.toIsLift, fun i {y} hy hy' => (he.isBundleMap.mfderiv_frame i hy).trans ?_⟩
    rw [(he.apply_eq hy hy').2.1, hB _ (he.proj_mem_source hy)]
    simp [Matrix.one_apply]

/-- **Frames over one orbifold** which are identified over an open set and are equal off it. -/
theorem MetricFrame.isIdentification_refl (h : T'.IsIdentification T (.ofSet O hO))
    (h' : ∀ i z, proj z ∉ O → T'.cover.frame i z = T.cover.frame i z) :
    T'.IsIdentification T (.refl X) := fun x _ => by
  by_cases hx : x ∈ O
  · obtain ⟨e, he⟩ := h x hx
    exact ⟨e, he.toIsLift.congr fun y _ => ⟨mem_univ _, rfl⟩, he.mfderiv_frame⟩
  refine ⟨_, isLift_refl x, fun i {z} _ hz => ?_⟩
  show mfderiv I I id z (T'.cover.frame i z) = T.cover.frame i z
  by_cases hzO : proj z ∈ O
  swap
  · rw [mfderiv_id, h' i z hzO]
    rfl
  have hr : z ∈ regular := hz.resolve_left fun h => hx (by rwa [h, proj_lift] at hzO)
  obtain ⟨e, he⟩ := h _ hzO
  have h1 := (isLift_refl (I := I) x).derivMatrix_eq T' T (mem_univ z) hr
    (he.toIsLift.congr fun y _ => ⟨mem_univ _, rfl⟩)
  have h2 : T'.cover.derivMatrix T.cover e (lift (proj z)) = 1 :=
    T.cover.eq_of_sum_smul_frame_eq (x := e (lift (proj z))) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
        ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans
          (by simp [Matrix.one_apply]))
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover id z i).trans ?_
  rw [show T'.cover.derivMatrix T.cover id z = 1 from h1.trans h2]
  simp [Matrix.one_apply]

end FurtherProofs.Orbifold
