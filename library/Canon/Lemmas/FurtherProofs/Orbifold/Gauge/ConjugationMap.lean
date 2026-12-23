/-
Automorphisms of bundles over orbifolds which are conjugations by smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Conjugations by smooth sections

Let automorphisms of the fibres of a bundle of quaternion algebras over an orbifold be given.  If
near each point they are the conjugations by a smooth section without zeros, then they are an
automorphism of the bundle.  Likewise isomorphisms of the fibres of two bundles are an isomorphism
of the bundles if near each point they are one up to such conjugations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_conj`: the automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_trans_conj`: the isomorphism.
-/

open scoped Manifold Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Conjugations by a section which is smooth near a point are an automorphism near it. -/
private theorem exists_isCoveredLift_of_conj {v : X → ℍ[ℝ]} {x : X} (h : ∀ᶠ y in 𝓝 x,
    F.IsSmoothAt v y ∧ v y ≠ 0 ∧ ∀ q, U y q = v y * q * (v y)⁻¹) :
    ∃ (s : Set (Cover I X)) (hs : IsOpen s) (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      F.toMetricBundle.IsCoveredLift F.toMetricBundle (.refl X) U x (.ofSet s hs) W := by
  obtain ⟨s, h, hs, hx⟩ := eventually_nhds_iff.1 h
  refine ⟨proj ⁻¹' s, hs.preimage continuous_proj, fun z => U (proj z),
    { isLift_ofSet hs hx with
      proj_mem_source := fun _ => trivial
      isCovered := InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => ?_
      apply_eq := fun _ _ => rfl }⟩
  have h1 : F.onCover.IsSmoothAt (v ∘ proj) y := MetricBundle.isSmoothAt_proj.1 (h _ hy).1
  have h2 := InstantonKnot.QuaternionBundle.isSmoothAt_inv h1 (h _ hy).2.1
  have h3 := InstantonKnot.QuaternionBundle.isSmoothAt_mul h2 hφ
  refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul h3 h1).congr_of_eventuallyEq ?_
  filter_upwards [(hs.preimage continuous_proj).mem_nhds hy] with z hz
  refine (U (proj z)).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, (h _ hz).2.2]
  simp [mul_assoc, (h _ hz).2.1]

/-- **Automorphisms of the fibres which are conjugations** by smooth sections near each point are an
automorphism of the bundle. -/
theorem exists_isBundleMap_of_conj (h : ∀ x, ∃ v : X → ℍ[ℝ], ∀ᶠ y in 𝓝 x,
    F.IsSmoothAt v y ∧ v y ≠ 0 ∧ ∀ q, U y q = v y * q * (v y)⁻¹) :
    ∃ b, F.IsBundleMap F (.refl X) U (fun _ => 1) b := by
  refine exists_isBundleMap_one (fun x p q => ?_) fun x =>
    exists_isCoveredLift_of_conj (h x).choose_spec
  obtain ⟨v, hv⟩ := h x
  obtain ⟨-, h0, h1⟩ := hv.self_of_nhds
  simp [h1, mul_assoc, h0]

/-- **Isomorphisms of the fibres** are an isomorphism of the bundles if near each point they are one
followed by conjugations by a smooth section. -/
theorem exists_isBundleMap_of_trans_conj {T' : MetricFrame I X n} {F' : QuaternionBundle T'}
    (hT : T'.IsPositive T (.refl X)) {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : ∀ x, ∃ (O : Set X) (hO : IsOpen O) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : X → ℍ[ℝ]), x ∈ O ∧
        F'.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b ∧
          ∀ᶠ y in 𝓝 x, F.IsSmoothAt v y ∧ v y ≠ 0 ∧ ∀ q, R y q = v y * U y q * (v y)⁻¹) :
    ∃ b, F'.IsBundleMap F (.refl X) R (fun _ => 1) b := by
  refine exists_isBundleMap_of_derivMatrix hT (fun x p q => ?_) fun x _ => ?_
  all_goals obtain ⟨O, hO, U, b, v, hx, hU, hv⟩ := h x
  · obtain ⟨-, h0, h1⟩ := hv.self_of_nhds
    simp [h1, hU.map_mul, mul_assoc, h0]
  · obtain ⟨e, W, C, c, he⟩ := hU.exists_lift hx
    obtain ⟨s, hs, W', h1⟩ := exists_isCoveredLift_of_conj (F := F) (x := x)
      (U := fun y => (U y).symm.trans (R y)) (hv.mono fun y hy =>
        ⟨hy.1, hy.2.1, fun q => by simp [hy.2.2]⟩)
    have h2 : F'.toMetricBundle.IsCoveredLift F.toMetricBundle (.ofSet O hO) U x e W :=
      ⟨he.toIsLift, he.isBundleMap.isCovered, fun hy hy' => (he.apply_eq hy hy').1⟩
    exact ⟨_, _, (h2.trans h1).congr fun y hy => ⟨mem_univ _, rfl,
      LinearIsometryEquiv.ext fun q => by simp⟩, he.derivMatrix_eq⟩

end FurtherProofs.Orbifold.QuaternionBundle
