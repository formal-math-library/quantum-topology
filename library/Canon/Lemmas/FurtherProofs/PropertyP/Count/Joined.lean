/-
Families of insertions which join two families.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.CommonBase
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Segment

/-!
# Joined insertions

Two families of insertions are the ends of a family with a parameter, if the functions of the points
are joined by a homotopy.  The paths are continued to common base points.

## Main result

* `FurtherProofs.PropertyP.Insertions.exists_isFamily_of_homotopy`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Insertions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ) {P P' Q : Perturbation (I := I) e q}
  {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {C : Insertions e G ι κ ℂ}
  {C' : Insertions e G ι κ' ℂ}

/-- Insertions with larger regions and other domains. -/
theorem IsAdmissible.withRegion (hC : C.IsAdmissible P)
    (hw : ∀ i k, tsupport (C.weight i k) ⊆ C.region i) {R V : ι → Set M} (hR : ∀ i, IsOpen (R i))
    (hCR : ∀ i, C.region i ⊆ R i) (hRQ : ∀ i, Disjoint (R i) Q.support) (hV : ∀ i, IsOpen (V i))
    (hVR : ∀ i, V i ⊆ R i) (h0 : ∀ i x, C.place i x = 0 → (x ∈ V i ↔ x ∈ C.domain i)) :
    ({ C with region := R, domain := V } : Insertions e G ι κ ℂ).IsAdmissible Q ∧
      C.IsSimilar he { C with region := R, domain := V } q :=
  ⟨{ isOpen_region := hR
     isOpen_domain := hV
     domain_subset := hVR
     disjoint_support := hRQ
     isTransportWeight := hC.isTransportWeight
     point_mem := fun i k _ _ hk s hs => hCR i (hC.point_mem i k (hw i k hk) hk s hs)
     contMDiff_place := hC.contMDiff_place },
    isSimilar_of_eq (u := fun _ _ => 1) (fun i x => and_congr_left (h0 i x))
      (fun _ _ _ _ _ => ⟨.rfl, fun _ => rfl⟩)
      (fun _ _ _ _ => ⟨mdifferentiableAt_const, one_ne_zero,
        .of_eq (funext fun _ => (one_mul _).symm)⟩) fun i =>
          (hC.contMDiff_place i).mdifferentiable (by simp)⟩

section Homotopy

variable [SigmaCompactSpace M] [LocallyConnectedSpace M] [Countable G] (ht : IsTwist e q)
  (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P')
  (hGC : ∀ i (g : G), ∀ x ∈ C.region i, g • x ∈ C.region i)
  (hGC' : ∀ i (g : G), ∀ x ∈ C'.region i, g • x ∈ C'.region i)
  (hw : ∀ i k, tsupport (C.weight i k) ⊆ C.region i)
  (hw' : ∀ i k, tsupport (C'.weight i k) ⊆ C'.region i) {O : ι → Set M} (hO : ∀ i, IsOpen (O i))
  (hOc : ∀ i, IsConnected (O i)) (hGO : ∀ i (g : G), ∀ x ∈ O i, g • x ∈ O i)
  (hP : ∀ i, Disjoint (C.region i ∪ C'.region i ∪ O i) P.support)
  (hP' : ∀ i, Disjoint (C.region i ∪ C'.region i ∪ O i) P'.support)
  (hz : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ O i)
  (hz' : ∀ i, ∀ x ∈ C'.domain i, C'.place i x = 0 → x ∈ O i)
include ht hC hC' hGC hGC' hw hw' hO hOc hGO hP hP' hz hz'

/-- **Families which join two families of insertions.** -/
theorem exists_isFamily_of_homotopy {V : ι → Set M} (hV : ∀ i, IsOpen (V i))
    (hVR : ∀ i, V i ⊆ C.region i ∪ C'.region i ∪ O i) {φ : ℝ → ι → M → ℂ}
    (hφ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun y : ℝ × M => φ y.1 i y.2)
    (hφ0 : ∀ i, EqOn (φ 0 i) (C.place i) (V i))
    (h0 : ∀ i x, C.place i x = 0 → (x ∈ V i ↔ x ∈ C.domain i)) {u : ι → M → ℂ}
    (hφ1 : ∀ i x, x ∈ V i ∧ φ 1 i x = 0 ↔ x ∈ C'.domain i ∧ C'.place i x = 0)
    (hu : ∀ i, ∀ x ∈ C'.domain i, C'.place i x = 0 → MDifferentiableAt I 𝓘(ℝ, ℂ) (u i) x ∧
      u i x ≠ 0 ∧ φ 1 i =ᶠ[𝓝 x] fun y => u i y * C'.place i y) :
    ∃ (J : Insertions e G ι (κ ⊕ κ') ℂ) (F : ι → κ ⊕ κ' → Set M) (W : ℝ → ι → κ ⊕ κ' → M → ℝ),
      (∀ i, J.base i ∈ O i ∧ J.region i = C.region i ∪ C'.region i ∪ O i) ∧ J.domain = V ∧
      (∀ n : ℕ, J.IsFamily n F W φ) ∧
      ((J.vary (W 0) (φ 0)).IsAdmissible P ∧ C.IsSimilar he (J.vary (W 0) (φ 0)) q) ∧
      (J.vary (W 1) (φ 1)).IsAdmissible P' ∧ C'.IsSimilar he (J.vary (W 1) (φ 1)) q := by
  choose b hb using fun i => (hOc i).nonempty
  obtain ⟨γ, w, hγ, hC₁, hs₁⟩ := hC.exists_isSimilar_base he ht hGC hw hO
    (fun i => (hOc i).isPreconnected) hGO (fun i => (hP i).mono_left subset_union_right) hb hz
  obtain ⟨γ', w', hγ', hC₁', hs₁'⟩ := hC'.exists_isSimilar_base he ht hGC' hw' hO
    (fun i => (hOc i).isPreconnected) hGO (fun i => (hP' i).mono_left subset_union_right) hb hz'
  have hR : ∀ i, IsOpen (C.region i ∪ C'.region i ∪ O i) := fun i =>
    ((hC.isOpen_region i).union (hC'.isOpen_region i)).union (hO i)
  obtain ⟨hC₂, hs₂⟩ := hC₁.withRegion he
    (fun i k => (hγ i k).trans ((hw i k).trans subset_union_left)) hR
    (fun i => union_subset_union_left _ subset_union_left) hP hV hVR h0
  have hw₁' : ∀ i k, tsupport (w' i k) ⊆ C'.region i ∪ O i := fun i k =>
    (hγ' i k).trans ((hw' i k).trans subset_union_left)
  have hR' : ∀ i, C'.region i ∪ O i ⊆ C.region i ∪ C'.region i ∪ O i := fun i =>
    union_subset_union_left _ subset_union_right
  have hφt : ∀ t i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (φ t i) := fun t i =>
    (hφ i).comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨_, _, _, fun i => ⟨hb i, rfl⟩, rfl, fun n => isFamily_segment hC₂ hC₁' hR' hw₁' fun i =>
    (hφ i).of_le (mod_cast le_top), ⟨isAdmissible_segment hC₂ hC₁' hR' hw₁' hP 0 (hφt 0),
      (hs₁.trans hs₂ fun i => union_subset_union_left _ subset_union_left).trans
        (isSimilar_segment_zero he hC₂ hφ0) fun i => subset_rfl⟩,
      isAdmissible_segment hC₂ hC₁' hR' hw₁' hP' 1 (hφt 1),
      hs₁'.trans (isSimilar_segment_one (C := ⟨b, γ, _, V, w, C.place⟩) he hC₁' hφ1 hu) hR'⟩

end Homotopy

end FurtherProofs.PropertyP.Insertions
