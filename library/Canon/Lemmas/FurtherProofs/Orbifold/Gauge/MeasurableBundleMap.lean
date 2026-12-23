/-
Maps of bundles over orbifolds, chosen measurably.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap

/-!
# Measurable maps of bundles

An isometric map of bundles over orbifolds may be changed at the singular points such that the
rotations of the frames and the isomorphisms of the fibres are measurable.  Nothing changes where
the map is the identity of the frames, of the fibres and of the connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_measurable`
-/

open scoped Quaternion MeasureTheory
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Measurable maps of bundles.** -/
theorem exists_measurable (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) {D : Set X}
    (hD : IsOpen D)
    (h1 : ∀ x ∈ j.source, j x ∈ D → U x = .refl ℝ ℍ[ℝ] ∧ B x = 1 ∧ b x = 0) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ) (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b' : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      (∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ i l, Measurable[borel X] fun y => S y i l) ∧
      (∀ p, @Measurable X ℍ[ℝ] (borel X) (borel ℍ[ℝ]) fun y => R y p) ∧
      (∀ y p q, R y (p * q) = R y p * R y q) ∧ F'.IsBundleMap F j (R ∘ j) (S ∘ j) b' ∧
      (∀ x ∈ j.source, lift x ∈ (regular : Set (Cover I' X')) → R (j x) = U x) ∧
      (∀ y ∈ D, S y = 1 ∧ R y = .refl ℝ ℍ[ℝ]) ∧ ∀ x ∈ j.source, j x ∈ D → b' x = 0 := by
  classical
  obtain ⟨S, R, ⟨hS, hSm⟩, hRm, hlift, hRU, h2⟩ := h.isCovered.exists_measurable (h.isIsometry hB)
  have hR {z : Cover I' X'} (hz : z ∈ regular) (hx : proj z ∈ j.source) :
      D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R (j (proj z)) = U (proj z) := by
    by_cases h3 : j (proj z) ∈ D
    · rw [piecewise_eq_of_mem _ _ _ h3, (h1 _ hx h3).1]
    · rw [piecewise_eq_of_notMem _ _ _ h3, hRU z hz hx]
  have hmul (y : X) (p q : ℍ[ℝ]) : D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R y (p * q) =
      D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R y p * D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R y q := by
    by_cases h3 : y ∈ D
    · rw [piecewise_eq_of_mem _ _ _ h3]
      rfl
    rw [piecewise_eq_of_notMem _ _ _ h3]
    by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
      obtain ⟨e, W, he, -⟩ := hlift x hx
      have h4 := he.apply_eq he.lift_mem_source (mem_insert _ _)
      rw [proj_lift] at h4
      rw [← Function.comp_apply (f := R) (g := j), ← h4]
      refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
      rw [Function.comp_apply, hRU z hr (he.proj_mem_source hz), h.map_mul]
    · rw [(h2 y hy).2]
      rfl
  obtain ⟨b', hb'⟩ := exists_isBundleMap_of_derivMatrix (F := F) (F' := F')
    (U := D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R ∘ j) (B := D.piecewise (fun _ => 1) S ∘ j)
    (h.isIsometry hB).isPositive (fun x => hmul (j x)) fun x hx => by
      by_cases h3 : j x ∈ D
      · obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
        refine ⟨e, W, ⟨he.toIsLift, he.isBundleMap.isCovered, fun {z} hz hz' => ?_⟩, ?_⟩
        · rw [(he.apply_eq hz hz').1]
          obtain rfl | hr := hz'
          · rw [proj_lift, Function.comp_apply, piecewise_eq_of_mem _ _ _ h3, (h1 x hx h3).1]
          · exact (hR hr (he.proj_mem_source hz)).symm
        · rw [he.derivMatrix_eq, (h1 x hx h3).2.1, Function.comp_apply,
            piecewise_eq_of_mem _ _ _ h3]
      · obtain ⟨e, W, he, h4⟩ := hlift x hx
        refine ⟨e, W, ⟨he.toIsLift, he.isCovered, fun {z} hz hz' => ?_⟩, ?_⟩
        · obtain rfl | hr := hz'
          · rw [he.apply_eq hz (mem_insert _ _), proj_lift, Function.comp_apply,
              Function.comp_apply, piecewise_eq_of_notMem _ _ _ h3]
          · exact (he.apply_eq hz (.inr hr)).trans
              ((hRU z hr (he.proj_mem_source hz)).trans (hR hr (he.proj_mem_source hz)).symm)
        · rw [h4, Function.comp_apply, piecewise_eq_of_notMem _ _ _ h3]
  have h3 (x : X') (hx : x ∈ j.source) (hr : lift x ∈ (regular : Set (Cover I' X'))) :
      D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R (j x) = U x := by
    have h4 := hR hr
    rw [proj_lift] at h4
    exact h4 hx
  borelize X ℍ[ℝ]
  refine ⟨D.piecewise (fun _ => 1) S, D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R, b', fun y => ?_,
    fun i l => ?_, fun p => ?_, hmul, hb', h3, fun y hy => ⟨piecewise_eq_of_mem _ _ _ hy,
      piecewise_eq_of_mem _ _ _ hy⟩, fun x hx hxD => ?_⟩
  · by_cases h4 : y ∈ D
    · rw [piecewise_eq_of_mem _ _ _ h4]
      exact one_mem _
    · rw [piecewise_eq_of_notMem _ _ _ h4]
      exact hS y
  · rw [show (fun y => D.piecewise (fun _ => 1) S y i l) = _ from funext fun y =>
      apply_piecewise D _ _ fun _ (B : Matrix (Fin n) (Fin n) ℝ) => B i l]
    exact Measurable.piecewise hD.measurableSet measurable_const (hSm i l)
  · rw [show (fun y => D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R y p) = _ from funext fun y =>
      apply_piecewise D _ _ fun _ (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) => U p]
    exact Measurable.piecewise hD.measurableSet measurable_const (hRm p)
  · refine hb'.shift_eq_zero hx ?_
    filter_upwards [(j.isOpen_inter_preimage hD).mem_nhds ⟨hx, hxD⟩] with y hy hr
    rw [(hb'.eq_of_regular hy.1 h hr h3).2, (h1 y hy.1 hy.2).2.2]

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
