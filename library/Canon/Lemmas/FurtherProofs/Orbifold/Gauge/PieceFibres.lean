/-
The fibres of a bundle over a piece of an orbifold, chosen as those of another bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap

/-!
# The fibres of another bundle

The identifications of the fibres of a bundle with one space are chosen without continuity.  So over
a piece of the orbifold where the bundle is isomorphic to another one they may be those of the other
bundle.

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_regauge`: the isomorphism becomes the
  identity.
-/

open scoped Manifold Quaternion MeasureTheory
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The fibres of another bundle.**  After a change of the fibres of `F` an isomorphism over `j`
is the identity.  Nothing changes over `D`, where it is the identity already. -/
theorem exists_isCovered_regauge (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j U) {D : Set X} (hD : IsOpen D)
    (h : F'.toMetricBundle.IsCovered F.toMetricBundle (j.trans (.ofSet D hD)) fun _ => .refl ℝ ℍ[ℝ])
    (hUD : ∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source → j (proj z) ∈ D →
      U (proj z) = .refl ℝ ℍ[ℝ]) :
    ∃ (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hR : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
        F.cover.turn k y ((R (proj y)).symm p))
      (hRm : ∀ x p q, R x (p * q) = R x p * R x q),
      F'.toMetricBundle.IsCovered (F.regauge (S := fun _ => 1) (fun _ => one_mem _)
        (fun _ _ => measurable_const) R hR hRm).toMetricBundle j (fun _ => .refl ℝ ℍ[ℝ]) ∧
      (∀ z : Cover I' X', z ∈ regular → proj z ∈ j.source →
        R (j (proj z)) = (U (proj z)).symm) ∧ ∀ x ∈ D, R x = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨R₀, hm, hc, hr, h0⟩ := hU.exists_measurable_fibres
  set R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := D.piecewise (fun _ => .refl ℝ ℍ[ℝ]) R₀ with hRdef
  have hRD {x : X} (hx : x ∈ D) : R x = .refl ℝ ℍ[ℝ] := piecewise_eq_of_mem _ _ _ hx
  have hR0 {x : X} (hx : x ∉ D) : R x = R₀ x := piecewise_eq_of_notMem _ _ _ hx
  have hRU (z : Cover I' X') (hz : z ∈ regular) (hx : proj z ∈ j.source) :
      R (j (proj z)) = U (proj z) := by
    by_cases h1 : j (proj z) ∈ D
    · rw [hRD h1, hUD z hz hx h1]
    · rw [hR0 h1, hr z hz hx]
  have hRc : F'.toMetricBundle.IsCovered F.toMetricBundle j (R ∘ j) := fun x hx => by
    by_cases h1 : j x ∈ D
    · obtain ⟨e, W, he⟩ := h x ⟨hx, h1⟩
      refine ⟨e, W, he.toIsLift.congr fun z hz => ⟨(he.proj_mem_source hz).1, rfl⟩, he.isCovered,
        fun {z} hz hz' => ?_⟩
      rw [he.apply_eq hz hz']
      exact (hRD (he.proj_mem_source hz).2).symm
    · obtain ⟨e, W, he⟩ := hc x hx
      refine ⟨e, W, he.toIsLift, he.isCovered, fun {z} hz hz' => ?_⟩
      obtain rfl | hz' := hz'
      · rw [he.apply_eq hz (mem_insert _ _), proj_lift, Function.comp_apply, Function.comp_apply,
          hR0 h1]
      · rw [he.apply_eq hz (.inr hz'), Function.comp_apply, Function.comp_apply,
          hr z hz' (he.proj_mem_source hz), hRU z hz' (he.proj_mem_source hz)]
  have hRmul (y : X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q := by
    by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
      obtain ⟨e, W, he⟩ := hRc x hx
      have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
      rw [proj_lift] at h2
      rw [← Function.comp_apply (f := R) (g := j), ← h2]
      refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
      rw [Function.comp_apply, hRU z hr (he.proj_mem_source hz), hmul]
    · by_cases h1 : y ∈ D
      · rw [hRD h1]; rfl
      · rw [hR0 h1, h0 y hy]; rfl
  have hRm (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    have h1 : Measurable fun y => R y p := by
      rw [show (fun y => R y p) = _ from funext fun y =>
        apply_piecewise D _ _ fun _ (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) => U p]
      exact Measurable.piecewise hD.measurableSet measurable_const (hm p)
    exact (F.cover.stronglyMeasurable_turn k
      (h1.comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hRs (y : X) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hRmul])
  have hc' := hRc.regauge (S := fun _ => 1) (R := fun y => (R y).symm) (fun _ => one_mem _)
    (fun _ _ => measurable_const) hRm
  refine ⟨fun y => (R y).symm, hRm, hRs,
    hc'.congr fun x _ => (LinearIsometryEquiv.self_trans_symm _).symm,
    fun z hz hx => congrArg LinearIsometryEquiv.symm (hRU z hz hx), fun x hx => ?_⟩
  change (R x).symm = _
  rw [hRD hx]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle
