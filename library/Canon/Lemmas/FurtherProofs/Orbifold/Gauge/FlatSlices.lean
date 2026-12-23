/-
Flat connections on the slices of cylinders over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.SliceGauge

/-!
# Flat slices

The cylinder over a flat bundle is flat, and a flat connection on a cylinder has flat slices.  So a
map from the cylinder over a bundle to a flat bundle gives flat connections on that bundle.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsTwistedAt.cylinder`,
  `FurtherProofs.Orbifold.MetricFrame.IsPositive.cylinder_refl`: cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_cylinder_eq_zero`: **flat cylinders**.
* `FurtherProofs.Orbifold.QuaternionBundle.isFlat_slice`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isFlat_slice`: **flat slices**.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Cylinders are twisted over the twisted points. -/
theorem MetricBundle.IsTwistedAt.cylinder {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {x : X}
    (h : F.IsTwistedAt x) (t : ℝ) : F.cylinder.IsTwistedAt (t, x) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, fun f hf => hv _ hf.slice⟩

/-- The cylinders over two metrics have the same orientation if the metrics have it. -/
theorem MetricFrame.IsPositive.cylinder_refl {T' : MetricFrame I X n}
    (h : T'.IsPositive T (.refl X)) : T'.cylinder.IsPositive T.cylinder (.refl (ℝ × X)) := by
  have h1 := h.prod (τ := .refl ℝ) contDiff_id.contDiffOn contDiff_id.contDiffOn fun t _ => by
    show 0 < deriv id t
    simp
  rwa [OpenPartialHomeomorph.refl_prod_refl] at h1

namespace QuaternionBundle

variable [I.Boundaryless] {F : QuaternionBundle T}

/-- The cylinder over a flat bundle is flat. -/
theorem curvature_cylinder_eq_zero (h : ∀ i j x, F.curvature 0 i j x = 0) (i j : Fin (n + 1))
    (p : ℝ × X) : F.cylinder.curvature 0 i j p = 0 := by
  have h0 := (MetricBundle.isSmooth_zero (F := F.cylinder.forms)).isDiffAt p
  have h1 (j : Fin n) : F.cylinder.curvature 0 0 j.succ p = 0 := by
    have h2 : F.deriv j (fun _ => 0) p.2 = 0 :=
      MetricBundle.deriv_eq_zero_of_notMem_tsupport j (by simp [tsupport])
    refine (curvature_cylinder_zero h0 j).trans ?_
    simp [h2, Ring.lie_def]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      have h2 := eq_neg_iff_add_eq_zero.1 (curvature_swap (F := F.cylinder) (A := 0) 0 0 p)
      rwa [← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h2
    | succ j => exact h1 j
  | succ i =>
    induction j using Fin.cases with
    | zero => rw [curvature_swap, h1, neg_zero]
    | succ j => exact (curvature_cylinder_succ h0 i j).trans (h i j p.2)

/-- The slices of a flat connection are flat. -/
theorem isFlat_slice {A : ℝ × X → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {t : ℝ}
    (hA : ∀ x, F.cylinder.forms.IsSmoothAt A (t, x)) (h0 : ∀ x i, (A (t, x) i).re = 0)
    (h : ∀ i j x, F.cylinder.curvature A i j (t, x) = 0) :
    F.IsFlat fun x => WithLp.toLp 2 fun i => A (t, x) i.succ :=
  ⟨⟨MetricBundle.isSmooth_iff.2 fun x => (F.isParallel_tailForm.isSmoothAt (hA x)).slice,
    fun x _ => h0 x _⟩, fun i j x => (curvature_cylinder_succ (hA x).isDiffAt i j).symm.trans
      (h _ _ x)⟩

/-- **A map from a cylinder to a flat bundle** gives flat connections on the slices. -/
theorem IsBundleMap.isFlat_slice {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [I'.Boundaryless] {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace I' Y]
    {T' : MetricFrame I' Y (n + 1)} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × X) Y}
    {U : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : ℝ × X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : ℝ × X → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (h : F.cylinder.IsBundleMap F' j U B b)
    (h0 : ∀ i j x, F'.curvature 0 i j x = 0) {t : ℝ} (ht : ∀ x, (t, x) ∈ j.source) :
    F.IsFlat fun x => WithLp.toLp 2 fun i => b (t, x) i.succ :=
  QuaternionBundle.isFlat_slice (fun x => h.isSmoothAt_shift (ht x)) (fun _ _ => h.re_eq_zero _ _)
    fun i j x => by simpa using h.curvature_eq_zero (ht x) isConnection_zero h0 i j

end QuaternionBundle

end FurtherProofs.Orbifold
