/-
Smooth sections of the Verlinde bundles through every vector.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Clauses
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothAlongPaths

/-!
# Smooth sections of the Verlinde bundles

When the Verlinde bundles of a prequantised moduli space are projectively flat, every holomorphic
section at a point of Teichmüller space is the value of a smooth section of the Verlinde bundle: a
flat section of the projectivised bundle, read in global coordinates of Teichmüller space.

## Main result

* `FurtherProofs.HitchinFlatness.exists_isSmoothVerlindeSection`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherProofs.HitchinFlatness

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **A smooth section of the Verlinde bundle through every vector.** -/
theorem exists_isSmoothVerlindeSection (hQ : HasFlatVerlindeBundles Q) (k : ℕ+)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.verlindeFibre k h hh) : ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s := by
  rcases eq_or_ne s 0 with rfl | hne
  · exact ⟨fun _ => 0, ⟨fun _ _ => zero_mem _, fun _ _ _ => rfl, fun _ _ => contMDiff_const⟩, rfl⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨u, hu, -⟩ := hQ.exists_isProjectivelyFlat k
  obtain ⟨T, hT, rfl, hTs⟩ := hQ.hasSmoothFlatSections hu h hh s hs hne
  obtain ⟨a, ha⟩ := hT.2.1 _ _ (C.isTeichmullerPoint_lift _) hh (C.same_lift_coord h hh)
  have hmem : ∀ h' (hh' : IsTeichmullerPoint h'), T (C.lift (C.coord h')) ∈
      Q.verlindeFibre k h' hh' := fun h' hh' => by
    rw [← verlindeFibre_congr (C.isTeichmullerPoint_lift _) hh' fun m =>
      complexStructure_congr Q (C.same_lift_coord h' hh') m]
    exact (hT.1 _ _).1
  refine ⟨fun h' => a • T (C.lift (C.coord h')), ⟨fun h' hh' =>
    Submodule.smul_mem _ a (hmem h' hh'), fun h' h'' e => ?_, fun Γ hΓ => ?_⟩, ha.symm⟩
  · exact congrArg (fun y => a • T (C.lift y)) (C.coord_congr h' h'' e).symm
  · have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : (ℝ × ℝ) × IrrTotal Q => T (C.lift (C.coord (Γ q.1.1 q.1.2))) q.2 :=
      contMDiff_of_smooth_paths fun z hz => hTs
        (fun t => C.lift (C.coord (Γ (z t).1 (z t).2))) ⟨fun _ => C.isTeichmullerPoint_lift _,
          fun x i j => (C.contDiff_lift x i j).comp (C.contDiff_coord
            (fun t => (hΓ.1 (z t).1).1 (z t).2) fun x i j => (hΓ.2.2 x i j).comp hz)⟩
    exact (ContinuousLinearMap.mul ℝ ℂ a).contMDiff.comp h1

end FurtherProofs.HitchinFlatness
