/-
The sign of the reflections in the lines of a projective plane, on manifolds which contain the
points near the line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.CommonSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.PlaneSign

/-!
# Reflections in embedded lines

A four-manifold contains a neighbourhood of a line of the projective plane, and its bundle is the
odd one there.  The reflection in the line is a symmetry of the manifold.  The metric and the
connection near the line extend to the plane, where the reflection reverses orientations.  So it
reverses them on the manifold as well.

## Main result

* `FurtherProofs.InstantonKnot.Circuit.hasSign_reflection`: **the sign of the reflection**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {e : OpenPartialHomeomorph ProjectivePlane M}
  {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {r : Equiv.Perm M} {R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M} {i : Fin 3} {b : ℝ}

/-- **The sign of the reflection** in a line of the projective plane, on a four-manifold which
contains the points near the line. -/
theorem hasSign_reflection (he : latitudeFrame.IsPositive T e)
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hc : latitudeBundle.IsCovered F.toMetricBundle e V)
    (hb : {p | b * share i p ≤ 1 / 5} ⊆ e.source) (hCe : C ⊆ e.target)
    (h : F.IsSymmetry (fun _ : Λ => r) (fun _ => R) C) (hC : IsCompact C)
    (hr : ∀ p ∈ e.source,
      let u (t : ℝ) : Circle := phase 1 (b * t)
      r (e p) = e (planeEquiv i u p) ∧ ∀ v, R (e p) (V p v) =
        V (planeEquiv i u p) (planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector i u p v)) (l : Λ) :
    (h.isEquivalence l hC).HasSign (-1) := by
  borelize ProjectivePlane
  have hC' : IsCompact (e.symm '' C) :=
    hC.image_of_continuousOn (e.continuousOn_symm.mono hCe)
  obtain ⟨T₁, F₁, U₁, s, hs, -, -, ⟨hT, hU, hm, hU₁⟩, hCs, -, hj, -⟩ :=
    QuaternionBundle.exists_extension (F := latitudeBundle) (F' := F) (j := e.symm)
      (U := fun x => (V (e.symm x)).symm) he.symm
        (fun x p q => (V (e.symm x)).injective (by simp [hV]))
          (MetricBundle.IsCovered.symm hc he.contMDiffOn_symm) hC'.isClosed
            (image_subset_iff.2 fun x hx => e.map_target (hCe hx))
  set u : ℝ → Circle := fun t => phase 1 (b * t)
  have h0 : (u 0 : ℂ) = -1 := phase_of_le 1 (by norm_num)
  -- off the points near the line nothing moves
  have h1 {p : ProjectivePlane} (hp : ¬b * share i p ≤ 1 / 5) : planeEquiv i u p = p ∧
      planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector i u p = .refl ℝ ℍ[ℝ] := by
    have h2 : u (share i p) = 1 := phase_one (not_le.1 hp).le
    exact ⟨planeTurn_eq_self (share_ne_zero_iff.1 fun h => by norm_num [h] at hp) h2,
      planeLift_eq_refl projectsOnto_latitudeVector h0 h2⟩
  have h2 {p : ProjectivePlane} (hp : p ∈ e.source) : planeEquiv i u p ∈ e.source := by
    by_cases h : b * share i p ≤ 1 / 5
    · exact hb ((congrArg (b * · ≤ 1 / 5) (share_planeTurn i u p)).mpr h)
    · rwa [(h1 h).1]
  have h3 {x : M} (hx : x ∈ C) : x ∈ (e.symm.restrOpen s hs).source := by
    have h4 := (e.symm.restrOpen s hs).map_target (hCs (mem_image_of_mem _ hx))
    have h5 : (e.symm.restrOpen s hs).symm (e.symm x) = x := e.right_inv (hCe hx)
    rwa [h5] at h4
  have h4 {x : M} (hx : x ∈ C) : r x ∈ C := by
    by_contra h5
    exact h5 (by rwa [r.injective (h.apply_eq l h5)])
  refine (isReversing_plane hT.symm hm hU i b).hasSign _ (fun x hx => h.apply_eq l hx) hj
    (fun x hx => h3 hx) (fun x hx => ?_) fun p hp => ?_
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = x :=
      ⟨e.symm x, e.map_target (hCe hx), e.right_inv (hCe hx)⟩
    have h5 := hU₁ _ (h3 hx)
    have h6 := hU₁ _ (h3 (h4 hx))
    rw [(hr p hp).1] at h6
    rw [e.left_inv hp] at h5
    rw [e.left_inv (h2 hp)] at h6
    have h7 : (e.symm.restrOpen s hs) (e p) = p := e.left_inv hp
    rw [h7]
    refine ⟨(e.left_inv (h2 hp)).symm.trans (congrArg e.symm (hr p hp).1.symm), ?_⟩
    refine LinearIsometryEquiv.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (V p).surjective v
    have h8 := planeLift_apply_apply U₁ latitudeVector i u p v
    rw [h5, h6] at h8
    exact h8.trans ((hr p hp).2 v).symm
  · have h5 : planeEquiv i u p = p ∧
        planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector i u p = .refl ℝ ℍ[ℝ] := by
      by_cases hpb : b * share i p ≤ 1 / 5
      · have h6 : e p ∉ C := fun h => hp ⟨e p, h, e.left_inv (hb hpb)⟩
        have h7 := hr p (hb hpb)
        have h8 : planeEquiv i u p = p :=
          e.injOn (h2 (hb hpb)) (hb hpb) (h7.1.symm.trans (h.apply_eq l h6))
        refine ⟨h8, LinearIsometryEquiv.ext fun v => (V p).injective ?_⟩
        have h9 := h7.2 v
        rw [h8, h.lift_eq l h6] at h9
        exact h9.symm
      · exact h1 hpb
    refine ⟨h5.1, LinearIsometryEquiv.ext fun v => ?_⟩
    obtain ⟨v, rfl⟩ := (U₁ p).surjective v
    refine (planeLift_apply_apply U₁ latitudeVector i u p v).trans ?_
    rw [h5.1, h5.2]
    rfl

end FurtherProofs.InstantonKnot.Circuit
