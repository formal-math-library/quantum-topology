/-
Composites of the surfaces between smoothings of a link.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgeSurface

/-!
# Composites of the surfaces between smoothings

## Main results

* `FurtherProofs.SingularCube.IsChartSystem.isCompositeAlong_edgeSurface`: for three vertices of
  the cube of resolutions the surface between the outer ones is the composite of the two others.
* `FurtherProofs.SingularCube.IsChartSystem.edgeSurface_inter`: in the balls in which the picture
  changes the surface is the saddle.
-/

open Set Metric SingularInstanton
open scoped Manifold Quaternion
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

namespace IsChartSystem

variable {n : ℕ} {ι : Type*}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsChartSystem K φ)
  {w v u : ι → ZMod 3}

include hφ

/-- In the balls in which the picture changes the surface is the saddle. -/
theorem edgeSurface_inter {i : ι} (hi : v i ≠ u i) :
    edgeSurface K φ v u ∩ (φ i '' closedBall 0 1) ×ˢ univ =
      Prod.map (φ i) id '' {x | ‖x.1‖ ≤ 1 ∧ turnEquation (v i) (x.2, x.1) = 0} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨hx, ⟨q, hq, rfl⟩, -⟩
    rw [hφ.mem_edgeSurface_iff, if_neg hi] at hx
    exact ⟨(q, t), ⟨mem_closedBall_zero_iff.1 hq, hx⟩, rfl⟩
  · rintro ⟨⟨q, s⟩, ⟨hq, h0⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    refine ⟨(hφ.mem_edgeSurface_iff v u i q s).2 ?_, ⟨q, mem_closedBall_zero_iff.2 hq, rfl⟩,
      trivial⟩
    rwa [if_neg hi]

/-- Outside the balls in which the second picture changes, the surface runs first like the first
factor. -/
theorem mem_edgeSurface_left {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, v i ≠ u i → x ∉ φ i '' closedBall 0 1) (t : ℝ) :
    (x, t) ∈ edgeSurface K φ w u ↔ (x, t) ∈ edgeSurface K φ w v := by
  by_cases hr : ∃ i q, φ i q = x
  · obtain ⟨i, q, rfl⟩ := hr
    rw [hφ.mem_edgeSurface_iff, hφ.mem_edgeSurface_iff]
    by_cases hi : v i = u i
    · rw [hi]
    · have hq : 1 ≤ ‖q‖ := by
        by_contra h
        exact hx i hi ⟨q, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
      rw [turnEquation_eq_zero_iff_of_one_le _ _ hq, turnEquation_eq_zero_iff_of_one_le _ _ hq]
  · push Not at hr
    rw [mem_edgeSurface_iff_of_forall_ne hr, mem_edgeSurface_iff_of_forall_ne hr]

end IsChartSystem

/-- The surface in the 3-sphere depends on the surface in space point by point. -/
theorem mem_hopfSurface_congr {T T' : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {B : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t t' : ℝ} {q : ℍ[ℝ]}
    (h : ∀ x, q = toQuaternion (Knot.stereoInv x) → ((x, t) ∈ T ↔ (x, t') ∈ T')) :
    (t, q) ∈ hopfSurface T B ↔ (t', q) ∈ hopfSurface T' B :=
  or_congr_left (exists_congr fun x => and_congr_left (h x))

/-- **Composites of the surfaces.** -/
theorem IsChartSystem.isCompositeAlong_edgeSurface {n N : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsChartSystem K φ)
    {w v u : Fin N → Fin 2} (hwv : v ≤ w) (hvu : u ≤ v)
    (B : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsCompositeAlong (fun _ => sphere 0 1) (crossingBalls φ {i | v i ≠ u i})
      (fun t q => (t, q) ∈ hopfSurface (edgeSurface K φ (vertexIndex w) (vertexIndex v)) B)
      (fun t q => (t, q) ∈ hopfSurface (edgeSurface K φ (vertexIndex v) (vertexIndex u)) B)
      fun t q => (t, q) ∈ hopfSurface (edgeSurface K φ (vertexIndex w) (vertexIndex u)) B := by
  have hinj : ∀ {x y}, toQuaternion (Knot.stereoInv x) = toQuaternion (Knot.stereoInv y) → x = y :=
    fun e => Knot.stereoInv_injective (Subtype.ext (by
      rw [toQuaternion_eq_symm, toQuaternion_eq_symm] at e
      exact LinearIsometryEquiv.injective _ e))
  have hfin : ∀ {a b : Fin 2}, b ≤ a → a ≠ b → a = 1 ∧ b = 0 := by decide
  have hne : ∀ {a b : Fin 2}, ((a : ℕ) : ZMod 3) ≠ (b : ℕ) ↔ a ≠ b := by decide
  have hle : ∀ {a b : Fin 2}, b ≤ a →
      ((a : ℕ) : ZMod 3) = (b : ℕ) ∨ ((a : ℕ) : ZMod 3) = (b : ℕ) + 1 := by decide
  intro t q _
  by_cases hq : q ∈ crossingBalls φ {i | v i ≠ u i}
  · simp only [if_pos hq, concatenate]
    obtain ⟨i, hi, y, hy, rfl⟩ := mem_iUnion₂.1 hq
    have hv := hfin (hvu i) hi
    have hw : w i = v i := le_antisymm (by rw [hv.1]; exact Fin.le_last _) (hwv i)
    have hw' : vertexIndex w i = vertexIndex v i :=
      congrArg (fun a : Fin 2 => ((a : ℕ) : ZMod 3)) hw
    split_ifs with h
    · refine propext (mem_hopfSurface_congr fun x e => ?_)
      obtain rfl := hinj e
      rw [hφ.mem_edgeSurface_iff, hφ.mem_edgeSurface_iff, if_neg (hne.2 (hw ▸ hi)),
        if_pos hw', turnEquation_of_le _ (by linarith)]
    · refine propext (mem_hopfSurface_congr fun x e => ?_)
      obtain rfl := hinj e
      rw [hφ.mem_edgeSurface_iff, hφ.mem_edgeSurface_iff, if_neg (hne.2 (hw ▸ hi)),
        if_neg (hne.2 hi), add_sub_cancel_right, hw']
  · simp only [if_neg hq, concatenate]
    have hx : ∀ x, q = toQuaternion (Knot.stereoInv x) → ∀ i, vertexIndex v i ≠ vertexIndex u i →
        x ∉ φ i '' closedBall 0 1 := by
      rintro x rfl i hi ⟨y, hy, rfl⟩
      exact hq (mem_biUnion (hne.1 hi) ⟨y, hy, rfl⟩)
    split_ifs with h
    · exact propext (mem_hopfSurface_congr fun x e => hφ.mem_edgeSurface_left (hx x e) t)
    · refine propext (mem_hopfSurface_congr fun x e => ?_)
      have h1 : ∀ i, vertexIndex v i ≠ vertexIndex u i → x ∉ φ i '' ball 0 1 := fun i hi hx' =>
        hx x e i hi (image_mono ball_subset_closedBall hx')
      rw [hφ.mem_edgeSurface_of_ge (fun i => hle ((hvu.trans hwv) i)) (by linarith),
        hφ.mem_edgeSurface_iff_of_notMem h1, ← hφ.mem_edgeSurface_iff_of_notMem h1 1,
        hφ.mem_edgeSurface_of_ge (fun i => hle (hvu i)) (by norm_num)]

end FurtherProofs.SingularCube
