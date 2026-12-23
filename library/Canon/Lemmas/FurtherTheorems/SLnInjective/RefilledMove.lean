/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionZone
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPicture

/-!
# Vertices of a web that move with their edges

Between two levels the edges of some vertices over a face are at every distance `z` from the bottom
at the places that moving vertices have at the time `u z`.  The function `u` may be changed, also at
the vertices.

## Main definitions

* `FurtherTheorems.SLnInjective.movedFans`: the picture of the edges.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.exists_isotopic_unbraid`: the isotopy.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c a' c' n : ℕ} {ι : Type*}

/-- Vertices with the signs `s i` and their edges, moved at every distance `z` from the bottom to
the places of the paths `g i` at the time `u z`. -/
def movedFans (n : ℕ) (g : ι → ℝ → Space) (u : ℝ → ℝ) (s : ι → Bool) :
    Set (TangentPair (𝓡 3) Space) :=
  ⋃ i, tangentPairMap (J' := 𝓡 3) (levelShift (g i ∘ u)) '' oriented (!s i) (upFan n 0)

/-- The edges of a vertex are near its place. -/
theorem abs_sub_le_of_mem_upFan {b : Bool} {r : ℝ} {y : TangentPair (𝓡 3) Space}
    (hy : y ∈ oriented b (upFan n r)) : 1 / 16 ≤ y.1 0 ∧ |y.1 1 - r| ≤ 1 / 4 ∧ y.1 2 = 0 := by
  rw [oriented_upFan] at hy
  obtain ⟨j, hy⟩ := mem_iUnion.1 hy
  obtain ⟨t, hy⟩ := mem_iUnion.1 hy
  rw [fst_of_mem_upRay hy]
  have ht : (1 / 16 : ℝ) ≤ t := t.2
  refine ⟨ht, ?_, rfl⟩
  have h1 : |strandPos n j * fan (16 * t - 1)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_strandPos_le j) (abs_nonneg _) (abs_fan_le (by linarith))
  show |fanGraph n r j t - r| ≤ 1 / 4
  rw [abs_le] at h1
  rw [fanGraph, abs_le]
  constructor <;> linarith

/-- Near the edges there are only the strands through the ports. -/
theorem mem_rowPicture_iff_of_lt {w : Fin 3 → List Bool} {P : List (ℝ × Bool)}
    {y : TangentPair (𝓡 3) Space} (hy : y.1 0 < 1 / 16) :
    y ∈ rowPicture n w P ↔ y ∈ ⋃ k, portPicture k (w k) := by
  refine or_iff_left fun h => ?_
  obtain ⟨a, -, h⟩ := mem_iUnion₂.1 h
  exact hy.not_ge (abs_sub_le_of_mem_upFan h).1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [DecidableEq F] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}
  {P P' : List (ℝ × Bool)} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
  {W : FramedWeb (𝓡∂ 2) S n}

/-- **Vertices that move with their edges.**  Up to the distance `9/8` from the bottom the web
consists of vertices whose edges are moved along the paths `g i` at the times `u z`, and of a part
`A` which is never met.  It is isotopic to the one with other times `u'`. -/
theorem IsRefilled.exists_isotopic_unbraid [T2Space S] [Finite ι] (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P T W) {g : ι → ℝ → Space} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hg0 : ∀ i t, g i t 0 = 0) {M : ℝ} (hM : ∀ i t, |g i t 1| ≤ M ∧ |g i t 2| ≤ M)
    (hgg : ∀ i j, i ≠ j → ∀ t, 3 / 4 < |g i t 1 - g j t 1| ∨ 1 / 4 < |g i t 2 - g j t 2|)
    {u u' : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    (huu' : ∀ z, 7 / 8 ≤ z → u z = u' z) {s : ι → Bool} {A : Set (TangentPair (𝓡 3) Space)}
    {V : Set Space} (hA : ∀ y ∈ A, IsResting g y.1) (hV : ∀ p ∈ V, IsResting g p)
    (hP : ∀ y : TangentPair (𝓡 3) Space, y.1 0 ∈ Ioo (1 / 32 : ℝ) (9 / 8) →
      (y ∈ facePicture n (w f) P T ↔ y ∈ movedFans n g u s ∪ A))
    (hP' : ∀ y : TangentPair (𝓡 3) Space, y.1 0 ∈ Ioo (1 / 32 : ℝ) (9 / 8) →
      (y ∈ facePicture n (w f) P' T' ↔ y ∈ movedFans n g u' s ∪ A))
    (hVP : rowVertices P = (⋃ i, levelShift (g i ∘ u) '' {!₂[1 / 16, 0, 0]}) ∪ V)
    (hVP' : rowVertices P' = (⋃ i, levelShift (g i ∘ u') '' {!₂[1 / 16, 0, 0]}) ∪ V)
    (hTT' : ∀ y : TangentPair (𝓡 3) Space, 9 / 8 ≤ y.1 0 →
      (y ∈ facePicture n (w f) P T ↔ y ∈ facePicture n (w f) P' T'))
    (hT' : IsPlain T') (hPT' : IsOver n (w f) P' T') :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ IsRefilled lam κ ε w x f P' T' W' := by
  have hch := hk.isOrientedChart f (ε f)
  have hQ : {p : Space | p 0 ∈ Ioo (1 / 32 : ℝ) (9 / 8)} ⊆ {p | 0 < p 0} := fun p hp =>
    (by norm_num : (0 : ℝ) < 1 / 32).trans hp.1
  have hW := h.hasPicture hk
  have hmv : IsMoving (3 / 64) (!₂[1 / 16, 0, 0] : Space) :=
    ⟨show (3 / 64 : ℝ) < 1 / 16 by norm_num, show |(0 : ℝ)| < 3 / 8 by norm_num, rfl⟩
  have hX : ∀ i, ∀ y ∈ oriented (!s i) (upFan n 0), IsMoving (3 / 64) y.1 := fun i y hy => by
    obtain ⟨h1, h2, h3⟩ := abs_sub_le_of_mem_upFan hy
    rw [sub_zero] at h2
    exact ⟨by linarith, by linarith, h3⟩
  obtain ⟨W', h1, -, h3, h4⟩ := SLnInjective.exists_isotopic_unbraid hch (z₁ := 3 / 64)
    (z₂ := 7 / 8) (by norm_num) (by norm_num) hQ hg hg0 hM hgg hu hu' huu' (W := W)
    (X := fun i => oriented (!s i) (upFan n 0)) (A := A) (V := fun _ => {!₂[1 / 16, 0, 0]})
    (V' := V) hX (fun i p hp => hp ▸ hmv)
    (fun y hy _ => hA y hy) (fun p hp _ => hV p hp)
    (hasPicture_congr (hW.mono hch.injOn hQ) (ext fun y => and_congr_left fun hy => hP y hy)
      (by rw [hVP]))
  obtain ⟨y, W₀, hy, hW₀⟩ := h.outside
  have h5 := agreeOutside_mono h3 (image_mono fun p hp => (hp.1 : (1 : ℝ) / 32 < p 0))
  refine ⟨W', h1, isRefilled_of_hasPicture hk hT' hPT' hy
    ⟨hW₀.1.trans h5.1, hW₀.2.1.trans h5.2.1, fun k => (hW₀.2.2 k).trans (h5.2.2 k)⟩ ?_⟩
  have e : {p : Space | 0 < p 0} = {p | 0 < p 0 ∧ p 0 ∉ Ioo (1 / 32 : ℝ) (9 / 8)} ∪
      {p | p 0 ∈ Ioo (1 / 32 : ℝ) (9 / 8)} := by
    ext p
    by_cases hp : p 0 ∈ Ioo (1 / 32 : ℝ) (9 / 8)
    · exact ⟨fun _ => Or.inr hp, fun _ => hQ hp⟩
    · exact ⟨fun h0 => Or.inl ⟨h0, hp⟩, fun h => h.elim And.left fun h => hQ h⟩
  rw [e]
  refine hasPicture_union (hasPicture_congr (hasPicture_of_agreeOutside
    (hW.mono hch.injOn fun p hp => hp.1) h3 (disjoint_left.2 ?_)) ?_ ?_)
    (hasPicture_congr h4 (ext fun y => and_congr_left fun hy => (hP' y hy).symm) (by rw [hVP']))
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact hp.2 (hch.injOn (hQ hq) hp.1 he ▸ hq)
  · ext y
    refine and_congr_left fun hy => ?_
    rcases lt_or_ge (y.1 0) (9 / 8) with h9 | h9
    · have hy0 : y.1 0 ≤ 1 / 32 := not_lt.1 fun h => hy.2 ⟨h, h9⟩
      rw [mem_facePicture_iff (h.isOver hk) (by linarith), mem_facePicture_iff hPT' (by linarith),
        mem_rowPicture_iff_of_lt (by linarith), mem_rowPicture_iff_of_lt (by linarith)]
    · exact hTT' y h9
  · have h6 : ∀ {P : List (ℝ × Bool)}, rowVertices P ∩
        {p : Space | 0 < p 0 ∧ p 0 ∉ Ioo (1 / 32 : ℝ) (9 / 8)} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => hp.2.2 ?_
      rw [eq_of_mem_rowVertices hp.1]
      norm_num
    rw [h6, h6]

end FurtherTheorems.SLnInjective
