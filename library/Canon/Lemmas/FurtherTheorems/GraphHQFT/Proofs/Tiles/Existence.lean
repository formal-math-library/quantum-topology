/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSolid
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.ManyFlags
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.OpenFlags
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.TileDiscs

/-!
# Surfaces with tiles have patterns

A closed oriented surface has a smooth flag complex with as many different triangles in given
components as one likes.  One triangle for every tile is slit, and a homeomorphism carries the
opened slits to the tiles.

## Main results

* `FurtherTheorems.GraphHQFT.exists_isTilePattern_of_tiles`: the pattern.
-/

open Set Function Metric
open DefectTQFT.SurgeryHQFT.OpenBook.Model (norm_slitDir slitDir slitDir_ne_zero)
open Manifold.WhitneyPlane (oPlane)
open FieldTheoryResults.CutExterior (norm_slitOffset slitOffset squareMove squareMove_eq_squared
  squareMove_lt_iff)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The round disc is made the open tile. -/
theorem image_tilePlace_squareMove :
    (fun z : ℂ => tilePlace (squareMove (slitDir * z / 20))) '' ball 0 1 =
      Ioo 0 1 ×ˢ Ioo (-1) 1 := by
  have hn : ∀ z : ℂ, ‖slitDir * z / 20‖ = ‖z‖ / 20 := fun z => by
    rw [norm_div, norm_mul, norm_slitDir, one_mul]
    norm_num
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hz, e⟩
    rw [mem_ball_zero_iff] at hz
    obtain ⟨h₁, h₂⟩ := (squareMove_lt_iff (slitDir * z / 20)).2 (by rw [hn]; linarith)
    rw [abs_lt] at h₁ h₂
    rw [← e]
    exact ⟨⟨by simp only [tilePlace]; linarith, by simp only [tilePlace]; linarith⟩,
      by simp only [tilePlace]; linarith, by simp only [tilePlace]; linarith⟩
  · rintro ⟨⟨hx, hx'⟩, hy, hy'⟩
    simp only at hx hx' hy hy'
    let o : ℂ := ⟨(x - 1 / 2) / 4, -y / 8⟩
    refine ⟨20 * (squareMove.symm o / slitDir), ?_, ?_⟩
    · have h := (squareMove_lt_iff (squareMove.symm o)).1 (by
        rw [Homeomorph.apply_symm_apply, abs_lt, abs_lt]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [o] <;> linarith)
      rw [mem_ball_zero_iff, norm_mul, norm_div, norm_slitDir, div_one]
      norm_num
      linarith
    · have e : slitDir * (20 * (squareMove.symm o / slitDir)) / 20 = squareMove.symm o := by
        field_simp [slitDir_ne_zero]
      simp only [e, Homeomorph.apply_symm_apply, tilePlace, o]
      exact Prod.ext (by ring) (by ring)

/-- **Surfaces with tiles have patterns.** -/
theorem exists_isTilePattern_of_tiles {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {ι : Type} [Finite ι] {τ : ι → ℝ × ℝ → S}
    {U : ι → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i)) (hUt : ∀ i, closedTile ⊆ U i)
    (hτ : ∀ i, ContinuousOn (τ i) (U i)) (hτi : ∀ i, InjOn (τ i) (U i))
    (hd : Pairwise fun i j => Disjoint (τ i '' closedTile) (τ j '' closedTile))
    (hτs : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (τ i) (1 / 2, 0)) {ε : ι → Bool}
    (hτo : ∀ i, oPlane.PreservesAt (if ε i then o else -o) (τ i) (1 / 2, 0)) :
    ∃ (T : Type) (_ : Finite T) (tri : T → C(stdSimplex ℝ (Fin 3), S)) (positive : T → Bool)
      (mate : T × Fin 3 → Option (T × Fin 3)) (side : ι × Bool → T × Fin 3),
      IsTilePattern τ ε tri positive mate side := by
  classical
  let S' : BordismB.ClosedOrientedManifold 2 := ⟨S, o⟩
  obtain ⟨F, hF, K, f, hK, hf, hc⟩ := exists_flags (S := S') fun i => τ i (1 / 2, 0)
  obtain ⟨s, hsa, hs⟩ := exists_flagSign hK o
  obtain ⟨H, hH⟩ := exists_homeomorph_tiles hK hs hf hU hUt hτ hτi hd hτs hτo hc
  let χ : F → Bool := fun g => decide (g ∈ range f)
  have hχ : ∀ i, χ (f i) = true := fun i => decide_eq_true (mem_range_self i)
  refine ⟨F × Piece, inferInstance, fun a => (H : C(S, S)).comp (slitTri K χ a), slitPositive s,
    slitMate K χ, fun a => ((f a.1, some (a.2 == (s (f a.1) == ε a.1), true)), 0),
    { mate_symm := slitMate_symm K χ
      mate_ne := slitMate_ne K χ fun j g e => by
        have := hsa j g
        rw [e] at this
        exact absurd this (by simp)
      mate_eq_none := fun a => ?_
      side_injective := fun a a' e => ?_
      tri_edge := fun a b h q => congrArg H (slitTri_edge K χ a b h q)
      direction := slitPositive_direction K χ hsa
      glued := fun z z' h => eqvGen_of_slitTri_eq K χ z z' (H.injective h)
      iUnion_range := ?_
      tri_side := fun i κ u => ?_
      direction_side := fun i κ => ?_ }⟩
  · rw [slitMate_eq_none]
    constructor
    · rintro ⟨g, b, hg, rfl⟩
      obtain ⟨i, rfl⟩ := of_decide_eq_true hg
      refine ⟨(i, b == (s (f i) == ε i)), ?_⟩
      simp only [show ((b == (s (f i) == ε i)) == (s (f i) == ε i)) = b by
        cases b <;> cases s (f i) <;> cases ε i <;> rfl]
    · rintro ⟨⟨i, κ⟩, rfl⟩
      exact ⟨f i, _, hχ i, rfl⟩
  · obtain ⟨i, κ⟩ := a
    obtain ⟨i', κ'⟩ := a'
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
    obtain rfl := hf e.1
    have h := e.2
    cases κ <;> cases κ' <;> cases hη : s (f i) == ε i <;> simp [hη] at h ⊢
  · have hhole : ∀ i, H '' (K.tri (f i) '' hole) = τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1 := fun i => by
      rw [← image_holePoint (s (f i) == ε i), ← image_tilePlace_squareMove, image_image,
        image_image, image_image]
      exact image_congr fun z hz => hH i z (mem_ball_zero_iff.1 hz).le
    calc ⋃ a, range ((H : C(S, S)).comp (slitTri K χ a)) = H '' ⋃ a, range (slitTri K χ a) := by
          rw [image_iUnion]
          exact iUnion_congr fun a => range_comp H (slitTri K χ a)
      _ = (⋃ i, τ i '' Ioo 0 1 ×ˢ Ioo (-1) 1)ᶜ := by
          rw [iUnion_range_slitTri, image_compl_eq H.bijective, image_iUnion₂]
          congr 1
          ext x
          simp only [mem_iUnion, ← hhole]
          constructor
          · rintro ⟨g, hg, hx⟩
            obtain ⟨i, rfl⟩ := of_decide_eq_true hg
            exact ⟨i, hx⟩
          · rintro ⟨i, hx⟩
            exact ⟨f i, hχ i, hx⟩
  · show H (K.tri (f i) (piecePlace (χ (f i)) _ _)) = _
    rw [hχ, piecePlace_slit, hH i _ (by
      rw [norm_mul, norm_div, norm_slitOffset, norm_slitDir]
      norm_num), show slitDir * (20 * (slitOffset κ u / slitDir)) / 20 = slitOffset κ u by
        field_simp [slitDir_ne_zero], squareMove_eq_squared (norm_slitOffset κ u)]
    rfl
  · cases κ <;> cases h : s (f i) <;> cases ε i <;> simp [slitPositive, h]

end FurtherTheorems.GraphHQFT

end
