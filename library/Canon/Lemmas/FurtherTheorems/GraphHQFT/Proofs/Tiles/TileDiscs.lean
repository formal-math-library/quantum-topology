/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.SquareMove
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Positive
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.AffineGerm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.FlagOrientation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.HolePoint
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.MoveDiscs

/-!
# Holes of triangles moved to tiles

In an oriented surface with a smooth flag complex and finitely many disjoint tiles a homeomorphism
carries the holes of given triangles to the tiles, with the square in place of the round disc.

## Main results

* `FurtherTheorems.GraphHQFT.exists_homeomorph_tiles`: the homeomorphism.
-/

open Set Function Filter Metric Topology Module
open DefectTQFT.SurgeryHQFT.OpenBook.Model (norm_slitDir slitDir slitDir_ne_zero)
open FurtherTheory.ColouredRelExists (area det_eq_area)
open Manifold.WhitneyPlane (oPlane)
open FieldTheoryResults.CutExterior (squareMove squareMove_of_le squareMove_mem_square_iff mem_square_iff)
open FieldTheoryResults.Orbifold (FlagComplex)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The parameters of a tile at a place of the complex plane. -/
def tilePlace (o : ℂ) : ℝ × ℝ :=
  (1 / 2 + 4 * o.re, -8 * o.im)

/-- The closed tile in its parameters. -/
abbrev closedTile : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-1) 1

section Tile

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A tile is part of an open embedding of the plane. -/
theorem exists_tileChart {τ : ℝ × ℝ → S} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUt : closedTile ⊆ U)
    (hτ : ContinuousOn τ U) (hτi : InjOn τ U) {O : Set S} (hO : IsOpen O)
    (hOt : τ '' closedTile ⊆ O) :
    ∃ C : ℂ → S, IsOpenEmbedding C ∧ range C ⊆ O ∧
      ∀ o : ℂ, |o.re| ≤ 1 / 8 → |o.im| ≤ 1 / 8 → C o = τ (tilePlace o) := by
  let L : ℝ × ℝ → ℝ × ℝ := fun q => (1 / 2 + q.1 / 2, q.2)
  have hL : Continuous L := by fun_prop
  have hLi : Injective L := fun q q' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (by simp only [L] at h₁; linarith) h₂
  have hL1 : ∀ q ∈ closedBall (0 : ℝ × ℝ) 1, L q ∈ closedTile := fun q hq => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at hq
    exact ⟨⟨by simp only [L]; linarith [hq.1.1], by simp only [L]; linarith [hq.1.2]⟩, hq.2⟩
  obtain ⟨D, hD, hDO, h⟩ := exists_isOpenEmbedding_eqOn_closedBall (V := ℝ × ℝ) (D := τ ∘ L)
    (U := L ⁻¹' (U ∩ τ ⁻¹' O)) (by simp) ((hτ.isOpen_inter_preimage hU hO).preimage hL)
    (fun q hq => ⟨hUt (hL1 q hq), hOt (mem_image_of_mem τ (hL1 q hq))⟩)
    (hτ.comp hL.continuousOn fun q hq => hq.1) fun q hq q' hq' h => hLi (hτi hq.1 hq'.1 h)
  refine ⟨fun o => D (8 * o.re, -8 * o.im), isOpenEmbedding_of_injective
    Complex.finrank_real_complex (hD.continuous.comp (by fun_prop)) fun o o' h => ?_, ?_,
    fun o h₁ h₂ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hD.injective h)
    exact Complex.ext (by simpa using h₁) (by simpa using h₂)
  · rintro _ ⟨o, rfl⟩
    obtain ⟨q, hq, e⟩ := hDO (mem_range_self (8 * o.re, -8 * o.im))
    show D (8 * o.re, -8 * o.im) ∈ O
    exact e ▸ hq.2
  · refine (h ?_).trans (congrArg τ (Prod.ext ?_ rfl))
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul]
      norm_num
      constructor <;> linarith
    · simp only [L, tilePlace]
      ring

/-- Disjoint tiles have disjoint neighbourhoods. -/
theorem exists_tileCharts [T2Space S] {ι : Type*} [Finite ι] {τ : ι → ℝ × ℝ → S}
    {U : ι → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i)) (hUt : ∀ i, closedTile ⊆ U i)
    (hτ : ∀ i, ContinuousOn (τ i) (U i))
    (hτi : ∀ i, InjOn (τ i) (U i))
    (hd : Pairwise fun i j => Disjoint (τ i '' closedTile) (τ j '' closedTile)) :
    ∃ C : ι → ℂ → S, (∀ i, IsOpenEmbedding (C i)) ∧
      (Pairwise fun i j => Disjoint (range (C i)) (range (C j))) ∧
      ∀ i, ∀ o : ℂ, |o.re| ≤ 1 / 8 → |o.im| ≤ 1 / 8 → C i o = τ i (tilePlace o) := by
  have hcompact : ∀ i, IsCompact (τ i '' closedTile) := fun i =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((hτ i).mono (hUt i))
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun i => 𝓝ˢ (τ i '' closedTile)) fun i j hij =>
      (SeparatedNhds.of_isCompact_isCompact (hcompact i) (hcompact j) (hd hij)).disjoint_nhdsSet
  choose C hC hCO h using fun i => exists_tileChart (hU i) (hUt i) (hτ i) (hτi i)
    (O := interior (O i)) isOpen_interior (subset_interior_iff_mem_nhdsSet.2 (hO i))
  exact ⟨C, hC, fun i j hij => (hOd hij).mono ((hCO i).trans interior_subset)
    ((hCO j).trans interior_subset), h⟩

end Tile

variable {S : BordismB.ClosedOrientedManifold 2} {F ι : Type} [Finite ι]
  {K : FlagComplex S.carrier F} {o : Manifold.Orientation (𝓡 2) S.carrier}

/-- The parameters of a tile, turned along the slit and reversed. -/
def tileMap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((slitDir.re / 5) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (slitDir.im / 5) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(2 * slitDir.im / 5) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (2 * slitDir.re / 5) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The weights about the middle of a slit at the corners `1` and `2`, up to constants. -/
def holeMap (η : Bool) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 / 18 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (bif η then 1 / 18 else -1 / 18 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-1 / 9 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem det_tileMap : tileMap.det < 0 := by
  rw [ContinuousLinearMap.det, det_eq_area]
  norm_num [area, tileMap, slitDir]

theorem det_holeMap (η : Bool) :
    if (!η) = true then 0 < (holeMap η).det else (holeMap η).det < 0 := by
  rw [ContinuousLinearMap.det, det_eq_area]
  cases η <;> norm_num [area, holeMap]

/-- The germ of the plane in a triangle. -/
theorem preservesAt_flagDisc {a : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (ha : (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt oPlane planeCoords 0)
    (hK : K.HasSmoothTriangles) {s : F → Bool} (hs : ∀ f y g, IsGermAt K f y g →
      oPlane.PreservesAt (if s f then o else -o) g (planePart y)) (f : F) (η : Bool) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v => K.tri f (holePoint η (complexCoords v))) 0 ∧
      (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt (if s f == !η then o else -o)
        (fun v => K.tri f (holePoint η (complexCoords v))) 0 := by
  obtain ⟨g, hg⟩ := exists_isGermAt hK f (holePoint η 0)
  refine preservesAt_comp_affine ha hg.1 (hs _ _ _ hg) (det_holeMap η) ?_
  have hc : Tendsto (fun v => planePart (holePoint η (complexCoords v))) (𝓝 0)
      (𝓝 (planePart (holePoint η 0))) := by
    have : Continuous fun v => planePart (holePoint η (complexCoords v)) :=
      isClosedEmbedding_planePart.continuous.comp ((continuous_holePoint η).comp
        complexCoords.continuous)
    simpa using this.tendsto 0
  filter_upwards [hc.eventually hg.2, closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos]
    with v hv hv1
  rw [← hv _ rfl]
  congr 1
  have h1 : ‖complexCoords v‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hv1
  have hp : planeCoords v = ((complexCoords v).re, (complexCoords v).im) := rfl
  rw [hp]
  refine Prod.ext ?_ ?_
  · show holePoint η 0 1 + (holeMap η _).1 = holePoint η (complexCoords v) 1
    rw [holePoint_apply η h1, holePoint_apply η (by simp)]
    cases η <;> simp [holeWeight, holeMap] <;> ring
  · show holePoint η 0 2 + (holeMap η _).2 = holePoint η (complexCoords v) 2
    rw [holePoint_apply η h1, holePoint_apply η (by simp)]
    simp [holeWeight, holeMap]
    ring

/-- The germ of the plane in a tile. -/
theorem preservesAt_tileDisc {a : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    (ha : (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt oPlane planeCoords 0)
    {τ : ℝ × ℝ → S.carrier} (hτ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ τ (1 / 2, 0)) {ε : Bool}
    (hε : oPlane.PreservesAt (if ε then o else -o) τ (1 / 2, 0)) {C : ℂ → S.carrier}
    (hC : ∀ o : ℂ, |o.re| ≤ 1 / 8 → |o.im| ≤ 1 / 8 → C o = τ (tilePlace o)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun v => C (slitDir * complexCoords v / 20)) 0 ∧
      (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt (if ε == false then o else -o)
        (fun v => C (slitDir * complexCoords v / 20)) 0 := by
  refine preservesAt_comp_affine ha hτ hε (A := tileMap) (by simpa using det_tileMap) ?_
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with v hv
  have h1 : ‖slitDir * complexCoords v / 20‖ ≤ 1 / 20 := by
    rw [norm_div, norm_mul, norm_slitDir, one_mul, LinearIsometryEquiv.norm_map]
    have := mem_closedBall_zero_iff.1 hv
    norm_num
    linarith
  rw [hC _ ((Complex.abs_re_le_norm _).trans (h1.trans (by norm_num)))
    ((Complex.abs_im_le_norm _).trans (h1.trans (by norm_num)))]
  congr 1
  have hp : planeCoords v = ((complexCoords v).re, (complexCoords v).im) := rfl
  rw [hp]
  refine Prod.ext ?_ ?_ <;> simp [tileMap, tilePlace] <;> ring

/-- **The holes of triangles moved to tiles.** -/
theorem exists_homeomorph_tiles (hK : K.HasSmoothTriangles) {s : F → Bool}
    (hs : ∀ f y g, IsGermAt K f y g →
      oPlane.PreservesAt (if s f then o else -o) g (planePart y))
    {f : ι → F} (hf : Injective f) {τ : ι → ℝ × ℝ → S.carrier} {U : ι → Set (ℝ × ℝ)}
    (hU : ∀ i, IsOpen (U i)) (hUt : ∀ i, closedTile ⊆ U i) (hτ : ∀ i, ContinuousOn (τ i) (U i))
    (hτi : ∀ i, InjOn (τ i) (U i))
    (hd : Pairwise fun i j => Disjoint (τ i '' closedTile) (τ j '' closedTile))
    (hτs : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (τ i) (1 / 2, 0)) {ε : ι → Bool}
    (hτo : ∀ i, oPlane.PreservesAt (if ε i then o else -o) (τ i) (1 / 2, 0))
    (hc : ∀ i y, K.tri (f i) y ∈ connectedComponent (τ i (1 / 2, 0))) :
    ∃ H : S.carrier ≃ₜ S.carrier, ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 →
      H (K.tri (f i) (holePoint (s (f i) == ε i) z)) =
        τ i (tilePlace (squareMove (slitDir * z / 20))) := by
  obtain ⟨C, hC, hCd, hCt⟩ := exists_tileCharts hU hUt hτ hτi hd
  obtain ⟨a, ha⟩ := exists_preservesAt_planeCoords
  have hfin := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  let m : ι → EuclideanSpace ℝ (Fin 2) → S.carrier := fun i v =>
    K.tri (f i) (holePoint (s (f i) == ε i) (complexCoords v))
  let T : ι → EuclideanSpace ℝ (Fin 2) → S.carrier := fun i v =>
    C i (slitDir * complexCoords v / 20)
  have hm : ∀ i, IsOpenEmbedding (m i) := fun i => isOpenEmbedding_of_injective hfin
    ((K.tri (f i)).continuous.comp ((continuous_holePoint _).comp complexCoords.continuous))
    fun v v' h => complexCoords.injective (holePoint_injective _ (K.tri_eq_tri_iff.1 h).1)
  have hmd : Pairwise fun i j => Disjoint (range (m i)) (range (m j)) := fun i j hij =>
    disjoint_left.2 (by
      rintro _ ⟨v, rfl⟩ ⟨v', h⟩
      exact hij (hf (K.eq_of_tri_eq_interior (fun c => (holePoint_pos _ _ c).ne') h.symm)))
  have hT : ∀ i, IsOpenEmbedding (T i) := fun i => isOpenEmbedding_of_injective hfin
    ((hC i).continuous.comp ((continuous_const.mul complexCoords.continuous).div_const _))
    fun v v' h => by
      have := (div_left_inj' (by norm_num)).1 ((hC i).injective h)
      exact complexCoords.injective (mul_left_cancel₀ slitDir_ne_zero this)
  have hTC : ∀ i, range (T i) ⊆ range (C i) := fun i => range_subset_iff.2 fun _ => mem_range_self _
  have hTd : Pairwise fun i j => Disjoint (range (T i)) (range (T j)) := fun i j hij =>
    (hCd hij).mono (hTC i) (hTC j)
  have hmg := fun i => preservesAt_flagDisc ha hK hs (f i) (s (f i) == ε i)
  have hTg := fun i => preservesAt_tileDisc ha (hτs i) (hτo i) (hCt i)
  have ho : ∀ i, ∃ a, (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt o (m i) 0 ∧
      (Manifold.Orientation.ofModel (𝓡 2) a).PreservesAt o (T i) 0 := fun i => by
    have h := (hmg i).2
    have h' := (hTg i).2
    rw [show (s (f i) == !(s (f i) == ε i)) = (ε i == false) by
      cases s (f i) <;> cases ε i <;> rfl] at h
    split_ifs at h h'
    · exact ⟨a, h, h'⟩
    · refine ⟨-a, ?_⟩
      rw [← Manifold.Orientation.neg_ofModel]
      exact ⟨Manifold.Orientation.preservesAt_neg_left_iff.2 h,
        Manifold.Orientation.preservesAt_neg_left_iff.2 h'⟩
  obtain ⟨H₁, h₁⟩ := exists_homeomorph_discs hm hT hmd hTd (fun i => (hmg i).1) (fun i => (hTg i).1)
    ho fun i => by
      have h0 : T i 0 = τ i (1 / 2, 0) := by
        show C i (slitDir * complexCoords 0 / 20) = _
        rw [hCt i _ (by simp) (by simp)]
        simp [tilePlace]
      rw [h0, ← connectedComponent_eq (hc i _)]
      exact mem_connectedComponent
  obtain ⟨H₂, h₂⟩ := exists_homeomorph_transplants hC hCd (fun _ => squareMove)
    (K := fun _ => closedBall 0 (6 / 25)) (fun _ => isCompact_closedBall _ _) fun _ x hx =>
      squareMove_of_le (not_le.1 (mem_closedBall_zero_iff.not.1 hx)).le
  refine ⟨H₁.trans H₂, fun i z hz => ?_⟩
  have h := h₁ i (complexCoords.symm z) (by simpa using hz)
  simp only [m, T, LinearIsometryEquiv.apply_symm_apply] at h
  have hs := mem_square_iff.1 ((squareMove_mem_square_iff (slitDir * z / 20)).2 (by
    rw [norm_div, norm_mul, norm_slitDir, one_mul]
    norm_num
    linarith))
  rw [Homeomorph.trans_apply, h, h₂, hCt i _ hs.1 hs.2]

end FurtherTheorems.GraphHQFT

end
