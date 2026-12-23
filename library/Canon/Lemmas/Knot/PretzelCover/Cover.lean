/-
The covering map of the glued space over the 3-sphere.
-/
import Canon.Lemmas.Knot.PretzelCover.Space
import Canon.Lemmas.Knot.PretzelCover.TubeMap

/-!
# The glued space covers the 3-sphere

On the closed outer part the map is the covering map of the product, on the three closed solid
tori of radius one half it is the map onto a band.  Its fibres are the orbits of the involution,
and it takes the fixed points to the branch set.

## Main results

* `Knot.PretzelCover.continuous_cover`, `Knot.PretzelCover.surjective_cover`.
* `Knot.PretzelCover.cover_eq_iff`: the fibres.
* `Knot.PretzelCover.image_cover_fixed`: the image of the fixed points.
-/

open Real Metric Set Topology
open Knot.TwoBridgeCover (boundary circlePoint circle_re_sq_add_im_sq)
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

variable (σ : ℝ) (p : Fin 3 → ℤ)

/-- The points of the product outside the discs of radius one half. -/
def outerPart : Set (sphereTwo × Circle) := {x | ∀ i, 1 / 2 ≤ discRadius σ i x.1}

/-- The closed pieces: the outer part, and three solid tori read on the unit disc. -/
abbrev Pieces : Type := outerPart σ ⊕ Fin 3 × (closedBall (0 : ℂ) 1 × Circle)

/-- A point of the unit solid torus, read in the one of radius one half. -/
def halfPoint (x : closedBall (0 : ℂ) 1 × Circle) : ℂ × Circle := ((x.1 : ℂ) / 2, x.2)

theorem halfPoint_mem_tubeSet (x : closedBall (0 : ℂ) 1 × Circle) : halfPoint x ∈ tubeSet :=
  lt_of_le_of_lt (norm_half_le x.1.2) (by norm_num)

variable {σ} in
theorem outerPart_subset_outerSet : outerPart σ ⊆ outerSet σ := fun _ hx i =>
  (lt_of_lt_of_le (by norm_num) (hx i)).ne'

/-- The pieces mapped onto the glued space. -/
def piece : Pieces σ → space σ p :=
  Sum.elim (fun x => outerChart σ p ⟨x.1, outerPart_subset_outerSet x.2⟩)
    (fun y => tubeChart σ p y.1 ⟨halfPoint y.2, halfPoint_mem_tubeSet y.2⟩)

/-- The involution of the glued space. -/
def sheetSwap : space σ p → space σ p := (mapsTo_swapSheets σ p).restrict _ _ _

theorem continuous_sheetSwap : Continuous (sheetSwap σ p) :=
  continuous_swapSheets.continuousOn.mapsToRestrict _

theorem sheetSwap_sheetSwap (e : space σ p) : sheetSwap σ p (sheetSwap σ p e) = e :=
  Subtype.ext (swapSheets_swapSheets _)

variable {σ p}

theorem piece_inl_inj {x y : outerPart σ} (h : piece σ p (Sum.inl x) = piece σ p (Sum.inl y)) :
    x = y :=
  Subtype.ext (injOn_outerEmb (outerPart_subset_outerSet x.2) (outerPart_subset_outerSet y.2)
    (congrArg Subtype.val h))

theorem piece_inr_inj {i j : Fin 3} {x y : closedBall (0 : ℂ) 1 × Circle}
    (h : piece σ p (Sum.inr (i, x)) = piece σ p (Sum.inr (j, y))) : i = j ∧ x = y := by
  have h' : tubeEmb σ p i (halfPoint x) = tubeEmb σ p j (halfPoint y) := congrArg Subtype.val h
  obtain rfl : i = j := by
    by_contra hij
    have h1 := congrArg (fun e : Ambient => (e.2 i).2.2) h'
    simp only [tubeEmb, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
    exact (cutoff_pos (sub_pos.2 (halfPoint_mem_tubeSet x))).ne' h1
  have h2 := injOn_tubeEmb i (halfPoint_mem_tubeSet x) (halfPoint_mem_tubeSet y) h'
  simp only [halfPoint, Prod.mk.injEq] at h2
  exact ⟨rfl, Prod.ext (Subtype.ext ((div_left_inj' two_ne_zero).1 h2.1)) h2.2⟩

theorem flip_mem_outerPart {x : sphereTwo × Circle} (hx : x ∈ outerPart σ) :
    outerFlip x ∈ outerPart σ := fun i => by
  rw [show ((outerFlip x).1 : ℂ × ℝ) = ((x.1 : ℂ × ℝ).1, -(x.1 : ℂ × ℝ).2) from rfl,
    discRadius_conj]
  exact hx i

/-- The involution on the pieces. -/
def piecesFlip : Pieces σ → Pieces σ :=
  Sum.elim (fun x => Sum.inl ⟨outerFlip x.1, flip_mem_outerPart x.2⟩)
    (fun y => Sum.inr (y.1, TwoBridgeCover.flip y.2))

theorem sheetSwap_piece (a : Pieces σ) :
    sheetSwap σ p (piece σ p a) = piece σ p (piecesFlip a) := by
  refine Subtype.ext ?_
  rcases a with x | ⟨i, x⟩
  · exact swapSheets_outerEmb x.1
  · show swapSheets (tubeEmb σ p i (halfPoint x)) = tubeEmb σ p i _
    rw [swapSheets_tubeEmb]
    refine congrArg _ (Prod.ext ?_ rfl)
    show conj ((x.1 : ℂ) / 2) = conj (x.1 : ℂ) / 2
    rw [map_div₀, Complex.conj_ofNat]

section

variable (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem surjective_piece : Function.Surjective (piece σ p) := by
  rintro ⟨e, he⟩
  rw [space_eq_closed_pieces hσ hσ1] at he
  rcases he with ⟨x, hx, rfl⟩ | he
  · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 he
    have hy' : 2 * y.1 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, RCLike.norm_ofNat]
      linarith [show ‖y.1‖ ≤ 1 / 2 from hy]
    exact ⟨Sum.inr (i, ⟨_, hy'⟩, y.2), Subtype.ext (congrArg (tubeEmb σ p i)
      (Prod.ext (mul_div_cancel_left₀ _ two_ne_zero) rfl))⟩

theorem continuous_piece : Continuous (piece σ p) := by
  refine continuous_sum_dom.2 ⟨?_, ?_⟩
  · exact (isOpenEmbedding_outerChart hσ hσ1).continuous.comp (continuous_subtype_val.subtype_mk _)
  · refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (isOpenEmbedding_tubeChart hσ hσ1 i).continuous.comp
      (Continuous.subtype_mk (by unfold halfPoint; fun_prop) _)

theorem isQuotientMap_piece : IsQuotientMap (piece σ p) := by
  have : CompactSpace (outerPart σ) :=
    isCompact_iff_compactSpace.1 (isClosed_outerPart hσ hσ1).isCompact
  exact (continuous_piece hσ hσ1).isClosedMap.isQuotientMap (continuous_piece hσ hσ1)
    (surjective_piece hσ hσ1)

/-- The map on the pieces. -/
def piecesMap (p : Fin 3 → ℤ) : Pieces σ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Sum.elim (fun x => outerMap x.1) (fun y => tubeMap hσ hσ1 p y.1 y.2)

/-- The covering map. -/
def cover (p : Fin 3 → ℤ) (e : space σ p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  piecesMap hσ hσ1 p (Function.surjInv (surjective_piece hσ hσ1) e)

theorem discRadius_halfDisc (i : Fin 3) (z : closedBall (0 : ℂ) 1) :
    discRadius σ i (halfDisc hσ hσ1 i z) = ‖(z : ℂ)‖ / 2 := by
  rw [halfDisc, discRadius_disc hσ hσ1 i ((norm_half_le z.2).trans (by norm_num)), norm_div,
    RCLike.norm_ofNat]

/-- The point of the boundary torus of a solid torus and its copy on the outer part. -/
theorem exists_boundary_glue (i : Fin 3) (a b : Circle) :
    ∃ x : outerPart σ, x.1 = (halfDisc hσ hσ1 i (boundary (b * a ^ p i) a).1, a) ∧
      piece σ p (Sum.inr (i, boundary a b)) = piece σ p (Sum.inl x) ∧
      piecesMap hσ hσ1 p (Sum.inr (i, boundary a b)) = piecesMap hσ hσ1 p (Sum.inl x) := by
  set z := (boundary (b * a ^ p i) a).1
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe _
  have hr : discRadius σ i (halfDisc hσ hσ1 i z) = 1 / 2 := by
    rw [discRadius_halfDisc, hz]
  have hmem : (halfDisc hσ hσ1 i z, a) ∈ outerPart σ := fun j => by
    rcases eq_or_ne j i with rfl | hji
    · exact hr.ge
    · rw [discRadius_eq_one_of_lt hσ hσ1 hji.symm (halfDisc hσ hσ1 i z).2
        (hr.trans_lt (by norm_num))]
      norm_num
  refine ⟨⟨_, hmem⟩, rfl, Subtype.ext ?_, tubeMap_boundary hσ hσ1 a b⟩
  have h0 : (halfPoint (boundary a b)).1 ≠ 0 :=
    div_ne_zero (Circle.coe_ne_zero a) two_ne_zero
  show tubeEmb σ p i (halfPoint (boundary a b)) = outerEmb σ p _
  rw [← outerEmb_gluePoint hσ hσ1 (halfPoint_mem_tubeSet _) h0]
  have hn : ‖(halfPoint (boundary a b)).1‖ = 1 / 2 := by
    simp [halfPoint, boundary, Circle.norm_coe]
  have hd : (halfPoint (boundary a b)).1 / (‖(halfPoint (boundary a b)).1‖ : ℂ) = a := by
    rw [hn]
    simp [halfPoint, boundary]
  refine congrArg _ (Prod.ext (Subtype.ext ?_) (Circle.ext hd))
  show disc σ i (glueCoord (p i) _ b) = disc σ i ((z : ℂ) / 2)
  congr 1
  rw [glueCoord, hd, hn]
  simp only [z, boundary, Circle.coe_mul, Circle.coe_zpow]
  push_cast
  ring

omit hσ hσ1 in
/-- A point of the boundary of the disc in a band is a glued point. -/
theorem exists_boundary_eq (i : Fin 3) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (u : Circle) : ∃ b : Circle, (boundary (b * u ^ p i) u).1 = z := by
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  refine ⟨c * (u ^ p i)⁻¹, Subtype.ext ?_⟩
  show ((c * (u ^ p i)⁻¹ * u ^ p i : Circle) : ℂ) = z
  rw [inv_mul_cancel_right, hc]

theorem piecesMap_flip (a : Pieces σ) :
    piecesMap hσ hσ1 p (piecesFlip a) = piecesMap hσ hσ1 p a := by
  rcases a with x | ⟨i, x⟩
  · exact ((outerMap_eq_iff x.1 (outerFlip x.1)).2 (Or.inr rfl)).symm
  · exact ((tubeMap_eq_iff hσ hσ1 x (TwoBridgeCover.flip x)).2 (Or.inr rfl)).symm

/-- A common value of an outer point and of a point of a solid torus is that of a glued point. -/
theorem exists_glue_of_eq {x : outerPart σ} {i : Fin 3} {y : closedBall (0 : ℂ) 1 × Circle}
    (h : piecesMap hσ hσ1 p (Sum.inl x) = piecesMap hσ hσ1 p (Sum.inr (i, y))) :
    ∃ x' : outerPart σ, piecesMap hσ hσ1 p (Sum.inl x') = piecesMap hσ hσ1 p (Sum.inl x) ∧
      (piece σ p (Sum.inr (i, y)) = piece σ p (Sum.inl x') ∨
        piece σ p (Sum.inr (i, y)) = piece σ p (piecesFlip (Sum.inl x'))) := by
  obtain ⟨z, hz⟩ := exists_bandMap_eq hσ hσ1 (p := p) (i := i) y
  have hzx : outerMap x.1 = outerMap (halfDisc hσ hσ1 i z.1, z.2) := h.trans hz.symm
  have hr : discRadius σ i x.1.1 = discRadius σ i (halfDisc hσ hσ1 i z.1) := by
    rcases (outerMap_eq_iff _ _).1 hzx with h' | h'
    · rw [← h']
    · have h1 : (halfDisc hσ hσ1 i z.1 : ℂ × ℝ) = ((x.1.1 : ℂ × ℝ).1, -(x.1.1 : ℂ × ℝ).2) :=
        congrArg (fun q : sphereTwo × Circle => (q.1 : ℂ × ℝ)) h'
      rw [h1, discRadius_conj]
  have hz1 : ‖(z.1 : ℂ)‖ = 1 := by
    have h1 := hr ▸ x.2 i
    rw [discRadius_halfDisc] at h1
    linarith [mem_closedBall_zero_iff.1 z.1.2]
  obtain ⟨b, hb⟩ := exists_boundary_eq (p := p) i hz1 z.2
  obtain ⟨x', hx', hpiece, hmap⟩ := exists_boundary_glue (p := p) hσ hσ1 i z.2 b
  rw [hb] at hx'
  have hv : piecesMap hσ hσ1 p (Sum.inl x') = piecesMap hσ hσ1 p (Sum.inl x) := by
    show outerMap x'.1 = outerMap x.1
    rw [hx', hzx]
  have hyb : tubeMap hσ hσ1 p i (boundary z.2 b) = tubeMap hσ hσ1 p i y :=
    hmap.trans (hv.trans h)
  refine ⟨x', hv, ?_⟩
  rcases (tubeMap_eq_iff hσ hσ1 _ _).1 hyb with rfl | rfl
  · exact Or.inl hpiece
  · refine Or.inr ?_
    rw [← sheetSwap_piece, ← hpiece, sheetSwap_piece]
    rfl

theorem piece_eq_or_of_piecesMap_eq {a b : Pieces σ}
    (h : piecesMap hσ hσ1 p a = piecesMap hσ hσ1 p b) :
    piece σ p b = piece σ p a ∨ piece σ p b = sheetSwap σ p (piece σ p a) := by
  have hout : ∀ x x' : outerPart σ,
      piecesMap hσ hσ1 p (Sum.inl x) = piecesMap hσ hσ1 p (Sum.inl x') →
        piece σ p (Sum.inl x') = piece σ p (Sum.inl x) ∨
          piece σ p (Sum.inl x') = sheetSwap σ p (piece σ p (Sum.inl x)) := fun x x' h => by
    rw [sheetSwap_piece]
    rcases (outerMap_eq_iff _ _).1 h with h' | h'
    · exact Or.inl (congrArg _ (congrArg Sum.inl (Subtype.ext h')))
    · exact Or.inr (congrArg _ (congrArg Sum.inl (Subtype.ext h')))
  have hmix : ∀ (x : outerPart σ) (i : Fin 3) (y : closedBall (0 : ℂ) 1 × Circle),
      piecesMap hσ hσ1 p (Sum.inl x) = piecesMap hσ hσ1 p (Sum.inr (i, y)) →
        piece σ p (Sum.inr (i, y)) = piece σ p (Sum.inl x) ∨
          piece σ p (Sum.inr (i, y)) = sheetSwap σ p (piece σ p (Sum.inl x)) := fun x i y h => by
    obtain ⟨x', hv, hp⟩ := exists_glue_of_eq hσ hσ1 h
    rw [← sheetSwap_piece] at hp
    rcases hout x x' hv.symm with h1 | h1 <;> rcases hp with h2 | h2 <;> rw [h2, h1]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (sheetSwap_sheetSwap σ p _)
  rcases a with x | ⟨i, x⟩ <;> rcases b with y | ⟨j, y⟩
  · exact hout x y h
  · exact hmix x j y h
  · rcases hmix y i x h.symm with h' | h' <;> rw [h']
    · exact Or.inl rfl
    · exact Or.inr (sheetSwap_sheetSwap σ p _).symm
  · obtain rfl : i = j := by
      by_contra hij
      obtain ⟨z, hz⟩ := exists_bandMap_eq hσ hσ1 (p := p) (i := i) x
      obtain ⟨w, hw⟩ := exists_bandMap_eq hσ hσ1 (p := p) (i := j) y
      have hzw : bandMap hσ hσ1 i z = bandMap hσ hσ1 j w := hz.trans (h.trans hw.symm)
      have hr : discRadius σ j (halfDisc hσ hσ1 i z.1) =
          discRadius σ j (halfDisc hσ hσ1 j w.1) := by
        rcases (outerMap_eq_iff _ _).1 hzw with h' | h'
        · rw [show halfDisc hσ hσ1 j w.1 = halfDisc hσ hσ1 i z.1 from congrArg Prod.fst h']
        · have h1 : (halfDisc hσ hσ1 j w.1 : ℂ × ℝ) = ((halfDisc hσ hσ1 i z.1 : ℂ × ℝ).1,
              -(halfDisc hσ hσ1 i z.1 : ℂ × ℝ).2) :=
            congrArg (fun q : sphereTwo × Circle => (q.1 : ℂ × ℝ)) h'
          rw [h1, discRadius_conj]
      rw [discRadius_halfDisc hσ hσ1 j, discRadius_eq_one_of_lt hσ hσ1 hij
        (halfDisc hσ hσ1 i z.1).2 (by
          rw [discRadius_halfDisc]
          linarith [mem_closedBall_zero_iff.1 z.1.2])] at hr
      linarith [mem_closedBall_zero_iff.1 w.1.2]
    rw [sheetSwap_piece]
    rcases (tubeMap_eq_iff hσ hσ1 x y).1 h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem piecesMap_eq_of_piece_eq {a b : Pieces σ} (h : piece σ p a = piece σ p b) :
    piecesMap hσ hσ1 p a = piecesMap hσ hσ1 p b := by
  have hmix : ∀ (x : outerPart σ) (i : Fin 3) (y : closedBall (0 : ℂ) 1 × Circle),
      piece σ p (Sum.inr (i, y)) = piece σ p (Sum.inl x) →
        piecesMap hσ hσ1 p (Sum.inr (i, y)) = piecesMap hσ hσ1 p (Sum.inl x) := fun x i y h => by
    have h' : tubeEmb σ p i (halfPoint y) = outerEmb σ p x := congrArg Subtype.val h
    have h0 : (halfPoint y).1 ≠ 0 := fun h0 => by
      have := congrArg (fun e : Ambient => e.1.2.2.2) h'
      simp only [tubeEmb, outerBlock, h0, norm_zero, cutoff_zero] at this
      exact (outerScale_pos (outerPart_subset_outerSet x.2)).ne this
    rw [← outerEmb_gluePoint hσ hσ1 (halfPoint_mem_tubeSet y) h0] at h'
    have hx : gluePoint hσ hσ1 p i (halfPoint y) (halfPoint_mem_tubeSet y) h0 = x.1 :=
      injOn_outerEmb (gluePoint_mem hσ hσ1 _ h0) (outerPart_subset_outerSet x.2) h'
    have h1 := x.2 i
    rw [← hx] at h1
    change 1 / 2 ≤ discRadius σ i (disc σ i _) at h1
    rw [discRadius_disc hσ hσ1 i ((norm_glueCoord _ _ _).le.trans
      (le_of_lt (halfPoint_mem_tubeSet y))), norm_glueCoord] at h1
    have hy : ‖(y.1 : ℂ)‖ = 1 := by
      simp only [halfPoint, norm_div, RCLike.norm_ofNat] at h1
      linarith [mem_closedBall_zero_iff.1 y.1.2]
    obtain ⟨x', -, hp, hm⟩ :=
      exists_boundary_glue (p := p) hσ hσ1 i ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩ y.2
    have hyb : boundary ⟨y.1, mem_sphere_zero_iff_norm.2 hy⟩ y.2 = y := rfl
    rw [hyb] at hp hm
    rw [hm, piece_inl_inj (hp.symm.trans h)]
  rcases a with x | ⟨i, x⟩ <;> rcases b with y | ⟨j, y⟩
  · rw [piece_inl_inj h]
  · exact (hmix x j y h.symm).symm
  · exact hmix y i x h
  · obtain ⟨rfl, rfl⟩ := piece_inr_inj h
    rfl

theorem cover_piece (a : Pieces σ) : cover hσ hσ1 p (piece σ p a) = piecesMap hσ hσ1 p a :=
  piecesMap_eq_of_piece_eq hσ hσ1 (Function.surjInv_eq (surjective_piece hσ hσ1) _)

theorem continuous_cover : Continuous (cover hσ hσ1 p) := by
  rw [(isQuotientMap_piece hσ hσ1).continuous_iff,
    show cover hσ hσ1 p ∘ piece σ p = piecesMap hσ hσ1 p from funext (cover_piece hσ hσ1)]
  exact continuous_sum_dom.2 ⟨continuous_outerMap.comp continuous_subtype_val,
    continuous_prod_of_discrete_left.2 fun i => continuous_tubeMap hσ hσ1⟩

/-- The fibres are the orbits of the involution. -/
theorem cover_eq_iff (e e' : space σ p) :
    cover hσ hσ1 p e = cover hσ hσ1 p e' ↔ e' = e ∨ e' = sheetSwap σ p e := by
  obtain ⟨a, rfl⟩ := surjective_piece hσ hσ1 e
  obtain ⟨b, rfl⟩ := surjective_piece hσ hσ1 e'
  rw [cover_piece, cover_piece]
  refine ⟨piece_eq_or_of_piecesMap_eq hσ hσ1, ?_⟩
  rintro (h | h)
  · exact (piecesMap_eq_of_piece_eq hσ hσ1 h).symm
  · rw [sheetSwap_piece] at h
    exact ((piecesMap_eq_of_piece_eq hσ hσ1 h).trans (piecesMap_flip hσ hσ1 a)).symm

theorem surjective_cover : Function.Surjective (cover hσ hσ1 p) := fun X => by
  obtain ⟨x, rfl⟩ := exists_outerMap_eq X
  by_cases hx : x ∈ outerPart σ
  · exact ⟨piece σ p (Sum.inl ⟨x, hx⟩), by rw [cover_piece]; rfl⟩
  · obtain ⟨i, hi⟩ : ∃ i, discRadius σ i x.1 < 1 / 2 := by
      simpa [outerPart] using hx
    have hn := norm_discCoord hσ hσ1 x.1.2 (hi.trans (by norm_num))
    have hz : 2 * discCoord σ i x.1 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, RCLike.norm_ofNat, hn]
      linarith
    obtain ⟨y, hy⟩ := exists_tubeMap_eq hσ hσ1 (p := p) (i := i) (⟨_, hz⟩, x.2)
    refine ⟨piece σ p (Sum.inr (i, y)), ?_⟩
    rw [cover_piece]
    refine hy.trans (congrArg outerMap (Prod.ext (Subtype.ext ?_) rfl))
    show disc σ i (2 * discCoord σ i x.1 / 2) = _
    rw [mul_div_cancel_left₀ _ two_ne_zero, disc_discCoord hσ x.1.2]

theorem half_le_discRadius_iff (i : Fin 3) (t : ℝ) :
    1 / 2 ≤ discRadius σ i (Circle.exp t, 0) ↔
      ∀ k : ℤ, 1 / 2 ≤ |t - bandAngle i + 2 * π * k| := by
  have hmul : (Circle.exp t : ℂ) * conj (bandDirection i : ℂ) =
      (Circle.exp (t - bandAngle i) : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, bandDirection, ← Circle.exp_neg,
      ← Circle.exp_add, sub_eq_add_neg]
  have hc : ‖discCoord σ i ((Circle.exp t : ℂ), 0)‖ =
      |Complex.arg (Circle.exp (t - bandAngle i) : ℂ)| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, discCoord, zero_div]
    simp only [hmul]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, sqrt_sq_eq_abs]
  rw [discRadius_eq_min (Circle.coe_ne_zero _), hc, le_min_iff, and_iff_right (by norm_num)]
  set x := t - bandAngle i
  constructor
  · intro h k
    by_contra hlt
    rw [not_le] at hlt
    have he : Circle.exp (x + 2 * π * k) = Circle.exp x :=
      Circle.exp_eq_exp.2 ⟨k, by ring⟩
    rw [← he, Circle.arg_exp (by linarith [(abs_lt.1 hlt).1, pi_gt_three])
      (by linarith [(abs_lt.1 hlt).2, pi_gt_three])] at h
    linarith
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    have := h m
    rwa [show x + 2 * π * m = Complex.arg (Circle.exp x : ℂ) by rw [hm]; ring] at this

/-- The fixed points go to the branch set. -/
theorem image_cover_fixed : Subtype.val '' (cover hσ hσ1 p '' {e | sheetSwap σ p e = e}) =
    branchSet σ p := by
  ext X
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := surjective_piece hσ hσ1 e
    rw [cover_piece]
    have he' : piece σ p (piecesFlip a) = piece σ p a := (sheetSwap_piece a).symm.trans he
    rcases a with x | ⟨i, x⟩
    · have hx : outerFlip x.1 = x.1 := congrArg Subtype.val (piece_inl_inj he')
      have hs : (x.1.1 : ℂ × ℝ).2 = 0 := by
        have := congrArg (fun q : sphereTwo × Circle => (q.1 : ℂ × ℝ).2) hx
        simp only [outerFlip] at this
        linarith
      have hu : (x.1.2 : ℂ).im = 0 := by
        have := congrArg (fun q : sphereTwo × Circle => (q.2 : ℂ).im) hx
        simp only [outerFlip, Circle.coe_inv_eq_conj, Complex.conj_im] at this
        linarith
      have hre : (x.1.2 : ℂ).re = 1 ∨ (x.1.2 : ℂ).re = -1 := by
        refine sq_eq_one_iff.1 ?_
        have := circle_re_sq_add_im_sq x.1.2
        rw [hu] at this
        linarith
      set t := Complex.arg (x.1.1 : ℂ × ℝ).1
      have hζ : (x.1.1 : ℂ × ℝ).1 = (Circle.exp t : ℂ) := by
        have hn : ‖(x.1.1 : ℂ × ℝ).1‖ = 1 := by
          have h : ‖(x.1.1 : ℂ × ℝ).1‖ ^ 2 + (x.1.1 : ℂ × ℝ).2 ^ 2 = 1 := x.1.1.2
          rw [hs] at h
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
        rw [Circle.coe_exp]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (x.1.1 : ℂ × ℝ).1]
        rw [hn, Complex.ofReal_one, one_mul]
      have hq : (x.1.1 : ℂ × ℝ) = ((Circle.exp t : ℂ), 0) := Prod.ext hζ hs
      refine Or.inl ⟨t, (x.1.2 : ℂ).re, hre, fun i k => ?_, ?_⟩
      · have h := x.2 i
        rw [hq] at h
        exact (half_le_discRadius_iff hσ hσ1 i t).1 h k
      · show outerPoint (x.1.1 : ℂ × ℝ).1 (x.1.1 : ℂ × ℝ).2 _ _ = _
        rw [hζ, hs, hu]
    · have hx : TwoBridgeCover.flip x = x := (piece_inr_inj he').2
      obtain ⟨h1, h2⟩ := (TwoBridgeCover.flip_eq_self_iff x).1 hx
      have ht : (x.1 : ℂ).re ^ 2 ≤ 1 := by
        have := TwoBridgeCover.ball_re_sq_add_im_sq x.1
        rw [h1] at this
        linarith
      obtain ⟨a, ha, hat⟩ :=
        exists_strandHeight_eq (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ht))
      have hε : (x.2 : ℂ).re ^ 2 + (0 : ℝ) ^ 2 = 1 := by
        rw [← h2]
        exact circle_re_sq_add_im_sq x.2
      refine Or.inr ⟨i, (x.2 : ℂ).re, a, sq_eq_one_iff.1 (by linarith), ha, ?_⟩
      exact tubeMap_fixed hσ hσ1 hε ha (Complex.ext (by simp [hat]) (by simp [h1]))
        (TwoBridgeCover.circle_ext (by simp) (by simp [h2]))
  · rintro (⟨t, ε, hε, hk, rfl⟩ | ⟨i, ε, a, hε, ha, rfl⟩)
    · have hε2 : ε ^ 2 + (0 : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hq : ((Circle.exp t : ℂ), (0 : ℝ)) ∈ sphereTwo := by
        show ‖(Circle.exp t : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1
        rw [Circle.norm_coe]
        norm_num
      have hmem : ((⟨_, hq⟩ : sphereTwo), circlePoint ε 0 hε2) ∈ outerPart σ := fun i =>
        (half_le_discRadius_iff hσ hσ1 i t).2 (hk i)
      refine ⟨_, ⟨piece σ p (Sum.inl ⟨_, hmem⟩), ?_, rfl⟩, ?_⟩
      · refine (sheetSwap_piece _).trans (congrArg _ (congrArg Sum.inl (Subtype.ext ?_)))
        refine Prod.ext (Subtype.ext (Prod.ext rfl neg_zero)) (TwoBridgeCover.circle_ext ?_ ?_)
        · exact TwoBridgeCover.circle_inv_re _
        · exact (TwoBridgeCover.circle_inv_im _).trans neg_zero
      · rw [cover_piece]
        rfl
    · have hε2 : ε ^ 2 + (0 : ℝ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hw : (strandHeight a : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, Complex.norm_real]
        exact abs_le.2 (strandHeight_mem_Icc ha)
      refine ⟨_, ⟨piece σ p (Sum.inr (i, ⟨_, hw⟩, circlePoint ε 0 hε2)), ?_, rfl⟩, ?_⟩
      · refine (sheetSwap_piece _).trans (congrArg _ ?_)
        show Sum.inr (i, TwoBridgeCover.flip _) = _
        rw [(TwoBridgeCover.flip_eq_self_iff _).2 ⟨Complex.ofReal_im _, rfl⟩]
      · rw [cover_piece]
        exact tubeMap_fixed hσ hσ1 hε2 ha rfl rfl

end

end Knot.PretzelCover
