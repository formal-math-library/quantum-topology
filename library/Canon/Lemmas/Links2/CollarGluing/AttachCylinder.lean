/-
Attaching a cylinder to a manifold along a collar does not change the manifold.
-/
import Canon.Lemmas.Links2.CollarGluing.Basic
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.HalfLineShrink

/-!
# Attaching a cylinder along a collar

Let `W` be a manifold with a collar `k : [0, ∞) × Y → W` of a compact manifold `Y`.  The cylinder
`[0, 1] × Y` is attached to `W` along its bottom `{0} × Y`, by means of `k` and of a collar of the
bottom that is the identity near it.  The result is again `W`: the cylinder moves into the part
`{t ≤ 1}` of the collar `k`, which makes room for it by moving inwards.

## Main definitions

* `Published2.CollarGluing.bottomCollar`: the collar of the bottom of a cylinder.
* `Published2.CollarGluing.attachCylinder`: the gluing data.

## Main results

* `Published2.CollarGluing.exists_diffeomorph_attachCylinder`: a diffeomorphism from the glued
  manifold to `W`.
-/

open Set Function Topology Manifold
open scoped ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W Z Y : Type} [TopologicalSpace W] [ChartedSpace H W]
  [TopologicalSpace Z] [ChartedSpace H Z]
  [TopologicalSpace Y] [ChartedSpace H' Y]

/-- The collar `[0, ∞) × Y → [0, 1] × Y` of the bottom of a cylinder.  It preserves the second
coordinate and is the identity near the bottom. -/
def bottomCollar (p : EuclideanHalfSpace 1 × Y) : Icc (0 : ℝ) 1 × Y :=
  (projIcc 0 1 zero_le_one (SmoothReparam.shrink 1 (halfLineCoord p.1)), p.2)

omit [TopologicalSpace Y] in
/-- The first coordinate of a point of the collar of the bottom. -/
theorem coe_bottomCollar_fst (p : EuclideanHalfSpace 1 × Y) :
    ((bottomCollar p).1 : ℝ) = SmoothReparam.shrink 1 (halfLineCoord p.1) := by
  have h : SmoothReparam.shrink 1 (halfLineCoord p.1) ∈ Icc (0 : ℝ) 1 :=
    ⟨SmoothReparam.shrink_nonneg one_pos (halfLineCoord_nonneg _),
      (SmoothReparam.shrink_lt one_pos _).le⟩
  rw [bottomCollar, projIcc_of_mem zero_le_one h]

/-- The collar of the bottom is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bottomCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (bottomCollar : EuclideanHalfSpace 1 × Y → Icc (0 : ℝ) 1 × Y) := by
  intro q
  obtain ⟨hopen, ψ, hψ, hψφ⟩ := SmoothReparam.exists_contDiffOn_leftInverse
    (SmoothReparam.contDiff_shrink 1) (SmoothReparam.deriv_shrink_pos one_pos)
  refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := Y) isRealCoord_Icc
    (U := univ) (V := range (SmoothReparam.shrink 1)) isOpen_univ hopen
    (φ := SmoothReparam.shrink 1) (ψ := ψ) (SmoothReparam.contDiff_shrink 1).contDiffOn hψ
    (fun t _ ht => ⟨mem_range_self t, SmoothReparam.shrink_nonneg one_pos ht,
      (SmoothReparam.shrink_lt one_pos t).le⟩)
    (fun s hs hs0 => ⟨mem_univ _, ?_⟩) (fun t _ _ => hψφ t) (fun s hs _ => ?_) (p := q) (mem_univ _)
  · obtain ⟨t, rfl⟩ := hs
    rw [hψφ]
    have h := hs0.1
    rw [← SmoothReparam.shrink_zero one_pos] at h
    exact (SmoothReparam.strictMono_shrink one_pos).le_iff_le.1 h
  · obtain ⟨t, rfl⟩ := hs
    rw [hψφ]

omit [TopologicalSpace Y] in
/-- The collar of the bottom is injective. -/
theorem injective_bottomCollar :
    Injective (bottomCollar : EuclideanHalfSpace 1 × Y → Icc (0 : ℝ) 1 × Y) := by
  intro p q h
  refine Prod.ext (halfLine_ext ?_) (show (bottomCollar p).2 = (bottomCollar q).2 by rw [h])
  have h1 : ((bottomCollar p).1 : ℝ) = (bottomCollar q).1 := by rw [h]
  rw [coe_bottomCollar_fst, coe_bottomCollar_fst] at h1
  exact (SmoothReparam.strictMono_shrink one_pos).injective h1

omit [TopologicalSpace Y] in
/-- The collar begins at the bottom. -/
theorem bottomCollar_zero (y : Y) : bottomCollar ((0 : EuclideanHalfSpace 1), y) = (0, y) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_bottomCollar_fst, ← CollarPieces.halfLineMk_zero, halfLineCoord_mk_of_nonneg le_rfl,
    SmoothReparam.shrink_zero one_pos]
  rfl

section Attach

variable [IsManifold I ∞ W] [IsManifold I ∞ Z] [IsManifold J ∞ Y] {k : EuclideanHalfSpace 1 × Y → W}
  (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k) (hi : Injective k)
  (hc : IsClosed (range fun y => k (0, y)))
  (e : (Icc (0 : ℝ) 1 × Y) ≃ₘ^∞⟮(𝓡∂ 1).prod J, I⟯ Z)

/-- The gluing data that attach a cylinder `Z` over `Y` along its bottom to the manifold `W`, by
means of a collar `k` of `Y` in `W`. -/
def attachCylinder : CollarGluing I J W Z Y where
  left := k
  right p := e (bottomCollar p)
  isLocalDiffeomorph_left := hk
  isLocalDiffeomorph_right p :=
    (isLocalDiffeomorph_bottomCollar p).comp I Z (e.isLocalDiffeomorph _)
  injective_left := hi
  injective_right := e.injective.comp injective_bottomCollar
  isClosed_left := hc
  isClosed_right := by
    have h : (range fun y => e (bottomCollar ((0 : EuclideanHalfSpace 1), y))) =
        e '' (Prod.fst ⁻¹' {0}) := by
      ext z
      simp only [bottomCollar_zero, mem_range, mem_image, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨_, rfl, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, by rw [← hp]⟩
    rw [h]
    exact e.toHomeomorph.isClosedMap _ (isClosed_singleton.preimage continuous_fst)

/-- Attaching a cylinder over a compact manifold does not change the manifold `W`: there is a
diffeomorphism from the glued manifold to `W` that is the identity outside the collar and
preserves the second coordinate of the points of the collar and of the cylinder. -/
theorem exists_diffeomorph_attachCylinder [T2Space W] [CompactSpace Y] :
    ∃ f : (attachCylinder hk hi hc e).Space ≃ₘ^∞⟮I, I⟯ W,
      (∀ w ∉ range k, f ((attachCylinder hk hi hc e).inl w) = w) ∧
        (∀ p, ∃ t, f ((attachCylinder hk hi hc e).inl (k p)) = k (t, p.2)) ∧
          ∀ p, f ((attachCylinder hk hi hc e).inr (e p)) = k (halfLineMk (1 - p.1), p.2) := by
  set c := attachCylinder hk hi hc e
  obtain ⟨Φ, hmono, h1, h3⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hΦ0 : Φ 0 = 1 := by rw [h1 0 zero_le_one, zero_add]
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht =>
    (hΦ0.symm ▸ zero_le_one : (0 : ℝ) ≤ Φ 0).trans (hmono.monotone ht)
  let g : Z → EuclideanHalfSpace 1 × Y := fun z =>
    (halfLineMk (1 - ((e.symm z).1 : ℝ)), (e.symm z).2)
  have hge : ∀ p, g (e p) = (halfLineMk (1 - (p.1 : ℝ)), p.2) := fun p => by
    simp [g]
  have hg1 : ∀ z, halfLineCoord (g z).1 = 1 - ((e.symm z).1 : ℝ) := fun z =>
    halfLineCoord_mk_of_nonneg (sub_nonneg.2 (e.symm z).1.2.2)
  have hgi : Injective g := fun z z' h => by
    have h0 := hg1 z
    rw [h, hg1] at h0
    have h1 : ((e.symm z).1 : ℝ) = (e.symm z').1 := by linarith
    have h2 : (g z).2 = (g z').2 := by rw [h]
    exact e.symm.injective (Prod.ext (Subtype.ext h1) h2)
  have hgr : range g = {q | halfLineCoord q.1 ≤ 1} := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      rw [mem_ofPred_eq, hg1]
      linarith [(e.symm z).1.2.1]
    · intro hq
      refine ⟨e (⟨1 - halfLineCoord q.1, sub_nonneg.2 hq,
        sub_le_self _ (halfLineCoord_nonneg _)⟩, q.2), ?_⟩
      rw [hge]
      simp
  have hseam : ∀ y, collarTwist k Φ (k (0, y)) = (k ∘ g) (e (bottomCollar (0, y))) := fun y =>
    (collarTwist_eq_comp_iff hi Φ hmono one_pos hΦ0 hgr _ _).2
      ⟨y, by rw [CollarPieces.halfLineMk_zero], by rw [bottomCollar_zero, hge]; simp⟩
  let f : c.Space → W := GluedSpace.desc (collarTwist k Φ) (k ∘ g) hseam
  have hf : Bijective f := by
    refine ⟨GluedSpace.desc_injective hseam (injective_collarTwist hi hnn hmono.injective.injOn)
      (hi.comp hgi) fun w z h => ?_, GluedSpace.desc_surjective hseam
        (range_collarTwist_union_range_comp hi Φ hmono one_pos hΦ0 hgr)⟩
    obtain ⟨y, rfl, h2⟩ := (collarTwist_eq_comp_iff hi Φ hmono one_pos hΦ0 hgr _ _).1 h
    refine ⟨y, by rw [CollarPieces.halfLineMk_zero], hgi ?_⟩
    show g z = g (e (bottomCollar (0, y)))
    rw [h2, bottomCollar_zero, hge]
    simp
  have hloc : IsLocalDiffeomorph I I ∞ f := by
    refine c.isLocalDiffeomorph_iff.2 ⟨fun w hw => ?_, fun z hz => ?_, fun y => ?_⟩
    · refine isLocalDiffeomorphAt_collarTwist_of_notMem_zero hk hi Φ hmono (hnn 0 le_rfl)
        (R := 1 + 2) h3 ?_
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      refine hw ⟨y, ?_⟩
      have : t = 0 := by
        rw [← halfLineMk_coord t, show halfLineCoord t = 0 from ht, CollarPieces.halfLineMk_zero]
      rw [this]
      rfl
    · have hz' : 0 < ((e.symm z).1 : ℝ) := by
        refine lt_of_le_of_ne (e.symm z).1.2.1 fun h => hz ⟨(e.symm z).2, ?_⟩
        show e (bottomCollar (0, (e.symm z).2)) = z
        rw [bottomCollar_zero, show ((0 : Icc (0 : ℝ) 1), (e.symm z).2) = e.symm z from
          Prod.ext (Subtype.ext h) rfl, e.apply_symm_apply]
      have hp := isRealCoord_Icc.isLocalDiffeomorphAt_prod (I := J) (N := Y) isRealCoord_halfLine
        (U := Ioi 0) (V := Iio 1) isOpen_Ioi isOpen_Iio (φ := fun s => 1 - s) (ψ := fun t => 1 - t)
        (contDiff_const.sub contDiff_id).contDiffOn (contDiff_const.sub contDiff_id).contDiffOn
        (fun t ht ht' => ⟨show (1 : ℝ) - t < 1 from sub_lt_self _ ht, sub_nonneg.2 ht'.2⟩)
        (fun s hs hs' => ⟨show (0 : ℝ) < 1 - s from sub_pos.2 hs, sub_nonneg.2 (le_of_lt hs),
          sub_le_self _ hs'⟩)
        (fun t _ _ => sub_sub_cancel _ _) (fun s _ _ => sub_sub_cancel _ _) (p := e.symm z) hz'
      exact ((e.symm.isLocalDiffeomorph z).comp _ _ hp).comp I W (hk _)
    · have hp := isLocalDiffeomorphAt_prod_halfLineMk_sub (J := J) (N := Y) (a := 1) (p := (0, y))
        one_pos
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hp.comp I W (hk _)) ?_
      have hn : {p : ℝ × Y | |p.1| < 1 / 4} ∈ 𝓝 ((0 : ℝ), y) :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds (by simp)
      filter_upwards [hn] with p hp
      obtain ⟨s, y'⟩ := p
      have hs : |s| < 1 / 4 := hp
      rcases le_total s 0 with h | h
      · rw [comp_apply, comp_apply, c.bicollar_of_nonpos h]
        show _ = collarTwist k Φ (k (halfLineMk (-s), y'))
        rw [collarTwist_apply hi, halfLineMap_mk Φ (neg_nonneg.2 h),
          h1 (-s) (by linarith [(abs_lt.1 hs).1]), neg_add_eq_sub]
      · rw [comp_apply, comp_apply, c.bicollar_of_nonneg h]
        show _ = k (g (e (bottomCollar (halfLineMk s, y'))))
        rw [hge, coe_bottomCollar_fst, halfLineCoord_mk_of_nonneg h,
          SmoothReparam.shrink_of_le one_pos (abs_lt.1 hs).2.le]
        rfl
  refine ⟨hloc.diffeomorphOfBijective hf, fun w hw => collarTwist_of_notMem_range hw _,
    fun p => ⟨_, collarTwist_apply hi _ p⟩, fun p => congrArg k (hge p)⟩

end Attach

end Published2.CollarGluing
