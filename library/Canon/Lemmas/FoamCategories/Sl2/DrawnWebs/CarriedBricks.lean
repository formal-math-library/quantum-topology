/-
Drawn webs are carried onto brick webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Stacking
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Tilted
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.WebSegments

/-!
# Drawn webs are brick webs

A web drawn by layers is made of the same edges as the web given by the heights of some bricks, and
the thicknesses and directions agree on the lines between the layers.  So they agree everywhere.

* `FoamCat.Sl2.IsDrawnBy.isCarried`: **the drawn web is carried onto the brick web.**
-/

open Set Skein Skein.PlanarWebSignature

noncomputable section

namespace FoamCat.Sl2

variable {s t : List webSignature.Colour} {d : List webSignature.Layer} {Y X : ℤ → ℤ}
  {η θ : ℝ ≃o ℝ} {W : ℤ → ℤ → ℤ} {φ : ℂ ≃ₜ ℂ}

/-- From the plane of a drawn web to the plane of the bricks. -/
def toBricks (φ : ℂ ≃ₜ ℂ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Complex.equivRealProdCLM.toHomeomorph.symm.trans φ.symm).trans tilt.symm

/-- The homeomorphism in the other direction. -/
theorem toBricks_eq_iff {p q : ℝ × ℝ} : toBricks φ p = q ↔ φ (tilt q) = ⟨p.1, p.2⟩ := by
  change tilt.symm (φ.symm ⟨p.1, p.2⟩) = q ↔ _
  rw [Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq, eq_comm]

/-- Every line between two layers, or across the ends, comes from a line that crosses a row of
bricks. -/
theorem IsDrawnBy.exists_line (h : IsDrawnBy s t d Y X η θ W φ) (hd : webSignature.IsWeb s t d)
    (hX : StrictMono X) (hθ : ∀ k : ℤ, θ (X k) = k) (L : ℤ) :
    ∃ (N : ℤ) (Z : ℤ → ℤ) (ζ : ℝ ≃o ℝ), StrictMono Z ∧ (∀ k : ℤ, ζ (Z k) = k) ∧
      W N = level Z (wordLabels (levelWord s d (min L.toNat d.length))) ∧
      ∀ z, ((2 * N : ℝ) ≤ z.im ↔ 2 * (L - d.length : ℝ) ≤ (φ z).im) ∧
        (z.im = 2 * N → φ z = ⟨ζ z.re, 2 * (L - d.length)⟩) := by
  rcases lt_or_ge L d.length with hL | hL
  · obtain ⟨N, -, Z, ζ, h₁, h₂, h₃, h₄⟩ := h.line L hL
    exact ⟨N, Z, ζ, h₁, h₂, by rwa [min_eq_left (by omega)], h₄⟩
  · refine ⟨L - d.length, X, θ, hX, hθ, ?_, fun z => ?_⟩
    · rw [min_eq_right (by omega), levelWord_length hd, h.top _ (by omega)]
    · have h0 : (0 : ℝ) ≤ L - d.length := by
        rw [sub_nonneg]
        exact_mod_cast hL
      push_cast
      refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, fun h' => ?_⟩
      · rwa [h.of_ge z (by linarith)]
      · rwa [h.of_ge z ((le_im_iff h.of_ge).1 (by linarith))] at h'
      · rw [h.of_ge z (by linarith), h']

/-- The heights of the vertices of a drawn web are integers. -/
theorem exists_im_eq_of_mem_nodes {z : ℂ} (hz : z ∈ nodes d) : ∃ N : ℤ, z.im = N := by
  obtain ⟨j, x, -, -, h⟩ := mem_foldl_iff _ |>.1 hz
  refine ⟨2 * (j - d.length) + 1, ?_⟩
  have := congrArg Complex.im h
  simp [piecePoint] at this
  push_cast
  linarith

/-- **A drawn web is carried onto the brick web** by which it is drawn. -/
theorem IsDrawnBy.isCarried (h : IsDrawnBy s t d Y X η θ W φ) (hd : webSignature.IsWeb s t d)
    (hX : StrictMono X) (hθ : ∀ k : ℤ, θ (X k) = k) :
    IsCarried (toBricks φ) (webSegments s d) (brickSegments fun p => W p.2 p.1) := by
  have hS := isEmbedded_webSegments s d
  have hS' := isEmbedded_brickSegments fun p => W p.2 p.1
  have hφ (p : ℝ × ℝ) : toBricks φ p ∈ (brickSegments fun p => W p.2 p.1).support ↔
      p ∈ (webSegments s d).support := by
    rw [← tilt.injective.mem_set_image, tilt_image_support, ← h.mem_iff, toBricks_eq_iff.1 rfl,
      mem_planeDrawing_iff_mem_support hd]
  refine isCarried_of_follows hS hS' hφ fun e f σ a b ha hab hb hf => ?_
  have h₁ : ContinuousOn (fun u => toBricks φ ((webSegments s d).point e u)) (Icc 0 1) :=
    ((toBricks φ).continuous.comp AffineMap.lineMap_continuous).continuousOn
  have h₂ : InjOn (fun u => toBricks φ ((webSegments s d).point e u)) (Icc 0 1) :=
    ((toBricks φ).injective.comp (hS.point_injective e)).injOn
  have h₃ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : toBricks φ ((webSegments s d).point e u) ∈
      (brickSegments fun p => W p.2 p.1).support :=
    (hφ _).2 (mem_iUnion.2 ⟨e, ThickSegments.mem_carrier.2 ⟨u, hu, rfl⟩⟩)
  -- inside a half layer there are no vertices
  have h₄ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : (brickSegments fun p => W p.2 p.1).IsStrandPoint
      (toBricks φ ((webSegments s d).point e u)) := by
    rw [isStrandPoint_brickSegments_iff (h₃ u (Ioo_subset_Icc_self hu)),
      ← tilt.injective.mem_set_image, tilt_image_brickVertices, ← h.mem_nodes_iff,
      toBricks_eq_iff.1 rfl]
    intro hn
    obtain ⟨N, hN⟩ := exists_im_eq_of_mem_nodes hn
    exact snd_point_ne_intCast hu N hN
  -- the segment of the brick web on the line
  obtain ⟨N, Z, ζ, hZ, hζ, hN, hl⟩ := h.exists_line hd hX hθ e.1.1
  have hc : (wordLabels (levelWord s d (min e.1.1.toNat d.length)))[e.1.2.1]? =
      some (strandColour s d e.1.1 e.1.2.1) := by
    rw [strandColour, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      rw [length_wordLabels]; exact strandColour_ne_zero_iff.1 e.2), Option.getD_some]
  have hj := level_sub hZ hc
  rw [← hN] at hj
  obtain ⟨f₀, hk, hp, hu⟩ := exists_index_line (W := fun p => W p.2 p.1) (i := Z e.1.2.1) (N := N)
    fun h' => e.2 (by rw [← hj]; exact sub_eq_zero.2 h'.symm)
  have hlt : W N (Z e.1.2.1 - 1) < W N (Z e.1.2.1) ↔ 0 < strandColour s d e.1.1 e.1.2.1 := by
    rw [← hj, sub_pos]
  have hle (z : ℂ) (hz : (φ z).im ≤ 2 * (e.1.1 - d.length)) : z.im ≤ 2 * N := by
    by_contra! h'
    have h₅ : φ ⟨ζ.symm (φ z).re, 2 * N⟩ = φ z := ((hl _).2 rfl).trans
      (Complex.ext (ζ.apply_symm_apply _) (((hl z).1.1 h'.le).antisymm hz))
    rw [← φ.injective h₅] at h'
    exact h'.false
  have h₀ : toBricks φ (halfStrand d e.1 0) = tilt.symm ⟨Z e.1.2.1, 2 * N⟩ := by
    rw [toBricks_eq_iff, Homeomorph.apply_symm_apply, (hl _).2 rfl]
    refine Complex.ext ?_ ?_
    · simpa [halfStrand] using hζ e.1.2.1
    · simp [halfStrand]
  have hmid : (brickSegments fun p => W p.2 p.1).point f₀ (1 / 2) =
      tilt.symm ⟨Z e.1.2.1, 2 * N⟩ := by
    rw [Homeomorph.eq_symm_apply, hp]
    simp
  -- the two sides of the line
  have hside (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (r : ℝ)
      (hr : (brickSegments fun p => W p.2 p.1).point f₀ r =
        toBricks φ ((webSegments s d).point e u)) :
      if decide (0 < strandColour s d e.1.1 e.1.2.1) = e.1.2.2 then r ≤ 1 / 2 else 1 / 2 ≤ r := by
    have h₅ := hp r
    rw [hr] at h₅
    have h₆ := toBricks_eq_iff.1 (rfl : toBricks φ ((webSegments s d).point e u) = _)
    rw [h₅] at h₆
    obtain ⟨y, h0, hy⟩ : ∃ y ≥ (0 : ℝ), (webSegments s d).point e u = halfStrand d e.1 y := by
      rw [point_webSegments]
      split_ifs
      exacts [⟨_, by linarith [hu.2], rfl⟩, ⟨u, hu.1, rfl⟩]
    rw [hy] at h₆
    have h₇ := congrArg Complex.im h₆
    simp only [hlt] at h₆ h₇
    cases hρ : e.1.2.2 <;> simp only [halfStrand, hρ, cond_true, cond_false] at h₇
    · have h₈ := hle _ (h₇.trans_le (by linarith))
      simp only at h₈
      by_cases h₉ : 0 < strandColour s d e.1.1 e.1.2.1 <;>
        simp only [h₉, if_true, if_false] at h₈ <;> simp [h₉] <;> linarith
    · have h₈ := (hl _).1.2 ((by linarith : _ ≤ _).trans_eq h₇.symm)
      simp only at h₈
      by_cases h₉ : 0 < strandColour s d e.1.1 e.1.2.1 <;>
        simp only [h₉, if_true, if_false] at h₈ <;> simp [h₉] <;> linarith
  have hk' : (brickSegments fun p => W p.2 p.1).thickness f₀ = (webSegments s d).thickness e :=
    hk.trans (congrArg _ hj)
  have hx : halfStrand d e.1 0 = (webSegments s d).point e
      (if decide (0 < strandColour s d e.1.1 e.1.2.1) = e.1.2.2 then 1 else 0) := by
    rw [point_webSegments]
    split_ifs
    · rw [sub_self]
    · rfl
  rw [hx] at h₀
  obtain ⟨a', b', ha', hab', hb', hf'⟩ := hS'.exists_follows_forwards h₁ h₂ h₃
    (hmid.trans h₀.symm) (fun g hg => hu g (h₀ ▸ hg)) (by
      split_ifs with hρ
      · exact .inr ⟨rfl, fun u hu r hr => by simpa only [hρ, if_true] using hside u hu r hr⟩
      · exact .inl ⟨rfl, fun u hu r hr => by simpa only [hρ, if_false] using hside u hu r hr⟩)
  obtain ⟨h₅, h₆⟩ := hS'.follows_eq h₁ h₂ h₃ h₄ hf' hf ha' hab' hb' ha hab hb
  exact ⟨h₅.symm.trans hk', h₆.symm⟩

end FoamCat.Sl2
