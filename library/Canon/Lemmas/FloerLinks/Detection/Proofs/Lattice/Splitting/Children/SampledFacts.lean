/-
Lemmas only: values of a placed sheet round the slab of a fine sampling.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetClose

/-!
# A placed sheet round the slab

In fine samplings the gauge of the map has a bound below on the cubes off the slab, and at a point
in a sector that sees the slab the map has positive real part and small imaginary part, which off
the slab is at least half the width with the sign of the side.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.gauge_off_slab`
* `FloerLinks.Lattice.IsPlacedSheet.values_near_slab`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open FloerLinks.Sampling (point tilt)
open Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- Every sector over the region has an extension. -/
theorem IsPlacedSheet.exists_extensions (hN : 0 < N) (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ G : Vertex → Octant → Space → ℂ, ∀ w o, SameRegion L.sheets c₀ (octantCube w o) →
      ContDiff ℝ ∞ (G w o) ∧ ∀ o' x, SameSector L.sheets w o o' →
        x ∈ closedCube (octantCube w o') → latticeSpace N x ∈ openRegion N L.sheets c₀ →
          G w o (latticeSpace N x) = g (latticeSpace N x) := by
  choose! G hG hGg _ _ _ _ using h.sector
  exact ⟨G, fun w o ho => ⟨hG w o ho, fun o' x hs hx hy =>
    hGg w o ho ⟨mem_biUnion hs ((latticeSpace_mem_octantBox_iff hN).2 hx), hy⟩⟩⟩

/-- A number near one on the circle with a lower bound on the distance from one. -/
theorem lt_normSq_sub_one {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : 3 / 4 * δ ≤ |z.im| ∨ z.re ≤ 1 / 4) : δ ^ 2 / 4 < Complex.normSq (z - 1) := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero]
  rcases h with h | h
  · have := sq_abs z.im
    have := pow_le_pow_left₀ (by positivity) h 2
    nlinarith [mul_self_nonneg (z.re - 1)]
  · nlinarith [mul_self_nonneg z.im]

/-- **The gauge off the slab.**  In fine samplings the gauge is more than a quarter of the square
of the width on every cube off the slab. -/
theorem IsPlacedSheet.gauge_off_slab (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ y ∈ openRegion N L.sheets c₀, ∀ c,
      latticeCoords (N * M) y ∈ closedCube c → c ∉ slabCubes N M L c₀ g R δ l →
        δ ^ 2 / 4 < Complex.normSq (g y - 1) := by
  obtain ⟨Rf, μ, hμ, hfar⟩ := h.exists_farMargin hN
  obtain ⟨G, hG⟩ := h.exists_extensions hN
  refine ⟨max Rf 0 + 6, fun R hR => ⟨min μ 1, lt_min hμ one_pos, fun δ hδ => ?_⟩⟩
  obtain ⟨hδ0, hδlt⟩ := hδ
  rw [lt_min_iff] at hδlt
  refine ⟨1, one_pos, fun _ _ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h.eventually_close hN hac hG R
    (show 0 < δ / 8 by positivity))
  refine ⟨M₀, fun M hMM l _ _ hl y hy c hc hcs => lt_normSq_sub_one hδ0 hδlt.2.le ?_⟩
  obtain ⟨hM, hclose⟩ := hM₀ M hMM
  have hc' : octantCube c (true, true, true) = c := by simp [octantCube]
  rw [← hc'] at hc hcs
  rcases le_or_gt ‖latticeCoords N y‖ (R - 2) with hle | hlt
  swap
  · have hX : latticeSpace N (latticeCoords N y) = y := latticeSpace_latticeCoords hN y
    have := hfar _ (by rwa [hX]) (by linarith [le_max_left Rf 0])
    rw [hX] at this
    exact this.imp (fun hi => by linarith) fun hr => by linarith
  obtain ⟨-, -, -, -, hsec, hvar⟩ := hclose c _ _ y hy hc (by linarith) .refl
  obtain ⟨hreg, heq⟩ := hsec _ .refl
  set X := point (M : ℝ)⁻¹ (octantCube c (true, true, true))
  have hd : ‖X - latticeCoords N y‖ ≤ 2 / M := norm_sub_centre_le hM hc _
  have hM2 : (2 : ℝ) / M ≤ 2 :=
    div_le_self zero_le_two (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM.ne')
  have hXR : ‖X‖ ≤ R := by linarith [norm_le_norm_add_norm_sub' X (latticeCoords N y)]
  obtain ⟨hv, -⟩ := hvar X (hd.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg M)))
  rw [mem_slabCubes hM] at hcs
  change ‖G _ _ (centrePoint N M (octantCube c (true, true, true))) - g y‖ < δ / 8 at hv
  rw [heq] at hv
  have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans hv.le)
  have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hv.le)
  rw [Complex.sub_im] at hi
  rw [Complex.sub_re] at hr
  have ht := abs_le.1 (hl.tilt_le _ hXR)
  by_cases hre : 0 < (g (centrePoint N M (octantCube c (true, true, true)))).re
  swap
  · exact .inr (by linarith)
  have hv' : δ ≤ |sheetValue N M g l (octantCube c (true, true, true))| :=
    not_lt.1 fun hlt => hcs ⟨hreg, hXR, hlt, hre⟩
  rw [sheetValue, le_abs] at hv'
  refine .inl (le_abs.2 (hv'.imp (fun _ => ?_) fun _ => ?_)) <;> linarith

/-- **Values near the slab.**  In fine samplings, at a point in a fine sector that sees the slab
the real part is positive and the imaginary part at most twice the width, and if a cube of the
sector is off the slab it is at least half the width, with the sign of the side of that cube. -/
theorem IsPlacedSheet.values_near_slab (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
      SameSector (L.refined M).sheets v o a → octantCube v a ∈ slabCubes N M L c₀ g R δ l →
        1 / 4 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧ ∀ b, SameSector (L.refined M).sheets v o b →
          octantCube v b ∉ slabCubes N M L c₀ g R δ l →
            δ / 2 ≤ |(g y).im| ∧ (sheetAbove N M g l (octantCube v b) = true ↔ 0 < (g y).im) := by
  obtain ⟨G, hG⟩ := h.exists_extensions hN
  refine ⟨0, fun R _ => ⟨1 / 4, by norm_num, fun δ hδ => ⟨1, one_pos, fun _ _ => ?_⟩⟩⟩
  obtain ⟨hδ0, hδlt⟩ := hδ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h.eventually_close hN hac hG R
    (show 0 < δ / 8 by positivity))
  refine ⟨M₀, fun M hMM l _ _ hl y hy v o a hyo ha hsa => ?_⟩
  obtain ⟨hM, hclose⟩ := hM₀ M hMM
  rw [mem_slabCubes hM] at hsa
  have hd := norm_sub_centre_le hM hyo
  have hM2 : (2 : ℝ) / M ≤ 2 :=
    div_le_self zero_le_two (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM.ne')
  have hyR : ‖latticeCoords N y‖ ≤ R := by
    linarith [hl.norm_le _ hsa, hd a, norm_le_norm_add_norm_sub' (latticeCoords N y)
      (point (M : ℝ)⁻¹ (octantCube v a)), norm_sub_rev (latticeCoords N y)
      (point (M : ℝ)⁻¹ (octantCube v a))]
  obtain ⟨-, -, -, -, hsec, hvar⟩ := hclose v o o y hy hyo hyR .refl
  have hnear : ∀ b, SameSector (L.refined M).sheets v o b →
      |(g (centrePoint N M (octantCube v b))).im - (g y).im| ≤ δ / 8 ∧
        |(g (centrePoint N M (octantCube v b))).re - (g y).re| ≤ δ / 8 := fun b hb => by
    obtain ⟨hv, -⟩ := hvar _ ((hd b).trans
      (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg M)))
    change ‖G _ _ (centrePoint N M (octantCube v b)) - g y‖ < δ / 8 at hv
    rw [(hsec b hb).2] at hv
    exact ⟨(Complex.sub_im _ _).symm ▸ (Complex.abs_im_le_norm _).trans hv.le,
      (Complex.sub_re _ _).symm ▸ (Complex.abs_re_le_norm _).trans hv.le⟩
  obtain ⟨hai, har⟩ := hnear a ha
  have hva := abs_lt.1 hsa.2.2.1
  rw [sheetValue] at hva
  have hta := abs_le.1 (hl.tilt_le _ hsa.2.1)
  rw [abs_le] at hai har
  have hre : 1 / 2 < (g (centrePoint N M (octantCube v a))).re :=
    half_lt_re (h.norm_eq_one _ (latticeSpace_point_mem_openRegion hN hM hsa.1))
      (abs_le.2 ⟨by linarith, by linarith⟩) hsa.2.2.2
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, fun b hb hsb => ?_⟩
  rw [mem_slabCubes hM] at hsb
  obtain ⟨hbr, hbR, hbre, -⟩ := hl.near v a b (ha.symm.trans hb) hsa
  have hvb : δ ≤ |sheetValue N M g l (octantCube v b)| :=
    not_lt.1 fun hlt => hsb ⟨hbr, hbR, hlt, hbre⟩
  obtain ⟨hbi, -⟩ := hnear b hb
  rw [abs_le] at hbi
  have htb := abs_le.1 (hl.tilt_le _ hbR)
  rw [sheetAbove, decide_eq_true_iff]
  rw [sheetValue, le_abs] at hvb
  rw [sheetValue]
  refine ⟨le_abs.2 (hvb.imp (fun _ => ?_) fun _ => ?_), ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;>
    rcases hvb with hvb | hvb <;> linarith

end FloerLinks.Lattice

end
