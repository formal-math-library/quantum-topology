/-
The window facts round the slab of a fine sampling.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledStraight
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Signs
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabHeight
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabWindow

/-!
# The window round a slab holds

In fine samplings the height of the slab has the window facts: the values of the map round the
slab bound it and give its sides, an axis along which the imaginary part is steep keeps the height
of the region and crosses the slab's sides inward, and at the sutures the map is straight.

## Main results

* `FloerLinks.Lattice.slabWindowsHold`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

section Window

/-- A vector is the sum of its components. -/
theorem sum_axis_smul (w : Space) :
    w = ∑ q ∈ planes, w (axisIndex q) • EuclideanSpace.single (axisIndex q) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [planes, axisIndex]

variable {N M : ℕ} {L : Layout} {c₀ : Vertex} {g : Space → ℂ} {R δ κ : ℝ}
  {l : ℝ × (Fin 3 → ℝ)} {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
  {u : SphereThree → ℝ}

/-- In the window the values of the map round the slab. -/
theorem slab_values
    (hval : ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
      SameSector (L.refined M).sheets v o a → octantCube v a ∈ (slabCubes N M L c₀ g R δ l) →
        1 / 4 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧ ∀ b, SameSector (L.refined M).sheets v o b →
          octantCube v b ∉ (slabCubes N M L c₀ g R δ l) →
            δ / 2 ≤ |(g y).im| ∧ ((sheetAbove N M g l) (octantCube v b) = true ↔ 0 < (g y).im))
    (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : ∀ w, IsAcuteAt (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets w)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets ↑(slabCubes
          N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16)
    {y : Space} (hy : 0 ≤ u (Canon.toSphereThree y)) :
    0 ≤ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) ∧ 0 < (g y).re ∧
        |(g y).im| ≤ 2 * δ ∧
      (0 < u (Canon.toSphereThree y) →
          0 < (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y)) := by
  rw [hu, sub_nonneg] at hy
  obtain ⟨hc, he⟩ := slabHeight_local hκ hκ₁ hac' hy
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hκ' : 0 < κ / M := by positivity
  have hκM : κ / M * M = κ := div_mul_cancel₀ _ hM'.ne'
  have hκ'₁ : κ / M ≤ 1 := (div_le_self hκ.le (by exact_mod_cast hM)).trans hκ₁
  have hle : sectorValue (N * M) κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g
      l)).sheets (vertexNear (N * M) y) (octantOf (N * M) y) y ≤
      sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) y :=
          sectorFun_le_of_subset Layout.subset_split
  have href := sectorValue_refine (c₀ := c₀) (isExtension_refined (L := L) hM) hac hκ'
    (hκM.trans_le hκ₁) (y := y) (N := N) (.inr rfl)
  rw [hκM] at href
  have hH : 0 ≤ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) := by
    have : Canon.toSphereThree y ∈ {x | 0 ≤ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) x} := by
      rw [setOf_roundedHeight_nonneg hκ' hκ'₁ hac, toSphereThree_mem_roundedSide_iff hac hκ' hκ'₁]
      exact ⟨coarseCube_cubeOf hM y ▸ ((mem_slabCubes hM).1 hc).1,
        by rw [← href.eq_of_nhds]; linarith⟩
    exact this
  obtain ⟨hyR, hU, hloc⟩ := roundedHeight_local hM hκ hκ₁ hac hH
  obtain ⟨hre, him, -⟩ :=
    hval y hyR (vertexNear (N * M) y) (octantOf (N * M) y) (octantOf (N * M) y)
        (mem_closedCube_cubeOf _ _) .refl hc
  refine ⟨hH, (by norm_num : (0 : ℝ) < 1 / 4).trans hre, him, fun hpos => ?_⟩
  rw [hu] at hpos
  rw [hloc.eq_of_nhds]
  linarith

/-- The differential of the height of the region in the refined lattice. -/
theorem spaceDeriv_roundedHeight (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) {y : Space} (hH : 0 ≤
        (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y)) :
    spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y =
        fderiv ℝ (sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N *
        M) y)) y := by
  obtain ⟨-, -, hloc⟩ := roundedHeight_local hM hκ hκ₁ hac hH
  rw [spaceDeriv, hloc.fderiv_eq, fderiv_sub_const]

/-- Beyond twice the width no cube of the sector is in the slab. -/
theorem slab_still
    (hval : ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
      SameSector (L.refined M).sheets v o a → octantCube v a ∈ (slabCubes N M L c₀ g R δ l) →
        1 / 4 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧ ∀ b, SameSector (L.refined M).sheets v o b →
          octantCube v b ∉ (slabCubes N M L c₀ g R δ l) →
            δ / 2 ≤ |(g y).im| ∧ ((sheetAbove N M g l) (octantCube v b) = true ↔ 0 < (g y).im))
    (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : ∀ w, IsAcuteAt (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets w)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets ↑(slabCubes
          N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16)
    {y : Space} (hy : y ∈ slabWindow g δ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀)) (him : 2 * δ
        < |(g y).im|) :
    spaceDeriv u y = 0 := by
  obtain ⟨hyR, hU, -⟩ := roundedHeight_local hM hκ hκ₁ hac hy.1
  exact fderiv_slab_eq_zero hκ hκ₁ hac' hu
    (show IsNear (vertexNear (N * M) y) (latticeCoords (N * M) y) from isNear_nearestVertex _) (by
        linarith)
    fun b hb hs =>
    him.not_ge (hval y hyR (vertexNear (N * M) y) (octantOf (N * M) y) b (mem_closedCube_cubeOf _
        _) hb hs).2.1

/-- Along each axis the height of the slab does not move against that of the region. -/
theorem slab_follows (hl : IsGoodSampling N M L c₀ g R δ l) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hac' : ∀ w,
        IsAcuteAt (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets w)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets ↑(slabCubes
          N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16)
    {y : Space} (hy : 0 ≤ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y)) (p :
        Plane) :
    0 ≤ spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y (EuclideanSpace.single (axisIndex
        p) 1) *
      spaceDeriv u y (EuclideanSpace.single (axisIndex p) 1) := by
  obtain ⟨-, hU, -⟩ := roundedHeight_local hl.pos hκ hκ₁ hac hy
  rw [spaceDeriv_roundedHeight hl.pos hκ hκ₁ hac hy]
  by_cases hq : (∃ b r, SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y)
      b ∧ IsExposed (L.refined M).sheets (vertexNear (N * M) y) b r) →
      ¬OnCoarse M (vertexNear (N * M) y) p
  · rw [fderiv_sectorValue_axis_free hl.pos hac hq, zero_mul]
  · push Not at hq
    obtain ⟨hexp, hp⟩ := hq
    obtain ⟨k, hk, hd⟩ := exists_spaceSlope_coarse hl.pos hκ hκ₁ hac hac' (hl.unate _) (hl.line _)
      hu (show IsNear (vertexNear (N * M) y) (latticeCoords (N * M) y) from isNear_nearestVertex _)
      (show 7 / 8 < _ by linarith [hU]) hexp
    rw [show spaceDeriv u y _ = _ from hd p hp, mul_comm k, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) hk

/-- A vector keeps the height of the region and moves the map. -/
theorem slab_regular {m : ℝ} (hm : 0 < m)
    (haxis : ∀ y ∈ openRegion N L.sheets c₀, 0 < (g y).re → |(g y).im| ≤ 4 * δ → ∀ v o,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
        ∃ q, m ≤ |imPartial g y q| ∧
          ((∃ a p, SameSector (L.refined M).sheets v o a ∧
              IsExposed (L.refined M).sheets v a p) → ¬OnCoarse M v q) ∧
          ∀ b, SameSector (L.refined M).sheets v o b →
              SameSector (L.refined M).sheets v o (b.flip q) →
            octantCube v b ∈ (slabCubes N M L c₀ g R δ l) →
                octantCube v (b.flip q) ∉ (slabCubes N M L c₀ g R δ l) →
              ((sheetAbove N M g l) (octantCube v (b.flip q)) = true ↔
                ((b.flip q).side q = true ↔ 0 < imPartial g y q)))
    (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt L.sheets w)
    {y : Space} (hy : y ∈ slabWindow g δ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀)) :
    ∃ Z, spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y Z = 0 ∧
        fderiv ℝ (fun z => (g z).im) y Z ≠ 0 := by
  obtain ⟨hH, hre, him⟩ := hy
  obtain ⟨hyR, -, -⟩ := roundedHeight_local hM hκ hκ₁ hac hH
  obtain ⟨q, hbig, hq, -⟩ := haxis y hyR hre him (vertexNear (N * M) y) (octantOf (N * M) y)
      (mem_closedCube_cubeOf _ _)
  refine ⟨EuclideanSpace.single (axisIndex q) 1, ?_,
    fun h => (abs_pos.1 (hm.trans_le hbig)) h⟩
  rw [spaceDeriv_roundedHeight hM hκ hκ₁ hac hH, fderiv_sectorValue_axis_free hM hac hq]

/-- Outside the slab a vector keeps the height, moves to the middle and does not lower the height
of the slab. -/
theorem slab_band {m : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hval : ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
      SameSector (L.refined M).sheets v o a → octantCube v a ∈ (slabCubes N M L c₀ g R δ l) →
        1 / 4 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧ ∀ b, SameSector (L.refined M).sheets v o b →
          octantCube v b ∉ (slabCubes N M L c₀ g R δ l) →
            δ / 2 ≤ |(g y).im| ∧ ((sheetAbove N M g l) (octantCube v b) = true ↔ 0 < (g y).im))
    (hgauge : ∀ y ∈ openRegion N L.sheets c₀, ∀ c,
      latticeCoords (N * M) y ∈ closedCube c → c ∉ (slabCubes N M L c₀ g R δ l) →
          δ ^ 2 / 4 < Complex.normSq (g y - 1))
    (haxis : ∀ y ∈ openRegion N L.sheets c₀, 0 < (g y).re → |(g y).im| ≤ 4 * δ → ∀ v o,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
        ∃ q, m ≤ |imPartial g y q| ∧
          ((∃ a p, SameSector (L.refined M).sheets v o a ∧
              IsExposed (L.refined M).sheets v a p) → ¬OnCoarse M v q) ∧
          ∀ b, SameSector (L.refined M).sheets v o b →
              SameSector (L.refined M).sheets v o (b.flip q) →
            octantCube v b ∈ (slabCubes N M L c₀ g R δ l) →
                octantCube v (b.flip q) ∉ (slabCubes N M L c₀ g R δ l) →
              ((sheetAbove N M g l) (octantCube v (b.flip q)) = true ↔
                ((b.flip q).side q = true ↔ 0 < imPartial g y q)))
    (hnorm : ∀ y ∈ openRegion N L.sheets c₀, ‖g y‖ = 1)
    (hl : IsGoodSampling N M L c₀ g R δ l) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hac' : ∀ w,
        IsAcuteAt (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets w)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets ↑(slabCubes
          N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16)
    {y : Space} (hy : y ∈ slabWindow g δ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀)) (hu0 : u
        (Canon.toSphereThree y) ≤ 0)
    (hH0 : 0 < (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y)) :
    δ / 4 ≤ |(g y).im| ∧ ∃ Z, 0 ≤ spaceDeriv u y Z ∧
        spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y Z = 0 ∧
      (g y).im * fderiv ℝ (fun z => (g z).im) y Z < 0 := by
  obtain ⟨hH, hre, him⟩ := hy
  obtain ⟨hyR, hU, hloc⟩ := roundedHeight_local hl.pos hκ hκ₁ hac hH
  have hn : IsNear (vertexNear (N * M) y) (latticeCoords (N * M) y) := isNear_nearestVertex _
  have hyo : latticeCoords (N * M) y ∈
      closedCube (octantCube (vertexNear (N * M) y) (octantOf (N * M) y)) :=
    mem_closedCube_cubeOf _ _
  have hU78 : 7 / 8 < sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) y) (octantOf
      (N * M) y) y := by linarith
  obtain ⟨q, hbig, hq, hside⟩ := haxis y hyR hre him (vertexNear (N * M) y) (octantOf (N * M) y) hyo
  set p := imPartial g y q
  have hp : p ≠ 0 := abs_pos.1 (hm.trans_le hbig)
  have hlow : δ / 4 ≤ |(g y).im| ∧
      ∀ a, SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) a →
      octantCube (vertexNear (N * M) y) a ∈ (slabCubes N M L c₀ g R δ l) →
      ∀ b, SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) b →
          octantCube (vertexNear (N * M) y) b ∉ (slabCubes N M L c₀ g R δ l) →
        ((sheetAbove N M g l) (octantCube (vertexNear (N * M) y) b) = true ↔ 0 < (g y).im) := by
    refine ⟨?_, fun a ha hsa b hb hsb => ((hval y hyR _ _ a hyo ha hsa).2.2 b hb hsb).2⟩
    by_cases ho : octantCube (vertexNear (N * M) y) (octantOf (N * M) y) ∈
        (slabCubes N M L c₀ g R δ l)
    · by_cases hoff : ∃ b, SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M)
          y) b ∧ octantCube (vertexNear (N * M) y) b ∉ (slabCubes N M L c₀ g R δ l)
      · obtain ⟨b, hb, hsb⟩ := hoff
        linarith [((hval y hyR _ _ _ hyo .refl ho).2.2 b hb hsb).1]
      · push Not at hoff
        exfalso
        have hall : ∀ b, SameSector (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g
            l)).sheets (vertexNear (N * M) y) (octantOf (N * M) y) b ↔
            SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) b :=
            fun b =>
          (Layout.sameSector_split_iff hl.pos ((hac _).refine hl.pos (Layout.mem_refined hl.pos))
            (hl.unate _) (hl.line _)).trans
            ⟨And.left, fun h => ⟨h, iff_of_true (hoff b h) ho⟩⟩
        have heq : sectorValue (N * M) κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g
            l)).sheets (vertexNear (N * M) y) (octantOf (N * M) y) y =
            sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y)
                y := by
          rw [sectorValue, sectorValue, sectorFun, sectorFun]
          exact Finset.sum_congr (Finset.ext fun b => by simp only [mem_sector, hall])
            fun _ _ => rfl
        rw [hu, overlapFun_slab_of_mem hl.pos hκ hκ₁ hac hac' (hl.unate _) (hl.line _) hn hU78.le
          .refl ho, heq, cutoff_of_ge hU78.le, mul_one] at hu0
        rw [hloc.eq_of_nhds] at hH0
        linarith
    · have h₁ := (hgauge y hyR _ hyo ho).trans_le
        (Canon.Sutured.normSq_sub_one_le_two_mul (hnorm y hyR) hre.le)
      have h₂ := sq_abs (g y).im
      nlinarith [abs_nonneg (g y).im]
  refine ⟨hlow.1, ?_⟩
  have him0 : (g y).im ≠ 0 := fun h => by
    have := hlow.1
    rw [h, abs_zero] at this
    linarith
  obtain ⟨r, hr, hrp⟩ : ∃ r : ℝ, (r = 1 ↔ ¬(0 < (g y).im ↔ 0 < p)) ∧ (r = 1 ∨ r = -1) := by
    by_cases h : 0 < (g y).im ↔ 0 < p
    · exact ⟨-1, by norm_num [h], .inr rfl⟩
    · exact ⟨1, by simp [h], .inl rfl⟩
  refine ⟨r • EuclideanSpace.single (axisIndex q) 1, ?_, ?_, ?_⟩
  rotate_left
  · rw [spaceDeriv_roundedHeight hl.pos hκ hκ₁ hac hH, map_smul,
      fderiv_sectorValue_axis_free hl.pos hac hq, smul_zero]
  · rw [map_smul, show fderiv ℝ (fun z => (g z).im) y _ = p from rfl, smul_eq_mul]
    rcases lt_or_gt_of_ne him0 with hi | hi <;> rcases lt_or_gt_of_ne hp with hp' | hp' <;>
      rcases hrp with rfl | rfl <;>
      simp [hi, hp', hi.not_gt, hp'.not_gt] at hr ⊢ <;> nlinarith
  by_cases hsee : ∃ a, SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y)
      a ∧ octantCube (vertexNear (N * M) y) a ∈ (slabCubes N M L c₀ g R δ l)
  swap
  · push Not at hsee
    rw [spaceDeriv, fderiv_slab_eq_zero hκ hκ₁ hac' hu hn hU78 hsee]
    simp
  obtain ⟨a, ha, hsa⟩ := hsee
  obtain ⟨k, hk, hd⟩ :=
    exists_slope_slab hl.pos hκ hκ₁ hac hac' (hl.unate _) (hl.line _) hu hn hU78 ha hsa
  obtain ⟨d, hdir⟩ := (hac' (vertexNear (N * M) y)).exists_direction a
  rw [spaceDeriv, hd, smul_apply, smul_eq_mul, fderiv_sectorValue]
  refine mul_nonneg hk (fderiv_sectorFun_nonneg_of_inward hdir fun s => ?_)
  rcases eq_or_ne s q with rfl | hs
  swap
  · rw [show pointCoord s (κ⁻¹ • latticeCoords (N * M)
        (r • EuclideanSpace.single (axisIndex q) (1 : ℝ))) = 0 by
      cases s <;> cases q <;> simp [axisIndex, latticeCoords, pointCoord] at hs ⊢, zero_mul]
  rw [show pointCoord s (κ⁻¹ • latticeCoords (N * M)
      (r • EuclideanSpace.single (axisIndex s) (1 : ℝ))) = κ⁻¹ * (r * ((N * M : ℕ) : ℝ)) by
    cases s <;> simp [axisIndex, latticeCoords, pointCoord]]
  by_cases hd0 : d s = 0
  · simp [hd0]
  obtain ⟨b, hb, he⟩ : ∃ b,
      SameSector (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets (vertexNear
      (N * M) y) a b ∧ IsExposed (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g
      l)).sheets (vertexNear (N * M) y) b s := by
    by_contra! hno
    exact hd0 ((hdir.1 s).2 hno)
  have hb₀ : SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) b :=
      ha.trans (hb.of_subset Layout.subset_split)
  have hbs : octantCube (vertexNear (N * M) y) b ∈ (slabCubes N M L c₀ g R δ l) :=
    (Layout.mem_slab_iff_of_sameRegion hb.sameRegion).2 hsa
  have hne : ¬IsExposed (L.refined M).sheets (vertexNear (N * M) y) b s := fun h =>
    hq ⟨b, s, hb₀, h⟩ (Layout.onCoarse_of_isExposed hl.pos h)
  have hfs : octantCube (vertexNear (N * M) y) (b.flip s) ∉ (slabCubes N M L c₀ g R δ l) := fun h =>
    (Layout.mem_slab_flip_iff he hne).1 h hbs
  have hfb : SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) (b.flip s)
      := hb₀.trans (SameSector.flip hne)
  have hiff := (hlow.2 a ha hsa _ hfb hfs).symm.trans (hside b hb₀ hfb hbs hfs)
  rw [Octant.side_flip_self] at hiff
  have hneg : r * (d s : ℝ) ≤ 0 := by
    rw [hdir.2 b s hb he]
    cases hbside : b.side s <;> simp [hbside] at hiff ⊢
    · rcases hrp with rfl | rfl
      · exact absurd hiff (hr.1 rfl)
      · norm_num
    · rcases hrp with rfl | rfl
      · norm_num
      · exact absurd (hr.2 fun h => by rcases lt_or_gt_of_ne hp with h' | h' <;>
          simp [hiff, h', h'.le, h'.not_gt, h'.not_ge] at h) (by norm_num)
  have hfac : 0 ≤ κ⁻¹ * ((N * M : ℕ) : ℝ) := mul_nonneg (inv_pos.2 hκ).le (Nat.cast_nonneg _)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hfac hneg]

/-- At an edge point the suture function of the model has the sign of faces of one sign. -/
theorem sign_of_isPureAt (hN : 0 < N) (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hmodel : IsModel N (κ / M) L c₀ P e) {y : Space}
    (hy : (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) = 0) {b : Bool}
    (hpure : IsPureAt N (κ / M) L y b ∨ IsPureAt (N * M) κ (L.refined M) y b) :
    if b = true then P.sign (e.symm (Canon.toSphereThree y)) < 0
      else 0 < P.sign (e.symm (Canon.toSphereThree y)) := by
  have hκ' : 0 < κ / M := by have := Nat.cast_pos (α := ℝ).2 hM; positivity
  have hκM : κ / M * M = κ := div_mul_cancel₀ _ (Nat.cast_pos (α := ℝ).2 hM).ne'
  have hp : IsPureAt N (κ / M) L y b := hpure.elim id fun h => by
    refine (isPureAt_refine_iff (c₀ := c₀) (isExtension_refined (L := L) hM) hac hκ'
      (hκM.trans_le hκ₁) (.inr rfl) b).1 ?_
    rwa [hκM]
  obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e '' P.edge := by
    rw [hmodel.edge, frontier_roundedSide_eq hN hκ' hmodel.le_one hac L.squares.finite_toSet]
    exact hy
  rw [← hxy, e.symm_apply_apply]
  cases b
  · exact hmodel.sign_pos x hx y hxy.symm hp
  · exact hmodel.sign_neg x hx y hxy.symm hp

/-- Near the sutures the map is straight. -/
theorem slab_straight (hN : 0 < N)
    (hstr : ∀ y ∈ openRegion N L.sheets c₀, 0 < (g y).re → |(g y).im| ≤ 4 * δ → ∀ v o a p s s',
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
      SameSector (L.refined M).sheets v o a → IsExposed (L.refined M).sheets v a p →
      s ≠ s' → OnCoarse M v s → OnCoarse M v s' →
        imPartial g y s = 0 ∧ imPartial g y s' = 0 ∧ ∃ r, r ≠ s ∧ r ≠ s' ∧ ¬OnCoarse M v r)
    (hl : IsGoodSampling N M L c₀ g R δ l) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hac' : ∀ w,
        IsAcuteAt (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets w)
    (hmodel : IsModel N (κ / M) L c₀ P e)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets ↑(slabCubes
          N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16)
    {y : Space} (hy : y ∈ slabWindow g δ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀)) (hH0 :
        (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) = 0)
    (hT0 : P.sign (e.symm (Canon.toSphereThree y)) = 0) :
    ∀ᶠ z in 𝓝 y, z ∈ slabWindow g δ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) → ∃ X W,
      0 ≤ spaceDeriv u z X ∧ 0 < spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z X ∧
          fderiv ℝ (fun x => (g x).im) z X = 0 ∧
      spaceDeriv u z W = 0 ∧ spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z W = 0 ∧
          fderiv ℝ (fun x => (g x).im) z W = 0 ∧
      0 < spaceDeriv (fun x => P.sign (e.symm x)) z W := by
  have hM := hl.pos
  have hκ' : 0 < κ / M := by have := Nat.cast_pos (α := ℝ).2 hM; positivity
  have hκM : κ / M * M ≤ 1 := (div_mul_cancel₀ _ (Nat.cast_pos (α := ℝ).2 hM).ne').trans_le hκ₁
  obtain ⟨hyR, hU, hloc⟩ := roundedHeight_local hM hκ hκ₁ hac hy.1
  set v := (vertexNear (N * M) y)
  set o := (octantOf (N * M) y)
  set U := sectorValue (N * M) κ (L.refined M).sheets v o
  set T : SphereThree → ℝ := fun x => P.sign (e.symm x)
  have hU0 : U y = 15 / 16 := by
    have := hloc.eq_of_nhds
    rw [hH0] at this
    linarith
  have hnp : ∀ b, ¬IsPureAt N (κ / M) L y b := fun b hb => by
    have h := sign_of_isPureAt hN hM hκ hκ₁ hac hmodel hH0 (.inl hb)
    rw [hT0] at h
    cases b <;> simp at h
  obtain ⟨s, s', hss, hs, hs'⟩ := exists_two_overlap_axes hac (hnp true) (hnp false)
  have hcs : OnCoarse M v s := onCoarse_of_isInOverlap hM hκ' hκM hs
  have hcs' : OnCoarse M v s' := onCoarse_of_isInOverlap hM hκ' hκM hs'
  obtain ⟨b₀, p₀, hb₀, hbp₀⟩ : ∃ b p, SameSector (L.refined M).sheets v o b ∧
      IsExposed (L.refined M).sheets v b p := by
    obtain ⟨b, p, hb, hbp, -, -⟩ := exists_weighted_exit (sheets := (L.refined M).sheets) (v :=
        v) (o := o)
      (p := magnified (N * M) κ v y) (show 0 < U y by rw [hU0]; norm_num)
      (show U y < 1 by rw [hU0]; norm_num)
    exact ⟨b, p, hb, hbp⟩
  -- the tangent of the edge
  obtain ⟨x, hx, hxy⟩ : Canon.toSphereThree y ∈ e '' P.edge := by
    rw [hmodel.edge, frontier_roundedSide_eq hN hκ' hmodel.le_one hac L.squares.finite_toSet]
    exact hH0
  obtain ⟨w, hw, hwU, hwT, -⟩ := hmodel.transverse x hx y hxy.symm (hnp true) (hnp false)
  have hwc : ∀ q, ¬OnCoarse M v q → w (axisIndex q) = 0 := fun q hq =>
    hw q fun ho => hq (onCoarse_of_isInOverlap hM hκ' hκM ho)
  have hdH : spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y = fderiv ℝ U y :=
      spaceDeriv_roundedHeight hM hκ hκ₁ hac hy.1
  have hwH : spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y w = 0 := by
    have href := sectorValue_refine (c₀ := c₀) (isExtension_refined (L := L) hM) hac hκ' hκM
      (y := y) (N := N) (.inr rfl)
    rw [div_mul_cancel₀ _ (Nat.cast_pos (α := ℝ).2 hM).ne'] at href
    rw [hdH, href.fderiv_eq]
    exact hwU
  -- a coarse axis along which the height moves
  obtain ⟨t, htc, ht⟩ : ∃ t, OnCoarse M v t ∧
      spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) y (EuclideanSpace.single (axisIndex t)
          1) ≠ 0 := by
    by_contra! hall
    obtain ⟨n, hn⟩ := exists_fderiv_sectorValue_neg (N := N * M) (κ := κ) (v := v) (o := o)
      (y := y) (Nat.mul_pos hN hM) hκ ((hac _).refine hM (Layout.mem_refined hM))
      (show 0 < U y by rw [hU0]; norm_num) (show U y < 1 by rw [hU0]; norm_num)
    have hzero : ∀ q, fderiv ℝ U y (EuclideanSpace.single (axisIndex q) 1) = 0 := fun q => by
      by_cases hq : OnCoarse M v q
      · exact hdH ▸ hall q hq
      · exact fderiv_sectorValue_axis_free hM hac fun _ => hq
    rw [sum_axis_smul n, map_sum] at hn
    change ∑ q ∈ planes, fderiv ℝ U y _ < 0 at hn
    simp only [map_smul, hzero, smul_zero, Finset.sum_const_zero, lt_self_iff_false] at hn
  set et : Space := EuclideanSpace.single (axisIndex t) 1
  have hcont : ∀ {F : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F → ∀ a : Space,
      Continuous fun z => spaceDeriv F z a := fun {F} hF a =>
    ((hF.comp Canon.contMDiff_toSphereThree).contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) :=
    contMDiff_roundedHeight hN hκ' hmodel.le_one hac L.squares.finite_toSet
  have hTs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T := P.contMDiff_sign.comp e.symm.contMDiff
  have hgain : ∀ᶠ z in 𝓝 y, 0 < spaceDeriv T z w -
      spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z w / spaceDeriv (roundedHeight N (κ /
          (M : ℝ)) L.sheets c₀) z et * spaceDeriv T z et := by
    refine continuousAt_const.eventually_lt (((hcont hTs w).continuousAt).sub
      ((((hcont hHs w).continuousAt).div (hcont hHs et).continuousAt ht).mul
        (hcont hTs et).continuousAt)) ?_
    simp only [hwH, zero_div, zero_mul, sub_zero]
    exact hwT
  filter_upwards [eventually_isNear_latticeCoords
      (show IsNear v (latticeCoords (N * M) y) from isNear_nearestVertex _),
    (contDiff_sectorValue.continuous.tendsto y).eventually
      (lt_mem_nhds (show (7 / 8 : ℝ) < U y by rw [hU0]; norm_num)),
    hloc.eventually_nhds, (hcont hHs et).continuousAt.eventually_ne ht, hgain]
    with z hzv hzU hzloc hzt hzgain hzw
  obtain ⟨hzR, -, -⟩ := roundedHeight_local hM hκ hκ₁ hac hzw.1
  have hdz : spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z = fderiv ℝ U z := by
    rw [spaceDeriv, Filter.EventuallyEq.fderiv_eq hzloc, fderiv_sub_const]
  obtain ⟨o', ho', hso⟩ :=
    exists_sameSector_of_mem_closedCube hκ hκ₁ hzv hzU (mem_closedCube_cubeOf _ z)
  have hzo : latticeCoords (N * M) z ∈ closedCube (octantCube v o') :=
    ho' ▸ mem_closedCube_cubeOf _ z
  obtain ⟨hps, hps', r, hrs, hrs', hr⟩ := hstr z hzR hzw.2.1 hzw.2.2 v o' b₀ p₀ s s' hzo
    (hso.symm.trans hb₀) hbp₀ hss hcs hcs'
  have hflat : ∀ q, OnCoarse M v q → imPartial g z q = 0 := fun q hq => by
    rcases plane_cases hss hrs.symm hrs'.symm q with rfl | rfl | rfl
    exacts [hps, hps', absurd hq hr]
  obtain ⟨k, hk, hd⟩ := exists_spaceSlope_coarse hM hκ hκ₁ hac hac' (hl.unate _) (hl.line _)
    hu hzv hzU ⟨b₀, p₀, hb₀, hbp₀⟩
  have hcomb : ∀ a : Space, (∀ q, ¬OnCoarse M v q → a (axisIndex q) = 0) →
      spaceDeriv u z a = k * spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z a ∧
          fderiv ℝ (fun x => (g x).im) z a = 0 := by
    intro a ha
    refine ⟨?_, ?_⟩
    · rw [hdz, sum_axis_smul a, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : OnCoarse M v q
      · rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, show spaceDeriv u z _ = _ from hd q hq]
        ring
      · simp [ha q hq]
    · rw [fderiv_im_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : OnCoarse M v q
      · rw [hflat q hq, mul_zero]
      · rw [ha q hq, zero_mul]
  have het : ∀ q, ¬OnCoarse M v q → et (axisIndex q) = 0 := fun q hq => by
    have : q ≠ t := fun h => hq (h ▸ htc)
    cases q <;> cases t <;> simp [et, axisIndex] at this ⊢
  set c := spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z et
  obtain ⟨hX₁, hX₂⟩ := hcomb (c • et) fun q hq => by simp [het q hq]
  obtain ⟨hW₁, hW₂⟩ := hcomb (w - (spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z w / c)
      • et) fun q hq => by
    simp [het q hq, hwc q hq]
  have hHW : spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z (w - (spaceDeriv
      (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z w / c) • et) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul,
        show spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z et = c from rfl,
      div_mul_cancel₀ _ hzt, sub_self]
  have hHX : spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z (c • et) = c * c :=
      by rw [map_smul, smul_eq_mul]
  refine ⟨c • et, w - (spaceDeriv (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) z w / c) • et, ?_,
      ?_, hX₂, ?_, hHW, hW₂, ?_⟩
  · rw [hX₁, hHX]
    exact mul_nonneg hk (mul_self_nonneg c)
  · rw [hHX]
    exact mul_self_pos.2 hzt
  · rw [hW₁, hHW, mul_zero]
  · rw [map_sub, map_smul, smul_eq_mul]
    exact hzgain

/-- Next to faces of one sign the side of the sheet or the suture function is that sign. -/
theorem slab_signs (hN : 0 < N) (hδ : 0 < δ)
    (hval : ∀ y ∈ openRegion N L.sheets c₀, ∀ v o a,
      latticeCoords (N * M) y ∈ closedCube (octantCube v o) →
      SameSector (L.refined M).sheets v o a → octantCube v a ∈ (slabCubes N M L c₀ g R δ l) →
        1 / 4 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧ ∀ b, SameSector (L.refined M).sheets v o b →
          octantCube v b ∉ (slabCubes N M L c₀ g R δ l) →
            δ / 2 ≤ |(g y).im| ∧ ((sheetAbove N M g l) (octantCube v b) = true ↔ 0 < (g y).im))
    (hl : IsGoodSampling N M L c₀ g R δ l) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hac' : ∀ w,
        IsAcuteAt (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets w)
    (hmodel : IsModel N (κ / M) L c₀ P e)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets ↑(slabCubes
          N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16) :
    ∃ η : ℝ, 0 < η ∧ ∀ y b, u (Canon.toSphereThree y) = 0 →
        IsPureAt (N * M) κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)) y b →
      (0 < (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) →
        δ / 4 ≤ |(g y).im| ∧ if b = true then (g y).im < 0 else 0 < (g y).im) ∧
      ((roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) < η →
        if b = true then P.sign (e.symm (Canon.toSphereThree y)) < 0
          else 0 < P.sign (e.symm (Canon.toSphereThree y))) := by
  have hM := hl.pos
  have hκ' : 0 < κ / M := by have := Nat.cast_pos (α := ℝ).2 hM; positivity
  have hacr : ∀ w, IsAcuteAt (L.refined M).sheets w :=
      fun w => (hac _).refine hM (Layout.mem_refined hM)
  have hside : ∀ y, u (Canon.toSphereThree y) = 0 →
      0 ≤ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) := fun y hy =>
    (slab_values hval hM hκ hκ₁ hac hac' hu hy.ge).1
  have hread : ∀ y, u (Canon.toSphereThree y) = 0 →
      cubeOf (N * M) y ∈ (slabCubes N M L c₀ g R δ l) ∧
      sectorValue (N * M) κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets
          (vertexNear (N * M) y) (octantOf (N * M) y) y = 15 / 16 := fun y hy => by
    rw [hu, sub_eq_zero] at hy
    obtain ⟨hc, he⟩ := slabHeight_local hκ hκ₁ hac' hy.ge
    exact ⟨hc, he ▸ hy⟩
  let bad : Bool → Set Space := fun b => {y | u (Canon.toSphereThree y) = 0 ∧
    IsPureAt (N * M) κ (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)) y b ∧
        ¬(if b = true then P.sign (e.symm (Canon.toSphereThree y)) < 0
      else 0 < P.sign (e.symm (Canon.toSphereThree y)))}
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) :=
    contMDiff_roundedHeight hN hκ' hmodel.le_one hac L.squares.finite_toSet
  have hcH : Continuous fun y => (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree
      y) :=
    hHs.continuous.comp Canon.continuous_toSphereThree
  have hcu : Continuous fun y => u (Canon.toSphereThree y) := by
    simp only [hu]
    exact (((contDiff_overlapFun hκ hκ₁ hac' Layout.isRegion_slab).comp
      (contDiff_latticeCoords _)).continuous).sub continuous_const
  have hcT : Continuous fun y => P.sign (e.symm (Canon.toSphereThree y)) :=
    (P.contMDiff_sign.comp e.symm.contMDiff).continuous.comp Canon.continuous_toSphereThree
  have hpos : ∀ b, ∀ y ∈ closure (bad b), 0 <
      (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) := by
    intro b y hy
    have hu0 : u (Canon.toSphereThree y) = 0 :=
      closure_minimal (fun z hz => hz.1) (isClosed_eq hcu continuous_const) hy
    refine (hside y hu0).lt_of_ne fun h0 => ?_
    obtain ⟨-, hU, -⟩ := roundedHeight_local hM hκ hκ₁ hac h0.le
    by_cases hp : IsPureAt (N * M) κ (L.refined M) y b
    · have hs := sign_of_isPureAt hN hM hκ hκ₁ hac hmodel h0.symm (.inr hp)
      have hev : ∀ᶠ z in 𝓝 y, if b = true then P.sign (e.symm (Canon.toSphereThree z)) < 0
          else 0 < P.sign (e.symm (Canon.toSphereThree z)) := by
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs ⊢
        exacts [(hcT.tendsto y).eventually (lt_mem_nhds hs),
          (hcT.tendsto y).eventually (gt_mem_nhds hs)]
      obtain ⟨z, hz, hzb⟩ := mem_closure_iff_nhds.1 hy _ hev
      exact hzb.2.2 hz
    · simp only [IsPureAt, not_forall] at hp
      obtain ⟨a, r, ha, he, hw, hw', hb⟩ := hp
      have hwev : ∀ x : Octant, 0 <
          octantWeight (vertexNear (N * M) y) x (magnified (N * M) κ (vertexNear (N * M) y) y) →
          ∀ᶠ z in 𝓝 y, 0 < octantWeight (vertexNear (N * M) y) x (magnified (N * M) κ (vertexNear
              (N * M) y) z) := fun x hx => by
        obtain ⟨T, -, hd⟩ := exists_hasFDerivAt_magnified (N := N * M) (κ :=
            κ) (vertexNear (N * M) y) y
        exact ((contDiff_octantWeight _ x).continuous.continuousAt.comp hd.continuousAt
          ).eventually (lt_mem_nhds hx)
      obtain ⟨z, ⟨hzv, hzU, hzw, hzw'⟩, hzb⟩ := mem_closure_iff_nhds.1 hy _
        ((eventually_isNear_latticeCoords (show IsNear (vertexNear (N * M) y) (latticeCoords (N *
            M) y) from
          isNear_nearestVertex _)).and
          (((contDiff_sectorValue.continuous.tendsto y).eventually
            (lt_mem_nhds (show (7 / 8 : ℝ) <
                sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M)
                y) y by linarith))).and
            ((hwev a hw).and (hwev _ hw'))))
      refine not_isPureAt_of_face hκ hκ₁ hacr hzv hzU ha he hzw hzw' hb
        (isPureAt_refined_of_split hM hac (hl.line _) ?_ hzb.2.1)
      rw [(hread z hzb.1).2]
      norm_num
  have hK : IsCompact (latticeSpace (N * M) '' ⋃ c ∈ (slabCubes N M L c₀ g R δ l), closedCube c) :=
    (((slabCubes N M L c₀ g R δ l)).finite_toSet.isCompact_biUnion fun c _ => isCompact_closedCube
        c).image
      contDiff_latticeSpace.continuous
  have hη : ∀ b, ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ closure (bad b), η ≤
      (roundedHeight N (κ / (M : ℝ)) L.sheets c₀) (Canon.toSphereThree y) := fun b =>
    (hK.of_isClosed_subset isClosed_closure (closure_minimal (fun z hz =>
      ⟨latticeCoords (N * M) z, mem_biUnion (hread z hz.1).1 (mem_closedCube_cubeOf _ z),
        latticeSpace_latticeCoords (Nat.mul_pos hN hM) z⟩) hK.isClosed)).exists_forall_le'
      hcH.continuousOn (hpos b)
  obtain ⟨η₁, hη₁, h₁⟩ := hη true
  obtain ⟨η₂, hη₂, h₂⟩ := hη false
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun y b hy hpure => ⟨fun hH => ?_, fun hlt => ?_⟩⟩
  swap
  · by_contra hb
    rw [lt_min_iff] at hlt
    have hmem : y ∈ closure (bad b) := subset_closure ⟨hy, hpure, hb⟩
    cases b
    exacts [hlt.2.not_ge (h₂ y hmem), hlt.1.not_ge (h₁ y hmem)]
  obtain ⟨hc, hU'⟩ := hread y hy
  obtain ⟨hyR, -, hloc⟩ := roundedHeight_local hM hκ hκ₁ hac hH.le
  rw [hloc.eq_of_nhds, ← hU', sub_pos] at hH
  obtain ⟨a, r, ha, he, hne, hw, hw'⟩ := exists_added_face_of_lt (hacr _) Layout.subset_split
    (show 0 < sectorFun (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets
        (vertexNear (N * M) y) (octantOf (N * M) y) (magnified (N * M) κ (vertexNear (N * M) y) y)
        by
      rw [show sectorFun (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets
          (vertexNear (N * M) y) (octantOf (N * M) y) _ = _ from hU']; norm_num) hH
  have has : octantCube (vertexNear (N * M) y) a ∈ (slabCubes N M L c₀ g R δ l) :=
    (Layout.mem_slab_iff_of_sameRegion ha.sameRegion).2 hc
  have hfs : octantCube (vertexNear (N * M) y) (a.flip r) ∉ (slabCubes N M L c₀ g R δ l) := fun h =>
    (Layout.mem_slab_flip_iff he hne).1 h has
  have hfb : SameSector (L.refined M).sheets (vertexNear (N * M) y) (octantOf (N * M) y) (a.flip r)
      :=
    (ha.of_subset Layout.subset_split).trans (SameSector.flip hne)
  obtain ⟨-, -, hv⟩ := hval y hyR (vertexNear (N * M) y) (octantOf (N * M) y) (octantOf (N * M) y)
      (mem_closedCube_cubeOf _ _) .refl hc
  obtain ⟨h₁, h₂⟩ := hv _ hfb hfs
  refine ⟨by linarith, ?_⟩
  have hs := (Layout.isNegFace_split_iff_of_mem has he hne).symm.trans (hpure a r ha he hw hw')
  cases hab : (sheetAbove N M g l) (octantCube (vertexNear (N * M) y) (a.flip r)) <;> cases b <;>
      simp [hab] at hs h₂ ⊢
  · refine lt_of_le_of_ne h₂ fun h => ?_
    rw [h, abs_zero] at h₁
    linarith
  · exact h₂

end Window

/-- **The window facts hold in fine samplings.** -/
theorem slabWindowsHold : SlabWindowsHold := by
  intro P φ ε N κ₀ L c₀ e g hi
  have hac := hi.regular.acute
  obtain ⟨m, hm, hax⟩ := hi.placed.axis_in_window hi.pos hac
  have hgood : HoldsForFineSamplings N L c₀ g fun M R δ l =>
      IsGoodSampling N M L c₀ g R δ l ∧ 0 < δ :=
    ⟨0, fun R _ => ⟨1, one_pos, fun δ hδ => ⟨1, one_pos, fun _ _ =>
      ⟨0, fun _ _ _ _ _ hl => ⟨hl, hδ.1⟩⟩⟩⟩⟩
  refine ((((hi.placed.values_near_slab hi.pos hac).and
    (hi.placed.gauge_off_slab hi.pos hac)).and
    (hax.and (hi.placed.straight_in_window hi.pos hac))).and hgood).mono ?_
  rintro M R δ l ⟨⟨⟨hval, hgauge⟩, haxis, hstr⟩, hl, hδ⟩
  intro L' κ hκ e' hmodel u hu
  have hac' : ∀ w, IsAcuteAt L'.sheets w := (hl.isRegular hi.regular).acute
  exact
    { slab := fun y hy => slab_values hval hl.pos hκ.1 hκ.2 hac hac' hu hy
      still := fun y hy him => slab_still hval hl.pos hκ.1 hκ.2 hac hac' hu hy him
      regular := fun y hy => slab_regular hm haxis hl.pos hκ.1 hκ.2 hac hy
      band := fun y hy h₁ h₂ => slab_band hm hδ hval hgauge haxis hi.placed.norm_eq_one hl
        hκ.1 hκ.2 hac hac' hu hy h₁ h₂
      follows := fun y hy p => slab_follows hl hκ.1 hκ.2 hac hac' hu hy.1 p
      straight := fun y hy h₁ h₂ => slab_straight hi.pos hstr hl hκ.1 hκ.2 hac hac' hmodel hu
        hy h₁ h₂
      signs := slab_signs hi.pos hδ hval hl hκ.1 hκ.2 hac hac' hmodel hu }

end FloerLinks.Lattice

end
