/-
Short vertical edges at the ends of clockwise edges clear a flat transverse polygon.
-/
import Canon.Lemmas.Knot.Transverse.Coincidences

/-!
# Clearing a flat polygon

Once all horizontal radial chords of a flat transverse polygon join break points, each clockwise
edge begins and ends with a vertical piece, of length proportional to the squared distance from
the axis.  The identity between two coincidences shows that no chord from a clockwise edge
towards the axis is left.  A slight turn makes the vertical pieces counterclockwise.

* `Knot.IsTransPath.exists_clear`: the clear polygon.
-/

open scoped Manifold Topology

open PolyLink Filter

noncomputable section

namespace Knot

/-- The squared distance from the vertical axis. -/
def axisDistSq (p : R3) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- A point off the axis has positive squared distance from it. -/
theorem axisDistSq_pos_of_cross2_ne {p p' : R3} (h : cross2 p p' ≠ 0) :
    0 < axisDistSq p ∧ 0 < axisDistSq p' := by
  have key : ∀ v : R3, (v 0 = 0 → v 1 = 0 → cross2 p p' = 0) → 0 < axisDistSq v := fun v hv => by
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h0 => ?_
    rw [axisDistSq, eq_comm, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h0
    exact h (hv (sq_eq_zero_iff.1 h0.1) (sq_eq_zero_iff.1 h0.2))
  exact ⟨key p fun h0 h1 => by simp [cross2, h0, h1],
    key p' fun h0 h1 => by simp [cross2, h0, h1]⟩

/-- The squared distance from the axis is at most twice the squared norm. -/
theorem axisDistSq_le {p : R3} {R : ℝ} (h : ‖p‖ ≤ R) : axisDistSq p ≤ 2 * R ^ 2 := by
  have h0 := pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_norm p 0).trans h) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_norm p 1).trans h) 2
  rw [sq_abs] at h0 h1
  unfold axisDistSq
  linarith

/-- **The algebra of a shifted chord, counterclockwise inner edge.**  If the outer edge is
shifted upwards at a start point (`l = λ - λ₀ ≥ 0`) or downwards at an end point (`l ≤ 0`), the
heights differ. -/
theorem height_ne_of_shift_pos {cU cX dU dX σ σ₀ l k shift : ℝ} (hcU : cU < 0) (hdU : -cU < dU)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hσ₀ : σ₀ ∈ Set.Icc (0 : ℝ) 1) (hcX : 0 < cX) (hdX : -cX < dX)
    (hid : k * cX = σ * σ₀ * l * cU)
    (hshift : 0 < shift ∧ 0 ≤ l ∨ shift < 0 ∧ l ≤ 0) : shift + l * dU ≠ k * dX := by
  intro h
  obtain ⟨hbr, -, -⟩ := coincidence_bracket_ne hcU hdU hσ hσ₀ hdX hcX.ne'
    fun hc => absurd hc (not_lt.2 hcX.le)
  have hbr := hbr hcX
  have e : l * (dU * cX - σ * σ₀ * cU * dX) = -shift * cX := by
    linear_combination cX * h + dX * hid
  rcases hshift with ⟨hs, hl⟩ | ⟨hs, hl⟩
  · linarith [mul_nonneg hl hbr.le, mul_pos hs hcX]
  · linarith [mul_nonneg (neg_nonneg.2 hl) hbr.le, mul_pos (neg_pos.2 hs) hcX]

/-- **The algebra of a shifted chord, clockwise inner edge.**  With the outer edge shifted, the
point of the inner edge lies on the side of the old chord that the shift leaves. -/
theorem height_bounds_of_shift_neg {cU cX dU dX σ σ₀ l k : ℝ} (hcU : cU < 0) (hdU : -cU < dU)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hσ₀ : σ₀ ∈ Set.Icc (0 : ℝ) 1) (hcX : cX < 0) (hdX : -cX < dX)
    (hflat : σ₀ * dX < -cX) (hid : k * cX = σ * σ₀ * l * cU) :
    (0 ≤ l → 0 ≤ k ∧ k * dX ≤ l * dU) ∧ (l ≤ 0 → k ≤ 0 ∧ l * dU ≤ k * dX) := by
  obtain ⟨-, hbr, -⟩ := coincidence_bracket_ne hcU hdU hσ hσ₀ hdX hcX.ne fun _ => hflat
  have hbr := (hbr hcX).le
  have hK : 0 ≤ σ * σ₀ * -cU := mul_nonneg (mul_nonneg hσ.1 hσ₀.1) (neg_nonneg.2 hcU.le)
  constructor <;> intro hl
  · have h2 := mul_le_mul_of_nonneg_left hbr hl
    refine ⟨nonneg_of_mul_nonneg_left ?_ (neg_pos.2 hcX),
      le_of_mul_le_mul_right ?_ (neg_pos.2 hcX)⟩
    · linarith [mul_nonneg hK hl]
    · have h3 : k * dX * -cX = l * (σ * σ₀ * -cU * dX) := by linear_combination -dX * hid
      linarith
  · have h2 := mul_le_mul_of_nonpos_left hbr hl
    refine ⟨nonpos_of_mul_nonpos_left ?_ (neg_pos.2 hcX),
      le_of_mul_le_mul_right ?_ (neg_pos.2 hcX)⟩
    · linarith [mul_nonneg hK (neg_nonneg.2 hl)]
    · have h3 : k * dX * -cX = l * (σ * σ₀ * -cU * dX) := by linear_combination -dX * hid
      linarith

variable {n : ℕ}

/-- The fractions `0`, `ε`, `1 - ε`, `1` at which the edges are cut. -/
def verticalFraction (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => ε
  | 2 => 1 - ε
  | _ + 3 => 1

/-- The fractions `0`, `ε`, `1` at which the edges are cut first. -/
def startFraction (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => ε
  | _ + 2 => 1

/-- `IsVerticalPolygon B q ε p`: the family `p` follows `q`, except that a clockwise edge
begins and ends with a vertical piece of the height `ε` times the squared distance from the
axis. -/
def IsVerticalPolygon (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) (ε : ℝ)
    (p : Fin n → ℝ → R3) : Prop :=
  ∀ i a b, IsGap (B i) a b → p i a = q i a ∧ p i b = q i b ∧
    (¬cross2 (q i a) (q i b) < 0 → p i (a + ε * (b - a)) = q i (a + ε * (b - a)) ∧
      p i (a + (1 - ε) * (b - a)) = q i (a + (1 - ε) * (b - a))) ∧
    (cross2 (q i a) (q i b) < 0 → p i (a + ε * (b - a)) = q i a +
        EuclideanSpace.single 2 (ε * axisDistSq (q i a)) ∧
      p i (a + (1 - ε) * (b - a)) = q i b -
        EuclideanSpace.single 2 (ε * axisDistSq (q i b)))

/-- The break points of the cut edges. -/
def verticalBreaks (B : Set ℝ) (ε : ℝ) : Set ℝ :=
  {x | ∃ a b, IsGap B a b ∧ ∃ k < 3, x = a + verticalFraction ε k * (b - a)}

/-- The break points after the first cut. -/
def startBreaks (B : Set ℝ) (ε : ℝ) : Set ℝ :=
  {x | ∃ a b, IsGap B a b ∧ ∃ k < 2, x = a + startFraction ε k * (b - a)}

/-- The break points of the cut edges and their gaps. -/
theorem isBreakSet_verticalBreaks {B : Set ℝ} {γ : ℝ} (hB : IsBreakSet B γ) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    IsBreakSet (verticalBreaks B ε) (ε * γ) ∧ B ⊆ verticalBreaks B ε ∧
      (∀ x y, IsGap (verticalBreaks B ε) x y → ∃ a b, IsGap B a b ∧
        ((x = a ∧ y = a + ε * (b - a)) ∨
          (x = a + ε * (b - a) ∧ y = a + (1 - ε) * (b - a)) ∨
          (x = a + (1 - ε) * (b - a) ∧ y = b))) ∧
      ∀ a b, IsGap B a b → IsGap (verticalBreaks B ε) a (a + ε * (b - a)) ∧
        IsGap (verticalBreaks B ε) (a + ε * (b - a)) (a + (1 - ε) * (b - a)) ∧
        IsGap (verticalBreaks B ε) (a + (1 - ε) * (b - a)) b := by
  obtain ⟨B', h1, h2, hmem, h3, h4⟩ := hB.exists_subdivision (M := 3) (by norm_num)
    (φ := verticalFraction ε) rfl rfl
    (fun k hk => by interval_cases k <;> simp [verticalFraction] <;> linarith [hε.1, hε.2])
    hε.1 (fun k hk => by
      interval_cases k <;> simp [verticalFraction]
      all_goals linarith [hε.1, hε.2])
  obtain rfl : B' = verticalBreaks B ε := Set.ext hmem
  refine ⟨h1, h2, fun x y hxy => ?_, fun a b hg => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨a, b, hg, k, hk, rfl, rfl⟩ := h4 x y hxy
    refine ⟨a, b, hg, ?_⟩
    interval_cases k <;> simp [verticalFraction]
  · simpa [verticalFraction] using h3 a b hg 0 (by norm_num)
  · simpa [verticalFraction] using h3 a b hg 1 (by norm_num)
  · simpa [verticalFraction] using h3 a b hg 2 (by norm_num)

/-- The break points after the first cut and their gaps. -/
theorem isBreakSet_startBreaks {B : Set ℝ} {γ : ℝ} (hB : IsBreakSet B γ) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    IsBreakSet (startBreaks B ε) (ε * γ) ∧ B ⊆ startBreaks B ε ∧
      startBreaks B ε ⊆ verticalBreaks B ε ∧
      (∀ x y, IsGap (startBreaks B ε) x y → ∃ a b, IsGap B a b ∧
        ((x = a ∧ y = a + ε * (b - a)) ∨ (x = a + ε * (b - a) ∧ y = b))) ∧
      ∀ a b, IsGap B a b → IsGap (startBreaks B ε) a (a + ε * (b - a)) ∧
        IsGap (startBreaks B ε) (a + ε * (b - a)) b := by
  obtain ⟨B', h1, h2, hmem, h3, h4⟩ := hB.exists_subdivision (M := 2) (by norm_num)
    (φ := startFraction ε) rfl rfl
    (fun k hk => by interval_cases k <;> simp [startFraction] <;> linarith [hε.1, hε.2])
    hε.1 (fun k hk => by
      interval_cases k <;> simp [startFraction]
      all_goals linarith [hε.1, hε.2])
  obtain rfl : B' = startBreaks B ε := Set.ext hmem
  refine ⟨h1, h2, ?_, fun x y hxy => ?_, fun a b hg => ⟨?_, ?_⟩⟩
  · rintro x ⟨a, b, hg, k, hk, rfl⟩
    exact ⟨a, b, hg, k, by omega, by interval_cases k <;> rfl⟩
  · obtain ⟨a, b, hg, k, hk, rfl, rfl⟩ := h4 x y hxy
    refine ⟨a, b, hg, ?_⟩
    interval_cases k <;> simp [startFraction]
  · simpa [startFraction] using h3 a b hg 0 (by norm_num)
  · simpa [startFraction] using h3 a b hg 1 (by norm_num)

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- Prescribed points on the clockwise edges, at given fractions, are passed by a family that
follows the others. -/
theorem exists_cutPath (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M) {φ : ℕ → ℝ}
    (h0 : φ 0 = 0) (h1 : φ M = 1) (hφ : ∀ k < M, φ k < φ (k + 1)) {B' : Fin n → Set ℝ} {γ' : ℝ}
    (hB' : ∀ i, IsBreakSet (B' i) γ') (hmem : ∀ i x, x ∈ B' i ↔ ∃ a b, IsGap (B i) a b ∧ ∃ k < M,
      x = a + φ k * (b - a)) (V : R3 → R3 → ℕ → R3) :
    ∃ p : Fin n → ℝ → R3, (∀ i, Function.Periodic (p i) (2 * Real.pi)) ∧
      (∀ i, IsPLPath (B' i) γ' (p i)) ∧ ∀ i a b, IsGap (B i) a b → p i a = q i a ∧ p i b = q i b ∧
        ∀ k, 0 < k → k < M →
          (¬cross2 (q i a) (q i b) < 0 → p i (a + φ k * (b - a)) = q i (a + φ k * (b - a))) ∧
          (cross2 (q i a) (q i b) < 0 → p i (a + φ k * (b - a)) = V (q i a) (q i b) k) := by
  classical
  let W : Fin n → ℝ → ℝ → ℕ → R3 := fun i a b k =>
    if cross2 (q i a) (q i b) < 0 ∧ 0 < k ∧ k < M then V (q i a) (q i b) k
    else q i (a + φ k * (b - a))
  have hex : ∀ i, ∃ p : ℝ → R3, Function.Periodic p (2 * Real.pi) ∧ IsPLPath (B' i) γ' p ∧
      ∀ a b, IsGap (B i) a b → ∀ k ≤ M, p (a + φ k * (b - a)) = W i a b k := fun i =>
    (h.breaks i).exists_subdivided_path hM h0 h1 hφ (hB' i) (hmem i) (p := q i)
      (fun a b l k => by
        have e : a + l * (2 * Real.pi) + φ k * (b + l * (2 * Real.pi) - (a + l * (2 * Real.pi))) =
            a + φ k * (b - a) + l * (2 * Real.pi) := by ring
        simp only [W, e, (h.periodic i).int_mul l _])
      (fun a b _ => by simp [W, h0]) (fun a b _ => by simp [W, h1])
  choose p hper hpl hval using hex
  refine ⟨p, hper, hpl, fun i a b hg => ⟨?_, ?_, fun k hk hk' => ⟨fun hc => ?_, fun hc => ?_⟩⟩⟩
  · simpa [W, h0] using hval i a b hg 0 hM.le
  · simpa [W, h1] using hval i a b hg M le_rfl
  · rw [hval i a b hg k hk'.le]
    simp only [W]
    rw [if_neg fun h' => hc h'.1]
  · rw [hval i a b hg k hk'.le]
    simp only [W]
    rw [if_pos ⟨hc, hk, hk'⟩]

/-- The polygon with vertical pieces exists. -/
theorem exists_isVerticalPolygon (h : IsTransPath B γ μ C q) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3)) :
    ∃ p : Fin n → ℝ → R3, (∀ i, Function.Periodic (p i) (2 * Real.pi)) ∧
      (∀ i, IsPLPath (verticalBreaks (B i) ε) (ε * γ) (p i)) ∧ IsVerticalPolygon B q ε p := by
  obtain ⟨p, hper, hpl, hp⟩ := h.exists_cutPath (M := 3) (by norm_num) (φ := verticalFraction ε)
    rfl rfl (fun k hk => by interval_cases k <;> simp [verticalFraction] <;> linarith [hε.1, hε.2])
    (fun i => (isBreakSet_verticalBreaks (h.breaks i) hε).1) (fun i x => Iff.rfl)
    fun A E k => if k = 1 then A + EuclideanSpace.single 2 (ε * axisDistSq A)
      else E - EuclideanSpace.single 2 (ε * axisDistSq E)
  refine ⟨p, hper, hpl, fun i a b hg => ?_⟩
  obtain ⟨h0, h3, hk⟩ := hp i a b hg
  have h1 := hk 1 one_pos (by norm_num)
  have h2 := hk 2 two_pos (by norm_num)
  simp [verticalFraction] at h1 h2
  exact ⟨h0, h3, fun hc => ⟨h1.1 (not_lt.1 hc), h2.1 (not_lt.1 hc)⟩,
    fun hc => ⟨h1.2 hc, h2.2 hc⟩⟩

/-- **Bounds for the polygon with vertical pieces.**  They do not depend on the length of the
pieces; the middles of the clockwise edges are its only clockwise edges. -/
theorem exists_verticalPolygon_bounds (h : IsTransPath B γ μ C q) (hγ : 0 < γ)
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) :
    ∃ μ' C' E ε₀, 0 < μ' ∧ 0 < C' ∧ 0 < E ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 3 ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∀ p : Fin n → ℝ → R3, (∀ i, Function.Periodic (p i) (2 * Real.pi)) →
        (∀ i, IsPLPath (verticalBreaks (B i) ε) (ε * γ) (p i)) → IsVerticalPolygon B q ε p →
        IsTransPath (fun i => verticalBreaks (B i) ε) (ε * γ) μ' C' p ∧
          (∀ i t, ‖p i t - q i t‖ ≤ E * ε) ∧
          ∀ i x y, IsGap (verticalBreaks (B i) ε) x y → cross2 (p i x) (p i y) < 0 →
            ∃ a b, IsGap (B i) a b ∧ cross2 (q i a) (q i b) < 0 ∧ x = a + ε * (b - a) ∧
              y = a + (1 - ε) * (b - a) := by
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨R, hR, hRle⟩ := h.exists_norm_le
  have hm : ∀ i, ∃ m, 0 < m ∧ ∀ a b, IsGap (B i) a b → True →
      m ≤ min (axisDistSq (q i a)) (axisDistSq (q i b)) / (b - a) := fun i =>
    (h.breaks i).exists_pos_forall_le_gap (fun _ _ _ _ => trivial)
      (fun a b k => by
        rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k]
        congr 1
        ring)
      fun a b hg _ => div_pos (lt_min (axisDistSq_pos_of_cross2_ne (hne i a b hg)).1
        (axisDistSq_pos_of_cross2_ne (hne i a b hg)).2) (sub_pos.2 hg.2.2.1)
  choose m hm0 hm using hm
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  refine ⟨min (μ / 2) m₀, 3 * (C + 4 * R ^ 2 / γ), 2 * R ^ 2 + C * (2 * Real.pi),
    min (1 / 3) (μ * γ / (8 * R ^ 2)), lt_min (half_pos hμ) hm₀, by positivity, by positivity,
    lt_min (by norm_num) (by positivity), min_le_left _ _, fun ε hεI p hper hpl hp => ?_⟩
  have hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3) := ⟨hεI.1, hεI.2.trans (min_le_left _ _)⟩
  have hε8 : ε ≤ μ * γ / (8 * R ^ 2) := hεI.2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hε8
  have hB' := fun i => isBreakSet_verticalBreaks (h.breaks i) hε
  have hε0 := hε.1
  have key : ∀ i x y, IsGap (verticalBreaks (B i) ε) x y →
      min (μ / 2) m₀ * (y - x) ≤ contactIncrement (p i x) (p i y) ∧
      ‖p i y - p i x‖ ≤ 3 * (C + 4 * R ^ 2 / γ) * (y - x) ∧
      (cross2 (p i x) (p i y) < 0 → ∃ a b, IsGap (B i) a b ∧ cross2 (q i a) (q i b) < 0 ∧
        x = a + ε * (b - a) ∧ y = a + (1 - ε) * (b - a)) := by
    intro i x y hxy
    obtain ⟨a, b, hg, hxy'⟩ := (hB' i).2.2.1 x y hxy
    obtain ⟨hpa, hpb, hgood, hbad⟩ := hp i a b hg
    have hd := sub_pos.2 hg.2.2.1
    have hlt := hxy.2.2.1
    by_cases hc : cross2 (q i a) (q i b) < 0
    swap
    · -- a part of a counterclockwise edge
      obtain ⟨hg1, hg2⟩ := hgood hc
      have hε3 : 0 ≤ ε * (b - a) ∧ ε * (b - a) ≤ (1 - ε) * (b - a) ∧
          (1 - ε) * (b - a) ≤ b - a :=
        ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith [hε.2]) hd.le,
          by linarith [mul_pos hε0 hd]⟩
      have heq : p i x = q i x ∧ p i y = q i y ∧ a ≤ x ∧ y ≤ b := by
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpa, hg1, le_rfl, by linarith⟩
        · exact ⟨hg1, hg2, by linarith, by linarith⟩
        · exact ⟨hg2, hpb, by linarith, le_rfl⟩
      obtain ⟨e1, e2, hax, hyb⟩ := heq
      have hx : x ∈ Set.Icc a b := ⟨hax, by linarith⟩
      have hy : y ∈ Set.Icc a b := ⟨by linarith, hyb⟩
      have hfrac : 0 ≤ (y - x) / (b - a) := div_nonneg (by linarith) hd.le
      rw [e1, e2, h.cross2_of_gap hg hx hy, h.contactIncrement_of_gap hg hx hy,
        h.norm_sub_of_gap hg hx hy hlt.le]
      refine ⟨?_, ?_, fun hneg => absurd (neg_of_mul_neg_right hneg hfrac) hc⟩
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.rate i a b hg) hfrac)
        rw [show (y - x) / (b - a) * (μ * (b - a)) = μ * (y - x) by field_simp]
        exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) (by linarith)
      · refine (mul_le_mul_of_nonneg_left (h.speed i a b hg) hfrac).trans ?_
        rw [show (y - x) / (b - a) * (C * (b - a)) = C * (y - x) by field_simp]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        linarith [show 0 ≤ 4 * R ^ 2 / γ by positivity]
    obtain ⟨hb1, hb2⟩ := hbad hc
    have hτa := axisDistSq_le (hRle i a)
    have hτb := axisDistSq_le (hRle i b)
    obtain ⟨hτa0, hτb0⟩ := axisDistSq_pos_of_cross2_ne hc.ne
    have hmL := (hm₀le i).trans (hm i a b hg trivial)
    rw [le_div_iff₀ hd] at hmL
    have hvert : ∀ τ, 0 ≤ τ → min (axisDistSq (q i a)) (axisDistSq (q i b)) ≤ τ → τ ≤ 2 * R ^ 2 →
        min (μ / 2) m₀ * (ε * (b - a)) ≤ ε * τ ∧
          ε * τ ≤ 3 * (C + 4 * R ^ 2 / γ) * (ε * (b - a)) := by
      intro τ hτ0 hτ1 hτ2
      constructor
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans
          (hmL.trans hτ1)) hε0.le
      · rw [mul_left_comm (3 * (C + 4 * R ^ 2 / γ))]
        refine mul_le_mul_of_nonneg_left (hτ2.trans ?_) hε0.le
        have h1 := mul_le_mul_of_nonneg_left (hg.gap_le (h.breaks i))
          (show 0 ≤ 4 * R ^ 2 / γ by positivity)
        rw [div_mul_cancel₀ _ hγ.ne'] at h1
        linarith [mul_pos hC hd]
    rcases hxy' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · obtain ⟨v1, v2⟩ := hvert _ hτa0.le (min_le_left _ _) hτa
      rw [hpa, hb1]
      simp only [add_sub_cancel_left, PiLp.norm_single]
      rw [Real.norm_of_nonneg (by positivity)]
      have hcr : cross2 (q i a) (q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a))) = 0 := by
        simp [cross2]
        ring
      refine ⟨?_, v2, fun hneg => absurd hneg (by rw [hcr]; exact lt_irrefl 0)⟩
      rw [contactIncrement, hcr]
      simpa using v1
    · rw [hb1, hb2, show a + (1 - ε) * (b - a) - (a + ε * (b - a)) = (1 - 2 * ε) * (b - a) by ring]
      have hcr : cross2 (q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a)))
          (q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b))) = cross2 (q i a) (q i b) := by
        simp [cross2]
      have h4 : ε * axisDistSq (q i a) + ε * axisDistSq (q i b) ≤ ε * (4 * R ^ 2) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have h5 : ε * (4 * R ^ 2) ≤ μ / 2 * (b - a) := by
        linarith [mul_le_mul_of_nonneg_left (hg.gap_le (h.breaks i)) (half_pos hμ).le]
      refine ⟨?_, ?_, fun _ => ⟨a, b, hg, hc, rfl, rfl⟩⟩
      · have h1 := h.rate i a b hg
        rw [contactIncrement, hcr]
        unfold contactIncrement at h1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, if_pos]
        have h6 : min (μ / 2) m₀ * ((1 - 2 * ε) * (b - a)) ≤ μ / 2 * (b - a) :=
          mul_le_mul (min_le_left _ _) (mul_le_of_le_one_left hd.le (by linarith))
            (mul_nonneg (by linarith [hε.2]) hd.le) (half_pos hμ).le
        linarith
      · have e : q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b)) -
            (q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a))) = (q i b - q i a) -
            (EuclideanSpace.single 2 (ε * axisDistSq (q i b)) +
              EuclideanSpace.single 2 (ε * axisDistSq (q i a))) := by abel
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have h7 := norm_add_le (EuclideanSpace.single (2 : Fin 3) (ε * axisDistSq (q i b)))
          (EuclideanSpace.single (2 : Fin 3) (ε * axisDistSq (q i a)))
        rw [PiLp.norm_single, PiLp.norm_single, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)] at h7
        have h8 := h.speed i a b hg
        have h9 : 4 * R ^ 2 ≤ 4 * R ^ 2 / γ * (b - a) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.gap_le (h.breaks i)) (by positivity))
          rw [div_mul_cancel₀ _ hγ.ne']
        have h10 : ε * (4 * R ^ 2) ≤ 4 * R ^ 2 / γ * (b - a) :=
          (mul_le_of_le_one_left (by positivity) (by linarith [hε.2])).trans h9
        have h11 : (C + 4 * R ^ 2 / γ) * (b - a) ≤
            3 * (C + 4 * R ^ 2 / γ) * ((1 - 2 * ε) * (b - a)) := by
          rw [show 3 * (C + 4 * R ^ 2 / γ) * ((1 - 2 * ε) * (b - a)) =
            3 * (1 - 2 * ε) * ((C + 4 * R ^ 2 / γ) * (b - a)) by ring]
          exact le_mul_of_one_le_left (by positivity) (by linarith [hε.2])
        linarith
    · obtain ⟨v1, v2⟩ := hvert _ hτb0.le (min_le_right _ _) hτb
      rw [hb2, hpb, sub_sub_cancel, PiLp.norm_single, Real.norm_of_nonneg (by positivity),
        show b - (a + (1 - ε) * (b - a)) = ε * (b - a) by ring]
      have hcr : cross2 (q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b))) (q i b) = 0 := by
        simp [cross2]
        ring
      refine ⟨?_, v2, fun hneg => absurd hneg (by rw [hcr]; exact lt_irrefl 0)⟩
      rw [contactIncrement, hcr]
      simpa using v1
  refine ⟨⟨lt_min (half_pos hμ) hm₀, by positivity, fun i => (hB' i).1, hpl, hper,
    fun i x y hxy => (key i x y hxy).1, fun i x y hxy => (key i x y hxy).2.1⟩, fun i t => ?_,
    fun i x y hxy hneg => (key i x y hxy).2.2 hneg⟩
  obtain ⟨h₀, -⟩ := h.subdivide (fun i => (hB' i).1) fun i => (hB' i).2.1
  refine IsPLPath.norm_sub_le_of_breaks (hB' i).1 (h₀.pl i) (hpl i) (fun x hx => ?_) t
  obtain ⟨a, b, hg, k, hk, rfl⟩ := hx
  obtain ⟨hpa, -, hgood, hbad⟩ := hp i a b hg
  have hd := sub_pos.2 hg.2.2.1
  interval_cases k
  · simp only [verticalFraction, zero_mul, add_zero, hpa, sub_self, norm_zero]
    positivity
  all_goals simp only [verticalFraction]
  · by_cases hc : cross2 (q i a) (q i b) < 0
    · rw [(hbad hc).1]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (q i a) _).trans ?_
      rw [add_sub_cancel_left, PiLp.norm_single, norm_sub_rev,
        Real.norm_of_nonneg (mul_nonneg hε0.le (axisDistSq_pos_of_cross2_ne hc.ne).1.le)]
      have h1 := h.norm_sub_le_mul i (s := a) (t := a + ε * (b - a))
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left (axisDistSq_le (hRle i a)) hε0.le
      have h3 := mul_le_mul_of_nonneg_left (show b - a ≤ 2 * Real.pi by
        linarith [hg.le_two_pi (h.breaks i)]) (mul_pos hC hε0).le
      linarith
    · rw [(hgood hc).1, sub_self, norm_zero]
      positivity
  · by_cases hc : cross2 (q i a) (q i b) < 0
    · rw [(hbad hc).2]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (q i b) _).trans ?_
      rw [sub_sub_cancel_left, norm_neg, PiLp.norm_single,
        Real.norm_of_nonneg (mul_nonneg hε0.le (axisDistSq_pos_of_cross2_ne hc.ne).2.le)]
      have h1 := h.norm_sub_le_mul i (s := a + (1 - ε) * (b - a)) (t := b)
      rw [show b - (a + (1 - ε) * (b - a)) = ε * (b - a) by ring,
        abs_of_nonneg (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_left (axisDistSq_le (hRle i b)) hε0.le
      have h3 := mul_le_mul_of_nonneg_left (show b - a ≤ 2 * Real.pi by
        linarith [hg.le_two_pi (h.breaks i)]) (mul_pos hC hε0).le
      linarith
    · rw [(hgood hc).2, sub_self, norm_zero]
      positivity

/-- **The shape of a cut edge.**  A point of a cut edge projects like a point of the edge, at the
fraction `κ`, and its height is close to that point's, within the height of the edge. -/
theorem exists_shape (h : IsTransPath B γ μ C q) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3))
    {p : Fin n → ℝ → R3} (hpl : ∀ i, IsPLPath (verticalBreaks (B i) ε) (ε * γ) (p i))
    (hp : IsVerticalPolygon B q ε p) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b)
    (hsmall : cross2 (q i a) (q i b) < 0 →
      ε * (axisDistSq (q i a) + axisDistSq (q i b)) ≤ q i b 2 - q i a 2)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∃ κ ∈ Set.Icc (0 : ℝ) 1, p i t 0 = q i a 0 + κ * (q i b 0 - q i a 0) ∧
      p i t 1 = q i a 1 + κ * (q i b 1 - q i a 1) ∧
      (¬cross2 (q i a) (q i b) < 0 → p i t 2 = q i a 2 + κ * (q i b 2 - q i a 2)) ∧
      (cross2 (q i a) (q i b) < 0 → q i a 2 ≤ p i t 2 ∧ p i t 2 ≤ q i b 2 ∧
        q i a 2 + κ * (q i b 2 - q i a 2) - ε * axisDistSq (q i b) ≤ p i t 2 ∧
        p i t 2 ≤ q i a 2 + κ * (q i b 2 - q i a 2) + ε * axisDistSq (q i a)) := by
  obtain ⟨hB', hsub, hgaps, -⟩ := isBreakSet_verticalBreaks (h.breaks i) hε
  obtain ⟨hpa, hpb, hgood, hbad⟩ := hp i a b hg
  have hd := sub_pos.2 hg.2.2.1
  have hε0 := hε.1
  by_cases hc : cross2 (q i a) (q i b) < 0
  swap
  · -- the edge is unchanged
    obtain ⟨hg1, hg2⟩ := hgood hc
    have hqpl : IsPLPath (verticalBreaks (B i) ε) (ε * γ) (q i) :=
      (h.pl i).superset hsub hB'.gap
    have hpq : p i t = q i t := by
      rcases ht.2.eq_or_lt with rfl | htb
      · exact hpb
      obtain ⟨x, y, hxy, hxt, hty⟩ := hB'.exists_gap t
      obtain ⟨a', b', hg', hcase⟩ := hgaps x y hxy
      have hd' := sub_pos.2 hg'.2.2.1
      have hε' : 0 ≤ ε * (b' - a') ∧ ε * (b' - a') ≤ (1 - ε) * (b' - a') ∧
          (1 - ε) * (b' - a') ≤ b' - a' :=
        ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith [hε.2]) hd'.le,
          by linarith [mul_pos hε0 hd']⟩
      have hin : a' ≤ t ∧ t < b' := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by linarith, by linarith⟩
      have hab : a' = a ∧ b' = b := by
        rcases hg'.eq_or_eq hg ⟨hin.1, hin.2.le⟩ ht with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
        · exact h1
        · linarith [hin.2]
        · linarith
      obtain ⟨rfl, rfl⟩ := hab
      have hv : p i x = q i x ∧ p i y = q i y := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpa, hg1⟩
        · exact ⟨hg1, hg2⟩
        · exact ⟨hg2, hpb⟩
      rw [(hpl i).2 x y hxy.2.2.1 hxy.2.2.2 t ⟨hxt, hty.le⟩,
        hqpl.2 x y hxy.2.2.1 hxy.2.2.2 t ⟨hxt, hty.le⟩, hv.1, hv.2]
    rw [hpq]
    exact ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith [ht.1]) hd.le,
      (div_le_one hd).2 (by linarith [ht.2])⟩, h.apply_of_gap' hg ht 0, h.apply_of_gap' hg ht 1,
      fun _ => h.apply_of_gap' hg ht 2, fun h' => absurd h' hc⟩
  obtain ⟨hb1, hb2⟩ := hbad hc
  obtain ⟨hτa, hτb⟩ := axisDistSq_pos_of_cross2_ne hc.ne
  have hεa := mul_pos hε0 hτa
  have hεb := mul_pos hε0 hτb
  have hs := hsmall hc
  rcases ht.2.eq_or_lt with rfl | htb
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [hpb]
    exact ⟨by ring, by ring, fun h' => absurd hc h',
      fun _ => ⟨by linarith, le_rfl, by linarith, by linarith⟩⟩
  obtain ⟨x, y, hxy, hxt, hty⟩ := hB'.exists_gap t
  obtain ⟨a', b', hg', hcase⟩ := hgaps x y hxy
  have hd' := sub_pos.2 hg'.2.2.1
  have hε' : 0 ≤ ε * (b' - a') ∧ ε * (b' - a') ≤ (1 - ε) * (b' - a') ∧
      (1 - ε) * (b' - a') ≤ b' - a' :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith [hε.2]) hd'.le,
      by linarith [mul_pos hε0 hd']⟩
  have hin : a' ≤ t ∧ t < b' := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by linarith, by linarith⟩
  have hab : a' = a ∧ b' = b := by
    rcases hg'.eq_or_eq hg ⟨hin.1, hin.2.le⟩ ht with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · linarith [hin.2]
    · linarith
  obtain ⟨rfl, rfl⟩ := hab
  have hν : (t - x) / (y - x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (sub_pos.2 hxy.2.2.1).le,
      (div_le_one (sub_pos.2 hxy.2.2.1)).2 (by linarith)⟩
  have hpt := (hpl i).2 x y hxy.2.2.1 hxy.2.2.2 t ⟨hxt, hty.le⟩
  set ν := (t - x) / (y - x)
  rw [hpt]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hpa, hb1]
    have := mul_le_mul_of_nonneg_right hν.2 hεa.le
    have := mul_nonneg hν.1 hεa.le
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, by simp, by simp, fun h' => absurd hc h', fun _ => ?_⟩
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [hb1, hb2]
    have := mul_le_mul_of_nonneg_right hν.2 hεa.le
    have := mul_le_mul_of_nonneg_right hν.2 hεb.le
    have := mul_nonneg hν.1 hεa.le
    have := mul_nonneg hν.1 hεb.le
    have := mul_nonneg hν.1 (sub_nonneg.2 hs)
    have := mul_nonneg (sub_nonneg.2 hν.2) (sub_nonneg.2 hs)
    refine ⟨ν, hν, by simp, by simp, fun h' => absurd hc h', fun _ => ?_⟩
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [hb2, hpb]
    have := mul_le_mul_of_nonneg_right hν.2 hεb.le
    have := mul_nonneg hν.1 hεb.le
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, by simp, by simp, fun h' => absurd hc h', fun _ => ?_⟩
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **No chord survives.**  A point of the middle of a cut clockwise edge and a point of another
cut edge do not coincide, if the two edges had a coincidence at break points. -/
theorem not_coincides_vertical (h : IsTransPath B γ μ C q) (hflat : IsFlat B q)
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0)
    (hends : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b, ∀ j t,
      ∀ σ ∈ Set.Ico (0 : ℝ) 1, Coincides (q i s) (q j t) σ → s ∈ B i ∧ t ∈ B j)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3)) {p : Fin n → ℝ → R3}
    (hpl : ∀ i, IsPLPath (verticalBreaks (B i) ε) (ε * γ) (p i))
    (hp : IsVerticalPolygon B q ε p) {i j : Fin n} {a b c d s₀ t₀ σ₀ s t σ : ℝ}
    (hg : IsGap (B i) a b) (hbad : cross2 (q i a) (q i b) < 0) (hg' : IsGap (B j) c d)
    (hs₀ : s₀ ∈ Set.Icc a b) (ht₀ : t₀ ∈ Set.Icc c d) (hσ₀ : σ₀ ∈ Set.Ico (0 : ℝ) 1)
    (hco₀ : Coincides (q i s₀) (q j t₀) σ₀)
    (hmid : -cross2 (q i a) (q i b) <
      q i b 2 - q i a 2 - ε * (axisDistSq (q i a) + axisDistSq (q i b)))
    (hgapm : IsGap (verticalBreaks (B i) ε) (a + ε * (b - a)) (a + (1 - ε) * (b - a)))
    (hsmall : cross2 (q j c) (q j d) < 0 →
      ε * (axisDistSq (q j c) + axisDistSq (q j d)) ≤ q j d 2 - q j c 2)
    (hs : s ∈ Set.Icc (a + ε * (b - a)) (a + (1 - ε) * (b - a))) (ht : t ∈ Set.Icc c d)
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : ¬Coincides (p i s) (p j t) σ := by
  intro hco
  obtain ⟨hz, hx, hy⟩ := hco
  -- the point of the middle piece
  have hlen := sub_pos.2 hgapm.2.2.1
  set l := (s - (a + ε * (b - a))) / (a + (1 - ε) * (b - a) - (a + ε * (b - a)))
  have hl : l ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hs.1]) hlen.le, (div_le_one hlen).2 (by linarith [hs.2])⟩
  obtain ⟨-, -, -, hb⟩ := hp i a b hg
  obtain ⟨hb1, hb2⟩ := hb hbad
  have hps := (hpl i).2 _ _ hgapm.2.2.1 hgapm.2.2.2 s hs
  rw [hb1, hb2] at hps
  have hu0 : p i s 0 = q i a 0 + l * (q i b 0 - q i a 0) := by
    rw [hps]
    simp only [l, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    simp
  have hu1 : p i s 1 = q i a 1 + l * (q i b 1 - q i a 1) := by
    rw [hps]
    simp only [l, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    simp
  set τa := ε * axisDistSq (q i a) with hτadef
  set τb := ε * axisDistSq (q i b) with hτbdef
  set dU := q i b 2 - q i a 2 - τa - τb with hdUdef
  have hu2 : p i s 2 = q i a 2 + τa + l * dU := by
    rw [hps, hdUdef]
    simp only [l, hτadef, hτbdef, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, if_pos]
    ring
  have hdU : -cross2 (q i a) (q i b) < dU := by rw [hdUdef, hτadef, hτbdef]; linarith
  obtain ⟨k, hk, hk0, hk1, hkgood, hkbad⟩ := h.exists_shape hε hpl hp hg' hsmall ht
  rw [hk0, hu0] at hx
  rw [hk1, hu1] at hy
  -- the old chord
  obtain ⟨hs₀B, ht₀B⟩ := hends i a b hg hbad s₀ hs₀ j t₀ σ₀ hσ₀ hco₀
  have hco₀' := hco₀
  obtain ⟨hz₀, hx₀, hy₀⟩ := hco₀'
  simp only [h.apply_of_gap' hg hs₀, h.apply_of_gap' hg' ht₀] at hz₀ hx₀ hy₀
  have hid := sub_mul_cross2_eq hx hy hx₀ hy₀
  set l₀ := (s₀ - a) / (b - a) with hl₀def
  set k₀ := (t₀ - c) / (d - c) with hk₀def
  obtain ⟨hτa, hτb⟩ := axisDistSq_pos_of_cross2_ne hbad.ne
  have hεa : 0 < τa := mul_pos hε.1 hτa
  have hεb : 0 < τb := mul_pos hε.1 hτb
  have hσI : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
  have hσ₀I : σ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hσ₀.1, hσ₀.2.le⟩
  have hdX := h.neg_cross2_lt hg'
  have hl₀ : l₀ = 0 ∧ s₀ = a ∨ l₀ = 1 ∧ s₀ = b := by
    rcases hs₀.1.eq_or_lt with h1 | h1
    · exact Or.inl ⟨by rw [hl₀def, ← h1]; simp, h1.symm⟩
    rcases hs₀.2.eq_or_lt with h2 | h2
    · exact Or.inr ⟨by rw [hl₀def, h2]; exact div_self (sub_pos.2 hg.2.2.1).ne', h2⟩
    exact absurd hs₀B fun hm => hg.notMem hm h1 h2
  by_cases hc : cross2 (q j c) (q j d) < 0
  swap
  · have hcpos : 0 < cross2 (q j c) (q j d) := (not_lt.1 hc).lt_of_ne (hne j c d hg').symm
    rw [hkgood hc, hu2] at hz
    rcases hl₀ with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hid hz₀
    · exact height_ne_of_shift_pos hbad hdU hσI hσ₀I hcpos hdX (l := l) (k := k - k₀) (shift := τa)
        (by linarith) (Or.inl ⟨hεa, hl.1⟩) (by linarith)
    · exact height_ne_of_shift_pos hbad hdU hσI hσ₀I hcpos hdX (l := l - 1) (k := k - k₀)
        (shift := -τb) (by linarith) (Or.inr ⟨by linarith, by linarith [hl.2]⟩) (by linarith)
  obtain ⟨z1, z2, z3, z4⟩ := hkbad hc
  have hflat₀ := hflat i a b hg hbad s₀ hs₀ j c d hg' hc t₀ ht₀ σ₀ hσ₀ hco₀
  have hk₀ : k₀ = 0 ∧ t₀ = c ∨ k₀ = 1 ∧ t₀ = d := by
    rcases ht₀.1.eq_or_lt with h1 | h1
    · exact Or.inl ⟨by rw [hk₀def, ← h1]; simp, h1.symm⟩
    rcases ht₀.2.eq_or_lt with h2 | h2
    · exact Or.inr ⟨by rw [hk₀def, h2]; exact div_self (sub_pos.2 hg'.2.2.1).ne', h2⟩
    exact absurd ht₀B fun hm => hg'.notMem hm h1 h2
  -- the inner vertical piece is the shorter one
  have hτ : ∀ P U : R3, P 0 = σ₀ * U 0 → P 1 = σ₀ * U 1 → 0 < ε * axisDistSq U →
      ε * axisDistSq P < ε * axisDistSq U := by
    intro P U e0 e1 hpos
    have h1 : axisDistSq P = σ₀ ^ 2 * axisDistSq U := by
      unfold axisDistSq
      rw [e0, e1]
      ring
    rw [h1, show ε * (σ₀ ^ 2 * axisDistSq U) = σ₀ ^ 2 * (ε * axisDistSq U) by ring]
    exact mul_lt_of_lt_one_left hpos (pow_lt_one₀ hσ₀.1 hσ₀.2 two_ne_zero)
  rw [hu2] at hz
  rcases hl₀ with ⟨e, hsa⟩ | ⟨e, hsb⟩ <;> rw [e] at hid hz₀
  · obtain ⟨hk', hkd⟩ := (height_bounds_of_shift_neg hbad hdU hσI hσ₀I hc hdX hflat₀
      (l := l) (k := k - k₀) (by linarith)).1 hl.1
    have hdl := mul_nonneg hl.1 ((neg_pos.2 hbad).le.trans hdU.le)
    rcases hk₀ with ⟨e', htc⟩ | ⟨e', -⟩ <;> rw [e'] at hk' hkd hz₀
    · rw [htc, hsa] at hco₀
      have := hτ _ _ hco₀.2.1 hco₀.2.2 hεa
      linarith
    · linarith
  · obtain ⟨hk', hkd⟩ := (height_bounds_of_shift_neg hbad hdU hσI hσ₀I hc hdX hflat₀
      (l := l - 1) (k := k - k₀) (by linarith)).2 (by linarith [hl.2])
    have hdl := mul_nonneg (sub_nonneg.2 hl.2) ((neg_pos.2 hbad).le.trans hdU.le)
    rcases hk₀ with ⟨e', -⟩ | ⟨e', htd⟩ <;> rw [e'] at hk' hkd hz₀
    · linarith
    · rw [htd, hsb] at hco₀
      have := hτ _ _ hco₀.2.1 hco₀.2.2 hεb
      linarith

/-- **A uniform defect for pairs of edges without a chord.** -/
theorem exists_pairDefect (h : IsTransPath B γ μ C q) {S : ℝ} :
    ∃ θ, 0 < θ ∧ ∀ i a b, IsGap (B i) a b → ∀ j c d, IsGap (B j) c d →
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, ∀ σ ∈ Set.Icc (0 : ℝ) S,
        ¬Coincides (q i s) (q j t) σ) →
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, ∀ σ ∈ Set.Icc (0 : ℝ) S,
        θ ≤ coincidenceDefect (q i s) (q j t) σ := by
  let I := Σ i : Fin n,
    {p : ℝ × ℝ // IsGap (B i) p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}
  have : ∀ i : Fin n,
      Finite {p : ℝ × ℝ // IsGap (B i) p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)} :=
    fun i => ((h.breaks i).finite_gaps).to_subtype
  let good : I × I → Prop := fun x => ∀ s ∈ Set.Icc x.1.2.1.1 x.1.2.1.2,
    ∀ t ∈ Set.Icc x.2.2.1.1 x.2.2.1.2, ∀ σ ∈ Set.Icc (0 : ℝ) S,
      ¬Coincides (q x.1.1 s) (q x.2.1 t) σ
  have key : ∀ x : {x : I × I // good x}, ∃ θ, 0 < θ ∧ ∀ s ∈ Set.Icc x.1.1.2.1.1 x.1.1.2.1.2,
      ∀ t ∈ Set.Icc x.1.2.2.1.1 x.1.2.2.1.2, ∀ σ ∈ Set.Icc (0 : ℝ) S,
        θ ≤ coincidenceDefect (q x.1.1.1 s) (q x.1.2.1 t) σ :=
    fun x => exists_pos_le_coincidenceDefect (h.continuous _) (h.continuous _) x.2
  choose θ hθ0 hθ using key
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ := exists_pos_forall_le_of_finite θ hθ0
  refine ⟨θ₀, hθ₀, fun i a b hg j c d hg' hno s hs t ht σ hσ => ?_⟩
  obtain ⟨k, hk, hk'⟩ := (h.breaks i).exists_shift_mem hg
  obtain ⟨m, hm, hm'⟩ := (h.breaks j).exists_shift_mem hg'
  have hperi : ∀ v, q i (v + k * (2 * Real.pi)) = q i v := fun v => (h.periodic i).int_mul k v
  have hperj : ∀ v, q j (v + m * (2 * Real.pi)) = q j v := fun v => (h.periodic j).int_mul m v
  let x : I × I := (⟨i, ⟨(a + k * (2 * Real.pi), b + k * (2 * Real.pi)), hk, hk'⟩⟩,
    ⟨j, ⟨(c + m * (2 * Real.pi), d + m * (2 * Real.pi)), hm, hm'⟩⟩)
  have hx : good x := by
    intro s' hs' t' ht' σ' hσ'
    have h1 := hno (s' - k * (2 * Real.pi))
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (t' - m * (2 * Real.pi))
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ σ' hσ'
    rw [← hperi, ← hperj, sub_add_cancel, sub_add_cancel] at h1
    exact h1
  have h2 := hθ ⟨x, hx⟩ (s + k * (2 * Real.pi)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (t + m * (2 * Real.pi)) ⟨by linarith [ht.1], by linarith [ht.2]⟩ σ hσ
  exact (hθ₀le ⟨x, hx⟩).trans (by simpa [x, hperi, hperj] using h2)

/-- **Vertical pieces as bends.**  An injective flat transverse polygon without radial edges has
more break points such that, for all slopes `δ` and then `δ'`, a bend next to the starts of its
clockwise edges and then one next to their ends give a clear polygon, with injective mixtures,
without changing the transverse isotopy class of the nearby links. -/
theorem exists_clear_bends (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) (hflat : IsFlat B q) :
    ∃ (B₁ : Fin n → Set ℝ) (γ₁ : ℝ), (∀ i, IsBreakSet (B₁ i) γ₁) ∧ (∀ i, B i ⊆ B₁ i) ∧
      ∀ δ, 0 < δ → ∃ (Bm : Fin n → Set ℝ) (γm μm Cm : ℝ) (qm : Fin n → ℝ → R3),
        IsTransPath Bm γm μm Cm qm ∧ IsBend B₁ Bm δ q qm ∧ MixInjective B₁ q qm ∧
        ∀ δ', 0 < δ' → ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3),
          0 < γ' ∧ IsTransPath B' γ' μ' C' q' ∧ IsBend Bm B' δ' qm q' ∧ MixInjective Bm qm q' ∧
          IsClear B' q' ∧
          ∀ L : Link (𝓡 3) R3 n, NearTransverseIso q L → NearTransverseIso q' L := by
  obtain ⟨B₁, γ₁, hγ₁, hsub₁, h₁, hne₁, hflat₁, hends⟩ := h.exists_breaks_at_coincidences hne hflat
  refine ⟨B₁, γ₁, h₁.breaks, hsub₁, fun δ hδ => ?_⟩
  obtain ⟨μ', C', E, ε₀, hμ', hC', hE, hε₀, hε₀3, hbounds⟩ :=
    h₁.exists_verticalPolygon_bounds hγ₁ hne₁
  obtain ⟨R, hR, hRle⟩ := h₁.exists_norm_le
  obtain ⟨κ, hκ, hκ1, hsep⟩ := h₁.exists_le_one_sub hinj
  obtain ⟨ξ, hξ, hsep⟩ := hsep μ' C' hμ' hC'
  obtain ⟨θ, hθ, hθle⟩ := h₁.exists_pairDefect (S := 1 - κ)
  set μ₂ := min μ (μ' / 2) with hμ₂def
  set C₂ := max C (C' + 1) with hC₂def
  have hμ₂ : 0 < μ₂ := lt_min h₁.rate_pos (half_pos hμ')
  have hC₂ : 0 < C₂ := lt_max_of_lt_right (by linarith)
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h₁.continuous i).comp continuous_snd) (fun _ => h₁.periodic) (fun _ => hinj)
    (show 0 < μ₂ / (8 * C₂ ^ 2) by positivity)
  have hslack : ∀ i, ∃ e, 0 < e ∧ ∀ a b, IsGap (B₁ i) a b → True →
      e ≤ contactIncrement (q i a) (q i b) := fun i =>
    (h₁.breaks i).exists_pos_forall_le_gap (fun _ _ _ _ => trivial)
      (fun a b k => by rw [(h₁.periodic i).int_mul k, (h₁.periodic i).int_mul k])
      fun a b hg _ =>
        lt_of_lt_of_le (mul_pos h₁.rate_pos (sub_pos.2 hg.2.2.1)) (h₁.rate i a b hg)
  choose e he0 he using hslack
  obtain ⟨e₀, he₀, he₀le⟩ := exists_pos_forall_le_of_finite e he0
  set T := min ξ (min (θ / 20) (min (μ₂ / (32 * C₂)) (c / 16)))
  have hT : 0 < T := lt_min hξ (lt_min (by positivity) (lt_min (by positivity) (by linarith)))
  have hT2 : 2 * T ≤ min (μ₂ / (16 * C₂)) (c / 8) := by
    have h1 : T ≤ min (μ₂ / (32 * C₂)) (c / 16) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * (μ₂ / (32 * C₂)) = μ₂ / (16 * C₂) := by ring
    refine le_min ?_ ?_ <;>
      linarith [min_le_left (μ₂ / (32 * C₂)) (c / 16), min_le_right (μ₂ / (32 * C₂)) (c / 16)]
  have hTc : 2 * T < c / 2 := (hT2.trans (min_le_right _ _)).trans_lt (by linarith)
  set ε := min ε₀ (min (T / E) (min (e₀ / (8 * R ^ 2)) (θ / (20 * R ^ 2)))) with hεdef
  have hεpos : 0 < ε :=
    lt_min hε₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε₀' : ε ∈ Set.Ioc (0 : ℝ) ε₀ := ⟨hεpos, min_le_left _ _⟩
  have hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 3) := ⟨hεpos, (min_le_left _ _).trans hε₀3⟩
  have hεE : E * ε ≤ T := by
    have h1 : ε ≤ T / E := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hE] at h1
    linarith
  have hεe : ε * (8 * R ^ 2) ≤ e₀ := by
    have h1 : ε ≤ e₀ / (8 * R ^ 2) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  have hεθ : ε * (20 * R ^ 2) ≤ θ := by
    have h1 : ε ≤ θ / (20 * R ^ 2) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨p, hpper, hppl, hp⟩ := h₁.exists_isVerticalPolygon hε
  obtain ⟨hP, hclose, hbadgap⟩ := hbounds ε hε₀' p hpper hppl hp
  have hcloseT : ∀ i t, ‖p i t - q i t‖ ≤ T := fun i t => (hclose i t).trans hεE
  have hsum : ∀ i a b, IsGap (B₁ i) a b →
      ε * (axisDistSq (q i a) + axisDistSq (q i b)) < contactIncrement (q i a) (q i b) :=
    fun i a b hg => by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add (axisDistSq_le (hRle i a))
        (axisDistSq_le (hRle i b))) hεpos.le
      linarith [(he₀le i).trans (he i a b hg trivial)]
  have hclear : IsClear (fun i => verticalBreaks (B₁ i) ε) p := by
    intro i x y hxy hneg s hs j t σ hσ hco
    obtain ⟨a, b, hg, hab, rfl, rfl⟩ := hbadgap i x y hxy hneg
    have hσκ : σ ≤ 1 - κ :=
      hsep _ _ p hP (fun i t => (hcloseT i t).trans (min_le_left _ _)) i s
        (hP.abs_add_abs_pos hxy hneg.ne hs) j t σ hσ hco
    obtain ⟨c', d, hg', hct, htd⟩ := (h₁.breaks j).exists_gap t
    have hsmall : cross2 (q j c') (q j d) < 0 →
        ε * (axisDistSq (q j c') + axisDistSq (q j d)) ≤ q j d 2 - q j c' 2 := fun hc' => by
      have h1 := hsum j c' d hg'
      unfold contactIncrement at h1
      linarith
    by_cases hold : ∃ s₀ ∈ Set.Icc a b, ∃ t₀ ∈ Set.Icc c' d, ∃ σ₀ ∈ Set.Icc (0 : ℝ) (1 - κ),
        Coincides (q i s₀) (q j t₀) σ₀
    · obtain ⟨s₀, hs₀, t₀, ht₀, σ₀, hσ₀, hco₀⟩ := hold
      refine h₁.not_coincides_vertical hflat₁ hne₁ hends hε hppl hp hg hab hg' hs₀ ht₀
        ⟨hσ₀.1, hσ₀.2.trans_lt (by linarith)⟩ hco₀ ?_ hxy hsmall hs ⟨hct, htd.le⟩ hσ hco
      have h1 := hsum i a b hg
      unfold contactIncrement at h1
      linarith
    · push Not at hold
      have hd := sub_pos.2 hg.2.2.1
      have hsI : s ∈ Set.Icc a b :=
        ⟨by linarith [hs.1, mul_pos hεpos hd], by linarith [hs.2, mul_pos hεpos hd]⟩
      have h1 := hθle i a b hg j c' d hg' hold s hsI t ⟨hct, htd.le⟩ σ ⟨hσ.1, hσκ⟩
      have h2 := coincidenceDefect_le (σ := σ) ⟨hσ.1, hσ.2.le⟩
        ((hcloseT i s).trans ((min_le_right _ _).trans (min_le_left _ _)))
        ((hcloseT j t).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [coincidenceDefect_eq_zero.2 hco] at h2
      linarith
  have hq₂ : IsTransPath B₁ γ₁ μ₂ C₂ q := h₁.mono hμ₂ (min_le_left _ _) (le_max_left _ _)
  have hP₂ : IsTransPath (fun i => verticalBreaks (B₁ i) ε) (ε * γ₁) μ₂ C₂ p :=
    hP.mono hμ₂ ((min_le_right _ _).trans (by linarith))
      ((le_max_right C (C' + 1)).trans' (by linarith))
  have hinjP := hq₂.injective_of_close hP₂ (hfar ())
    (fun i t => lt_of_le_of_lt (hcloseT i t) (by linarith))
  -- how far the vertical pieces may be turned
  obtain ⟨η, hη, hpert⟩ := hP.exists_bounds_of_close
  set μ₃ := μ' / 2 with hμ₃def
  set C₃ := C' + 1 with hC₃def
  have hP₃ : IsTransPath (fun i => verticalBreaks (B₁ i) ε) (ε * γ₁) μ₃ C₃ p :=
    hP.mono (half_pos hμ') (by linarith) (by linarith)
  obtain ⟨η', hη', hclearP⟩ := hP₃.exists_isClear_of_close hinjP hclear
  set ω := min η (min η' T) with hωdef
  have hω : 0 < ω := lt_min hη (lt_min hη' hT)
  have hB₂ := fun i => isBreakSet_verticalBreaks (h₁.breaks i) hε
  have hB₃ := fun i => isBreakSet_startBreaks (h₁.breaks i) hε
  -- the first turn
  have hev : ∀ i a b, IsGap (B₁ i) a b → ∀ᶠ e in 𝓝[>] (0 : ℝ), cross2 (q i a) (q i b) < 0 →
      ∀ D, D = bendPoint (q i a) (q i b) (q i a) 1 (q i a 2 + ε * axisDistSq (q i a)) e →
        IsBendVertex δ (q i a) (q i b) D ∧ 0 < cross2 (q i a) D ∧ cross2 D (q i b) < 0 ∧
        ‖D - (q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a)))‖ ≤ ω ∧
        μ₂ * (ε * (b - a)) ≤ contactIncrement (q i a) D ∧ ‖D - q i a‖ ≤ C₂ * (ε * (b - a)) ∧
        μ₂ * ((1 - ε) * (b - a)) ≤ contactIncrement D (q i b) ∧
        ‖q i b - D‖ ≤ C₂ * ((1 - ε) * (b - a)) := by
    intro i a b hg
    refine eventually_imp_distrib_left.2 fun hab => ?_
    obtain ⟨ga, gm, gb⟩ := (hB₂ i).2.2.2 a b hg
    obtain ⟨hpa, hpb, -, hbad⟩ := hp i a b hg
    obtain ⟨hb1, hb2⟩ := hbad hab
    have hd := sub_pos.2 hg.2.2.1
    obtain ⟨hτa, hτb⟩ := axisDistSq_pos_of_cross2_ne hab.ne
    have hεa := mul_pos hεpos hτa
    have hεb := mul_pos hεpos hτb
    have h1 := hsum i a b hg
    unfold contactIncrement at h1
    set τ := q i a 2 + ε * axisDistSq (q i a)
    have hv : (!₂[q i a 0, q i a 1, τ] : R3) =
        q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a)) :=
      ext3 (by simp) (by simp) (by simp [τ])
    have hμ₂' : μ₂ < μ' := (min_le_right _ _).trans_lt (by linarith)
    have hC₂' : C' < C₂ := lt_of_lt_of_le (by linarith) (le_max_right C (C' + 1))
    have r1 := hP.rate i _ _ ga
    have r2 := hP.rate i _ _ gm
    have r3 := hP.rate i _ _ gb
    have s1 := hP.speed i _ _ ga
    have s2 := hP.speed i _ _ gm
    have s3 := hP.speed i _ _ gb
    rw [hpa, hb1] at r1 s1
    rw [hb1, hb2] at r2 s2
    rw [hb2, hpb] at r3 s3
    have hlen₁ : 0 < ε * (b - a) := mul_pos hεpos hd
    have hlen₂ : 0 < (1 - ε) * (b - a) := mul_pos (by linarith [hε.2]) hd
    have ev1 := eventually_bendPoint_neg (A := q i a) (E := q i b) (P := q i a) (σ := 1) (h := τ)
      (f := fun D => μ₂ * (ε * (b - a)) - contactIncrement (q i a) D)
      (by unfold contactIncrement cross2; fun_prop) (by
        rw [hv]
        linarith [mul_lt_mul_of_pos_right hμ₂' hlen₁])
    have ev2 := eventually_bendPoint_neg (A := q i a) (E := q i b) (P := q i a) (σ := 1) (h := τ)
      (f := fun D => μ₂ * ((1 - ε) * (b - a)) - contactIncrement D (q i b))
      (by unfold contactIncrement cross2; fun_prop) (by
        rw [hv]
        simp [contactIncrement, cross2] at r2 r3 ⊢
        linarith [mul_lt_mul_of_pos_right hμ₂' hlen₂])
    have ev3 := eventually_bendPoint_neg (A := q i a) (E := q i b) (P := q i a) (σ := 1) (h := τ)
      (f := fun D => ‖D - q i a‖ - C₂ * (ε * (b - a))) (by fun_prop) (by
        rw [hv]
        linarith [mul_lt_mul_of_pos_right hC₂' hlen₁])
    have ev4 := eventually_bendPoint_neg (A := q i a) (E := q i b) (P := q i a) (σ := 1) (h := τ)
      (f := fun D => ‖q i b - D‖ - C₂ * ((1 - ε) * (b - a))) (by fun_prop) (by
        rw [hv]
        linarith [mul_lt_mul_of_pos_right hC₂' hlen₂, norm_sub_le_norm_sub_add_norm_sub (q i b)
          (q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b)))
          (q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a)))])
    have ev5 := eventually_bendPoint_neg (A := q i a) (E := q i b) (P := q i a) (σ := 1) (h := τ)
      (f := fun D => ‖D - (q i a + EuclideanSpace.single 2 (ε * axisDistSq (q i a)))‖ - ω)
      (by fun_prop) (by rw [hv, sub_self, norm_zero]; linarith)
    filter_upwards [ev1, ev2, ev3, ev4, ev5, eventually_isBendVertex_left hab
      (show q i a 2 < τ by simp [τ, hεa]) (show τ < q i b 2 by simp only [τ]; linarith) hδ] with
      e g1 g2 g3 g4 g5 ⟨g6, g7, g8⟩ D hD
    subst hD
    exact ⟨g6, g7, g8, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨e₁, he₁⟩ := (h₁.eventually_forall_gap (P := fun A E L e => cross2 A E < 0 →
    ∀ D, D = bendPoint A E A 1 (A 2 + ε * axisDistSq A) e →
      IsBendVertex δ A E D ∧ 0 < cross2 A D ∧ cross2 D E < 0 ∧
      ‖D - (A + EuclideanSpace.single 2 (ε * axisDistSq A))‖ ≤ ω ∧
      μ₂ * (ε * L) ≤ contactIncrement A D ∧ ‖D - A‖ ≤ C₂ * (ε * L) ∧
      μ₂ * ((1 - ε) * L) ≤ contactIncrement D E ∧ ‖E - D‖ ≤ C₂ * ((1 - ε) * L)) hev).exists
  let D₁ : R3 → R3 → R3 := fun A E => bendPoint A E A 1 (A 2 + ε * axisDistSq A) e₁
  obtain ⟨qm, hmper, hmpl, hm⟩ := h₁.exists_cutPath (M := 2) (by norm_num)
    (φ := startFraction ε) rfl rfl
    (fun k hk => by interval_cases k <;> simp [startFraction] <;> linarith [hε.1, hε.2])
    (fun i => (hB₃ i).1) (fun i x => Iff.rfl) fun A E _ => D₁ A E
  have hmval : ∀ i a b, IsGap (B₁ i) a b → qm i a = q i a ∧ qm i b = q i b ∧
      (¬cross2 (q i a) (q i b) < 0 → qm i (a + ε * (b - a)) = q i (a + ε * (b - a))) ∧
      (cross2 (q i a) (q i b) < 0 → qm i (a + ε * (b - a)) = D₁ (q i a) (q i b)) := by
    intro i a b hg
    obtain ⟨m0, m2, hk⟩ := hm i a b hg
    have m1 := hk 1 one_pos one_lt_two
    simp only [startFraction] at m1
    exact ⟨m0, m2, m1.1, m1.2⟩
  obtain ⟨hqs, -⟩ := hq₂.subdivide (fun i => (hB₃ i).1) fun i => (hB₃ i).2.1
  -- a part of an edge that is not clockwise
  have hgood : ∀ i a b x y, IsGap (B₁ i) a b → ¬cross2 (q i a) (q i b) < 0 →
      x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → ¬cross2 (q i x) (q i y) < 0 := by
    intro i a b x y hg hc hx hy hxy
    rw [h₁.cross2_of_gap hg hx hy, not_lt]
    exact mul_nonneg (div_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hg.2.2.1.le)) (not_lt.1 hc)
  have hεd : ∀ a b : ℝ, a < b →
      0 < ε * (b - a) ∧ ε * (b - a) < (1 - ε) * (b - a) ∧ (1 - ε) * (b - a) < b - a := fun a b hab =>
    ⟨mul_pos hεpos (sub_pos.2 hab), mul_lt_mul_of_pos_right (by linarith [hε.2]) (sub_pos.2 hab),
      by linarith [mul_pos hεpos (sub_pos.2 hab)]⟩
  have hqm : IsTransPath (fun i => startBreaks (B₁ i) ε) (ε * γ₁) μ₂ C₂ qm := by
    have key : ∀ i x y, IsGap (startBreaks (B₁ i) ε) x y →
        μ₂ * (y - x) ≤ contactIncrement (qm i x) (qm i y) ∧ ‖qm i y - qm i x‖ ≤ C₂ * (y - x) := by
      intro i x y hxy
      obtain ⟨a, b, hg, hcase⟩ := (hB₃ i).2.2.2.1 x y hxy
      obtain ⟨ma, mb, mgood, mbad⟩ := hmval i a b hg
      by_cases hc' : cross2 (q i a) (q i b) < 0
      · obtain ⟨-, -, -, -, g1, g2, g3, g4⟩ := he₁ i a b hg hc' _ rfl
        rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
        · rw [ma, mbad hc', add_sub_cancel_left]
          exact ⟨g1, g2⟩
        · rw [mb, mbad hc', show b - (a + ε * (b - a)) = (1 - ε) * (b - a) by ring]
          exact ⟨g3, g4⟩
      · have e : qm i x = q i x ∧ qm i y = q i y := by
          rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
          exacts [⟨ma, mgood hc'⟩, ⟨mgood hc', mb⟩]
        rw [e.1, e.2]
        exact ⟨hqs.rate i x y hxy, hqs.speed i x y hxy⟩
    exact ⟨hμ₂, hC₂, fun i => (hB₃ i).1, hmpl, hmper, fun i x y hxy => (key i x y hxy).1,
      fun i x y hxy => (key i x y hxy).2⟩
  have hmB : ∀ i, ∀ x ∈ B₁ i, qm i x = q i x := by
    intro i x hx
    obtain ⟨a, b, hg, hax, hxb⟩ := (h₁.breaks i).exists_gap x
    obtain rfl : x = a := le_antisymm (not_lt.1 fun hlt => hg.notMem hx hlt hxb) hax
    exact (hmval i x b hg).1
  have hbend₁ : IsBend B₁ (fun i => startBreaks (B₁ i) ε) δ q qm := by
    refine ⟨fun i => (hB₃ i).2.1, hmB, fun i a b hg hc' x hx hI => ?_, fun i a b hg hc' => ?_⟩
    · obtain ⟨g1, g2⟩ := (hB₃ i).2.2.2.2 a b hg
      obtain ⟨ma, mb, mgood, -⟩ := hmval i a b hg
      rcases hI.1.eq_or_lt with rfl | hax
      · exact ma
      rcases hI.2.eq_or_lt with rfl | hxb
      · exact mb
      rcases lt_trichotomy x (a + ε * (b - a)) with h1 | rfl | h1
      · exact (g1.notMem hx hax h1).elim
      · exact mgood hc'
      · exact (g2.notMem hx h1 hxb).elim
    · refine ⟨_, ((hB₃ i).2.2.2.2 a b hg).1, ((hB₃ i).2.2.2.2 a b hg).2, ?_⟩
      rw [(hmval i a b hg).2.2.2 hc']
      exact (he₁ i a b hg hc' _ rfl).1
  have hmclose : ∀ i t, ‖qm i t - q i t‖ ≤ 2 * T := by
    intro i t
    refine IsPLPath.norm_sub_le_of_breaks (hB₃ i).1 (hqs.pl i) (hmpl i) (fun x hx => ?_) t
    obtain ⟨a, b, hg, k, hk, rfl⟩ := hx
    obtain ⟨ma, -, mgood, mbad⟩ := hmval i a b hg
    interval_cases k
    · simp [startFraction, ma]
      linarith
    · simp only [startFraction]
      by_cases hc' : cross2 (q i a) (q i b) < 0
      · rw [mbad hc']
        refine (norm_sub_le_norm_sub_add_norm_sub _ (p i (a + ε * (b - a))) _).trans ?_
        rw [((hp i a b hg).2.2.2 hc').1]
        have g := (he₁ i a b hg hc' _ rfl).2.2.2.1
        have g' := hcloseT i (a + ε * (b - a))
        rw [((hp i a b hg).2.2.2 hc').1] at g'
        linarith [(min_le_right η (min η' T)).trans (min_le_right η' T)]
      · rw [mgood hc', sub_self, norm_zero]
        linarith
  refine ⟨_, _, μ₂, C₂, qm, hqm, hbend₁,
    hbend₁.mixInjective_of_close h₁.breaks hqs hqm hq₂ (hfar ()) hTc
      (fun i t => by rw [sub_self, norm_zero]; linarith) hmclose,
    fun δ' hδ' => ?_⟩
  -- the second turn
  have hev₂ : ∀ i a b, IsGap (B₁ i) a b → ∀ᶠ e in 𝓝[>] (0 : ℝ), cross2 (q i a) (q i b) < 0 →
      ∀ D, D = bendPoint (D₁ (q i a) (q i b)) (q i b) (q i b) (-1)
          (q i b 2 - ε * axisDistSq (q i b)) e →
        IsBendVertex δ' (D₁ (q i a) (q i b)) (q i b) D ∧ 0 < cross2 D (q i b) ∧
        ‖D - (q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b)))‖ ≤ ω := by
    intro i a b hg
    refine eventually_imp_distrib_left.2 fun hab => ?_
    obtain ⟨-, -, hc₁, -, -, -, -, -⟩ := he₁ i a b hg hab _ rfl
    have hεb := mul_pos hεpos (axisDistSq_pos_of_cross2_ne hab.ne).2
    have h1 := hsum i a b hg
    unfold contactIncrement at h1
    set τ := q i b 2 - ε * axisDistSq (q i b)
    have hv : (!₂[q i b 0, q i b 1, τ] : R3) =
        q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b)) :=
      ext3 (by simp) (by simp) (by simp [τ])
    filter_upwards [eventually_isBendVertex_right (A := D₁ (q i a) (q i b)) (h := τ) hc₁
      (show D₁ (q i a) (q i b) 2 < τ by simp [D₁, τ]; linarith) (by simp [τ, hεb]) hδ',
      eventually_bendPoint_neg (A := D₁ (q i a) (q i b)) (E := q i b) (P := q i b) (σ := -1)
        (h := τ) (f := fun D => ‖D - (q i b - EuclideanSpace.single 2 (ε * axisDistSq (q i b)))‖ - ω)
        (by fun_prop) (by rw [hv, sub_self, norm_zero]; linarith)] with e ⟨g1, _, g3⟩ g4 D hD
    subst hD
    exact ⟨g1, g3, by linarith⟩
  obtain ⟨e₂, he₂⟩ := (h₁.eventually_forall_gap (P := fun A E _ e => cross2 A E < 0 →
    ∀ D, D = bendPoint (D₁ A E) E E (-1) (E 2 - ε * axisDistSq E) e →
      IsBendVertex δ' (D₁ A E) E D ∧ 0 < cross2 D E ∧
      ‖D - (E - EuclideanSpace.single 2 (ε * axisDistSq E))‖ ≤ ω) hev₂).exists
  obtain ⟨p', hp'per, hp'pl, hp'⟩ := h₁.exists_cutPath (M := 3) (by norm_num)
    (φ := verticalFraction ε) rfl rfl
    (fun k hk => by interval_cases k <;> simp [verticalFraction] <;> linarith [hε.1, hε.2])
    (fun i => (hB₂ i).1) (fun i x => Iff.rfl) fun A E k => if k = 1 then D₁ A E
      else bendPoint (D₁ A E) E E (-1) (E 2 - ε * axisDistSq E) e₂
  have hval' : ∀ i a b, IsGap (B₁ i) a b → p' i a = q i a ∧ p' i b = q i b ∧
      (¬cross2 (q i a) (q i b) < 0 → p' i (a + ε * (b - a)) = q i (a + ε * (b - a)) ∧
        p' i (a + (1 - ε) * (b - a)) = q i (a + (1 - ε) * (b - a))) ∧
      (cross2 (q i a) (q i b) < 0 → p' i (a + ε * (b - a)) = D₁ (q i a) (q i b) ∧
        p' i (a + (1 - ε) * (b - a)) = bendPoint (D₁ (q i a) (q i b)) (q i b) (q i b) (-1)
          (q i b 2 - ε * axisDistSq (q i b)) e₂) := by
    intro i a b hg
    obtain ⟨h0, h3, hk⟩ := hp' i a b hg
    have h1 := hk 1 one_pos (by norm_num)
    have h2 := hk 2 two_pos (by norm_num)
    simp [verticalFraction] at h1 h2
    exact ⟨h0, h3, fun hc' => ⟨h1.1 (not_lt.1 hc'), h2.1 (not_lt.1 hc')⟩,
      fun hc' => ⟨h1.2 hc', h2.2 hc'⟩⟩
  have hclose' : ∀ i, ∀ x ∈ verticalBreaks (B₁ i) ε, ‖p' i x - p i x‖ ≤ ω := by
    intro i x hx
    obtain ⟨a, b, hg, k, hk, rfl⟩ := hx
    obtain ⟨hpa, -, hpgood, hpbad⟩ := hp i a b hg
    obtain ⟨hpa', -, hpgood', hpbad'⟩ := hval' i a b hg
    interval_cases k
    · simp [verticalFraction, hpa, hpa', hω.le]
    all_goals simp only [verticalFraction]
    · by_cases hc' : cross2 (q i a) (q i b) < 0
      · rw [(hpbad hc').1, (hpbad' hc').1]
        exact (he₁ i a b hg hc' _ rfl).2.2.2.1
      · rw [(hpgood hc').1, (hpgood' hc').1, sub_self, norm_zero]
        exact hω.le
    · by_cases hc' : cross2 (q i a) (q i b) < 0
      · rw [(hpbad hc').2, (hpbad' hc').2]
        exact (he₂ i a b hg hc' _ rfl).2.2
      · rw [(hpgood hc').2, (hpgood' hc').2, sub_self, norm_zero]
        exact hω.le
  obtain ⟨hP', -⟩ := hpert p' hp'per hp'pl
    fun i x hx => (hclose' i x hx).trans (min_le_left _ _)
  have hclose'' : ∀ i t, ‖p' i t - p i t‖ ≤ ω :=
    fun i t => IsPLPath.norm_sub_le_of_breaks (hB₂ i).1 (hppl i) (hp'pl i) (hclose' i) t
  have hP'₂ : IsTransPath (fun i => verticalBreaks (B₁ i) ε) (ε * γ₁) μ₂ C₂ p' :=
    hP'.mono hμ₂ (min_le_right _ _) (le_max_right _ _)
  have hcloseq : ∀ i t, ‖p' i t - q i t‖ ≤ 2 * T := fun i t => by
    linarith [norm_sub_le_norm_sub_add_norm_sub (p' i t) (p i t) (q i t), hclose'' i t,
      hcloseT i t, (min_le_right η (min η' T)).trans (min_le_right η' T)]
  have hbend₂ : IsBend (fun i => startBreaks (B₁ i) ε) (fun i => verticalBreaks (B₁ i) ε) δ' qm
      p' := by
    have heq : ∀ i, ∀ x ∈ startBreaks (B₁ i) ε, p' i x = qm i x := by
      intro i x hx
      obtain ⟨a, b, hg, k, hk, rfl⟩ := hx
      obtain ⟨ma, -, mgood, mbad⟩ := hmval i a b hg
      obtain ⟨pa, -, pgood, pbad⟩ := hval' i a b hg
      interval_cases k
      · simp [startFraction, ma, pa]
      · simp only [startFraction]
        by_cases hc' : cross2 (q i a) (q i b) < 0
        · rw [mbad hc', (pbad hc').1]
        · rw [mgood hc', (pgood hc').1]
    refine ⟨fun i => (hB₃ i).2.2.1, heq, fun i x y hxy hneg z hz hI => ?_,
      fun i x y hxy hneg => ?_⟩
    · rcases hI.1.eq_or_lt with rfl | hxz
      · exact heq i _ hxy.1
      rcases hI.2.eq_or_lt with rfl | hzy
      · exact heq i _ hxy.2.1
      obtain ⟨a, b, hg, hcase⟩ := (hB₃ i).2.2.2.1 x y hxy
      obtain ⟨g1, g2, g3⟩ := (hB₂ i).2.2.2 a b hg
      rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
      · exact (g1.notMem hz hxz hzy).elim
      obtain ⟨ma, mb, mgood, mbad⟩ := hmval i a b hg
      have hc' : ¬cross2 (q i a) (q i b) < 0 := fun hc' => hneg <| by
        rw [mbad hc', mb]
        exact (he₁ i a b hg hc' _ rfl).2.2.1
      rcases lt_trichotomy z (a + (1 - ε) * (b - a)) with h1 | rfl | h1
      · exact (g2.notMem hz hxz h1).elim
      · rw [((hval' i a b hg).2.2.1 hc').2, hqm.apply_of_gap hxy hI, mgood hc', mb,
          hqs.apply_of_gap hxy hI]
      · exact (g3.notMem hz h1 hzy).elim
    · obtain ⟨a, b, hg, hcase⟩ := (hB₃ i).2.2.2.1 x y hxy
      obtain ⟨ma, mb, mgood, mbad⟩ := hmval i a b hg
      obtain ⟨hd1, hd2, hd3⟩ := hεd a b hg.2.2.1
      by_cases hc' : cross2 (q i a) (q i b) < 0
      · rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
        · rw [ma, mbad hc'] at hneg
          exact absurd hneg (he₁ i a b hg hc' _ rfl).2.1.le.not_gt
        · refine ⟨_, ((hB₂ i).2.2.2 a b hg).2.1, ((hB₂ i).2.2.2 a b hg).2.2, ?_⟩
          rw [mbad hc', mb, ((hval' i a b hg).2.2.2 hc').2]
          exact (he₂ i a b hg hc' _ rfl).1
      · exfalso
        rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
        · rw [ma, mgood hc'] at hneg
          exact hgood i a b a _ hg hc' ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
            (by linarith) hneg
        · rw [mb, mgood hc'] at hneg
          exact hgood i a b _ b hg hc' ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
            (by linarith) hneg
  obtain ⟨hqm₂, -⟩ := hqm.subdivide (fun i => (hB₂ i).1) fun i => (hB₃ i).2.2.1
  refine ⟨_, _, μ₃, C₃, p', mul_pos hεpos hγ₁, hP', hbend₂,
    hbend₂.mixInjective_of_close (fun i => (hB₃ i).1) hqm₂ hP'₂ hq₂ (hfar ()) hTc hmclose hcloseq,
    hclearP p' hP' (fun i t => (hclose'' i t).trans ((min_le_right _ _).trans (min_le_left _ _)))
      fun i x y hxy hneg => ?_,
    fun L hL => hq₂.nearTransverseIso_of_close hP'₂ (hfar ()) hc
      (fun i t => (hcloseq i t).trans hT2) hL⟩
  -- only the middles of the clockwise edges are clockwise
  obtain ⟨a, b, hg, hcase⟩ := (hB₂ i).2.2.1 x y hxy
  obtain ⟨hpa, hpb, hpgood, hpbad⟩ := hp i a b hg
  obtain ⟨hpa', hpb', hpgood', hpbad'⟩ := hval' i a b hg
  by_cases hc' : cross2 (q i a) (q i b) < 0
  · rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
    · rw [hpa', (hpbad' hc').1] at hneg
      exact absurd hneg (he₁ i a b hg hc' _ rfl).2.1.le.not_gt
    · rw [(hpbad hc').1, (hpbad hc').2]
      simpa [cross2] using hc'
    · rw [(hpbad' hc').2, hpb'] at hneg
      exact absurd hneg (he₂ i a b hg hc' _ rfl).2.1.le.not_gt
  · rcases hcase with ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ | ⟨e₁', e₂'⟩ <;> subst x y
    · rw [hpa', (hpgood' hc').1] at hneg
      rwa [hpa, (hpgood hc').1]
    · rw [(hpgood' hc').1, (hpgood' hc').2] at hneg
      rwa [(hpgood hc').1, (hpgood hc').2]
    · rw [(hpgood' hc').2, hpb'] at hneg
      rwa [(hpgood hc').2, hpb]

/-- **A clear polygon.**  An injective flat transverse polygon without radial edges may be
replaced by a clear one without radial edges, without changing the transverse isotopy class of
the nearby links. -/
theorem exists_clear (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) (hflat : IsFlat B q)
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3), 0 < γ' ∧
      IsTransPath B' γ' μ' C' q' ∧
      (∀ i j s t, q' i s = q' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ i a b, IsGap (B' i) a b → cross2 (q' i a) (q' i b) ≠ 0) ∧ IsClear B' q' ∧
      NearTransverseIso q' L := by
  obtain ⟨B₁, γ₁, hB₁, hsub₁, hbends⟩ := h.exists_clear_bends hinj hne hflat
  obtain ⟨Bm, γm, μm, Cm, qm, hqm, hbend₁, -, hbends₂⟩ := hbends 1 one_pos
  obtain ⟨B', γ', μ', C', q', hγ', h', hbend₂, hmix, hclear, hclass⟩ := hbends₂ 1 one_pos
  obtain ⟨h₁, hcr⟩ := h.subdivide hB₁ hsub₁
  refine ⟨B', γ', μ', C', q', hγ', h', hmix.injective,
    fun i x y hxy => hbend₂.cross2_ne hqm (fun i x y hxy => hbend₁.cross2_ne h₁
      (fun i x y hxy => ?_) hxy) hxy, hclear, hclass L hL⟩
  obtain ⟨a, b, hg, -, -, he⟩ := hcr i x y hxy
  rw [he]
  exact mul_ne_zero (div_pos (sub_pos.2 hxy.2.2.1) (sub_pos.2 hg.2.2.1)).ne' (hne i a b hg)

end IsTransPath

end Knot
