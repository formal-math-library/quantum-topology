/-
Kirby tangles side by side that pass each other.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.CrossedStrands
import Canon.Lemmas.Kirby.EmbeddedTangle.Stages

/-!
# Kirby tangles that pass each other

Two Kirby tangles stand side by side, and above them their strands pass each other.  The tangles may
be moved along the strands: they then stand in the other order, and the strands pass each other
below them.

## Main results

* `Kirby.CubeTangle.exists_isIsotopic_crossing`: this isotopy.
-/

open CategoryTheory Filter Function Manifold Set TangleB Topology
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbySteps
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X' Y' A B A' B' : Finset ℝ} {K : CubeTangle X Y} {K' : CubeTangle X' Y'}
  {H : CubeTangle A B} {H' : CubeTangle A' B'} {φ : ℝ → ℝ × ℝ → ℝ × ℝ} {τ c : ℝ → ℝ}

/-- Where the halves of the rectangle change places, the direction to the front is kept. -/
theorem exists_fderiv_boxMotion_exchange {U : Set (ℝ × ℝ)} (hφ : IsSupportedFamily U φ)
    (hc : ContDiff ℝ ∞ c) {v : ℝ × ℝ × ℝ}
    (h : ∀ᶠ q in 𝓝 (v.1, v.2.1), ∀ t, φ t q = exchange (τ t) q) : ∃ α : ℝ, 0 < α ∧
      fderiv ℝ (boxMotion φ c) v (0, -1, 0) = α • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have h0 : 0 < 1 - 3 / 4 * exchangeDepth (τ (c v.2.2)) := by
    linarith [(exchangeDepth_mem (τ (c v.2.2))).2]
  refine ⟨_, h0, ?_⟩
  have h1 : HasDerivAt (fun r : ℝ => v + r • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) (0, -1, 0) 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ), (0 : ℝ))).const_add v
    rwa [one_smul] at h0
  have h2 : HasFDerivAt (boxMotion φ c) (fderiv ℝ (boxMotion φ c) v)
      (v + (0 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_boxMotion hφ.1 hc).differentiable (by simp) v).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  refine h3.unique (HasDerivAt.congr_of_eventuallyEq
    (f := fun r : ℝ => boxMotion φ c v + r • (1 - 3 / 4 * exchangeDepth (τ (c v.2.2))) •
      ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ?_ ?_)
  · have h4 := ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 - 3 / 4 * exchangeDepth (τ (c v.2.2))) •
      ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))).const_add (boxMotion φ c v)
    rwa [one_smul] at h4
  · have h5 : Tendsto (fun r : ℝ => (v.1, v.2.1 - r)) (𝓝 0) (𝓝 (v.1, v.2.1)) := by
      have h6 : Continuous fun r : ℝ => (v.1, v.2.1 - r) := by fun_prop
      simpa using h6.tendsto 0
    filter_upwards [h5.eventually h] with r hr
    have e : v + r • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (v.1, v.2.1 - r, v.2.2) :=
      Prod.ext (by simp) (Prod.ext (by simp [sub_eq_add_neg]) (by simp))
    simp only [comp_apply, e, boxMotion, hr, h.self_of_nhds _, exchange]
    split_ifs <;> refine Prod.ext (by simp) (Prod.ext ?_ (by simp)) <;> simp <;> ring

/-- The level of a point of a Kirby tangle in the cube. -/
theorem mem_rectangle_of_mem_undotted (K : CubeTangle X Y) {p : ℝ × ℝ × ℝ} (hp : p ∈ K.undotted) :
    (p.1, p.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  have h := K.toKirbyTangle.mem_openBox_or_mem_endLines hp
  rw [K.width_eq, K.height_eq] at h
  rcases h with ⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, h3, -⟩
  · exact ⟨⟨h1, h2⟩, h3, h4⟩
  · exact ⟨⟨h1, h2⟩, by simp [h3]⟩

/-- The halves of the cube change places. -/
def swapHalves (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((exchange 1 (p.1, p.2.1)).1, (exchange 1 (p.1, p.2.1)).2, p.2.2)

theorem swapHalves_left {q : ℝ × ℝ × ℝ} (h : q.1 < 1) :
    swapHalves (q.1 / 2, q.2) = ((q.1 + 1) / 2, q.2) := by
  simp only [swapHalves, exchange_one]
  rw [if_pos (by linarith)]
  exact Prod.ext (by simp only; ring) rfl

theorem swapHalves_right {q : ℝ × ℝ × ℝ} (h : 0 < q.1) :
    swapHalves ((q.1 + 1) / 2, q.2) = (q.1 / 2, q.2) := by
  simp only [swapHalves, exchange_one]
  rw [if_neg (by linarith)]
  exact Prod.ext (by simp only; ring) rfl

/-- Kirby tangles side by side in the other order. -/
theorem IsHalves.eq_swapHalves (h : K.IsHalves K' H) (h' : K'.IsHalves K H') :
    H'.undotted = swapHalves '' H.undotted ∧ H'.disks = (swapHalves '' ·) '' H.disks := by
  rw [h.1, h.2, h'.1, h'.2, image_union, image_union, union_comm]
  simp only [image_image]
  refine ⟨congrArg₂ _ (image_congr fun q hq => (swapHalves_left ?_).symm)
    (image_congr fun q hq => (swapHalves_right ?_).symm), ?_⟩
  · exact (K.mem_rectangle_of_mem_undotted hq).1.2
  · exact (K'.mem_rectangle_of_mem_undotted hq).1.1
  rw [union_comm]
  exact congrArg₂ _ (image_congr fun Δ hΔ => image_congr fun q hq =>
    (swapHalves_left (subset_openBox_of_mem_disks hΔ hq).2.1).symm)
    (image_congr fun Δ hΔ => image_congr fun q hq =>
      (swapHalves_right (subset_openBox_of_mem_disks hΔ hq).1).symm)

/-- Kirby tangles side by side stay away from the faces of the halves of the cube. -/
theorem IsHalves.exists_window (h : K.IsHalves K' H) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
    (∀ p ∈ H.support, (p.1, p.2.1) ∈ exchangeWindow δ) ∧
      (∀ p ∈ ⋃₀ H.disks, p.2.2 ∈ Icc δ (1 - δ)) ∧
        (∀ z ∈ Icc 0 δ, ∀ x y, (x, y, z) ∈ H.undotted ↔ (x, y, 0) ∈ H.undotted) ∧
          ∀ z ∈ Icc (1 - δ) 1, ∀ x y, (x, y, z) ∈ H.undotted ↔ (x, y, 1) ∈ H.undotted := by
  have hC := H.isCompact_sUnion_disks
  have hpt : ∀ p ∈ H.support,
      (p.1, p.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ p.1 ≠ 1 / 2 := by
    have hl : ∀ q : ℝ × ℝ × ℝ, (q.1, q.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 →
        ((q.1 / 2, q.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ q.1 / 2 ≠ 1 / 2) ∧
          (((q.1 + 1) / 2, q.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧ (q.1 + 1) / 2 ≠ 1 / 2) := by
      rintro q ⟨⟨h1, h2⟩, h3⟩
      simp only at h1 h2
      exact ⟨⟨⟨⟨by simp only; linarith, by simp only; linarith⟩, h3⟩, by linarith⟩,
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, h3⟩, by linarith⟩
    have hd : ∀ {Z W : Finset ℝ} {M : CubeTangle Z W}, ∀ Δ ∈ M.disks, ∀ q ∈ Δ,
        (q.1, q.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun Δ hΔ q hq =>
      have h := subset_openBox_of_mem_disks hΔ hq
      ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2.1⟩
    rw [support, h.1, h.2]
    rintro p ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨_, ⟨Δ, hΔ, rfl⟩ | ⟨Δ, hΔ, rfl⟩, q, hq, rfl⟩)
    · exact (hl q (K.mem_rectangle_of_mem_undotted hq)).1
    · exact (hl q (K'.mem_rectangle_of_mem_undotted hq)).2
    · exact (hl q (hd Δ hΔ q hq)).1
    · exact (hl q (hd Δ hΔ q hq)).2
  have hpos : ∀ p ∈ H.support,
      0 < min (min p.1 (1 - p.1)) (min |p.1 - 1 / 2| (1 - |p.2.1|)) := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpt p hp
    exact lt_min (lt_min h1.1 (sub_pos.2 h1.2))
      (lt_min (abs_pos.2 (sub_ne_zero.2 h3)) (sub_pos.2 (abs_lt.2 h2)))
  have hbox : ∀ p ∈ ⋃₀ H.disks, 0 < min p.2.2 (1 - p.2.2) := fun p ⟨Δ, hΔ, hp⟩ =>
    have h := (subset_openBox_of_mem_disks hΔ hp).2.2.2.2
    lt_min h.1 (sub_pos.2 h.2)
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_le_abs_sub H.isCompact_support
    (f := fun p => min (min p.1 (1 - p.1)) (min |p.1 - 1 / 2| (1 - |p.2.1|))) (ζ := 0)
    (by fun_prop) fun p hp => (hpos p hp).ne'
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_forall_le_abs_sub hC (f := fun p => min p.2.2 (1 - p.2.2))
    (ζ := 0) (by fun_prop) fun p hp => (hbox p hp).ne'
  obtain ⟨δ₃, hδ₃, h₃⟩ := H.exists_forall_mem_undotted_iff ⟨le_rfl, zero_le_one⟩
    (H.hasVerticalEnds.isVerticalAt (Or.inl rfl))
  obtain ⟨δ₄, hδ₄, h₄⟩ := H.exists_forall_mem_undotted_iff ⟨zero_le_one, le_rfl⟩
    (H.hasVerticalEnds.isVerticalAt (Or.inr H.height_eq.symm))
  obtain ⟨δ, hδ, h⟩ : ∃ δ, 0 < δ ∧ δ < min (1 / 4) (min (min δ₁ δ₂) (min δ₃ δ₄)) :=
    exists_between (by positivity)
  simp only [lt_min_iff] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨δ, hδ, h0, fun p hp => ?_, fun p hp => ?_, fun z hz => h₃ z ⟨hz.1, by linarith [hz.2]⟩ ?_,
    fun z hz => h₄ z ⟨by linarith [hz.1], hz.2⟩ ?_⟩
  · have h5 := h₁ p hp
    rw [sub_zero, abs_of_pos (hpos p hp)] at h5
    simp only [le_min_iff] at h5
    obtain ⟨⟨h6, h7⟩, h8, h9⟩ := h5
    have h10 := abs_le.1 (show |p.2.1| ≤ 1 - δ by linarith)
    refine ⟨?_, by linarith [h10.1], h10.2⟩
    rcases le_abs.1 h8 with h | h
    · exact Or.inr ⟨by simp only; linarith, by simp only; linarith⟩
    · exact Or.inl ⟨by simp only; linarith, by simp only; linarith⟩
  · have h5 := h₂ p hp
    rw [sub_zero, abs_of_pos (hbox p hp), le_min_iff] at h5
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  · rw [sub_zero, abs_of_nonneg hz.1]
    exact hz.2.trans_lt h3
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)]
    linarith [hz.1]

theorem exchangeShift_of_le {z : ℝ} (h : z ≤ 1 / 4) : exchangeShift z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem exchangeShift_of_ge {z : ℝ} (h : 3 / 4 ≤ z) : exchangeShift z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The points at the top. -/
theorem mem_undotted_one (K : CubeTangle X Y) {x y : ℝ} :
    (x, y, 1) ∈ K.undotted ↔ x ∈ Y ∧ y = 0 := by
  refine ⟨fun hp => ?_, fun ⟨hx, h⟩ => h ▸ (K.mem_target_iff _).1 hx⟩
  have h := K.toKirbyTangle.mem_openBox_or_mem_endLines hp
  rw [K.width_eq, K.height_eq] at h
  obtain rfl : y = 0 := h.elim (fun h => absurd h.2.2.2.2.2 (lt_irrefl 1)) fun h => h.2.2.1
  exact ⟨(K.mem_target_iff _).2 hp, rfl⟩

/-- The points at the bottom. -/
theorem mem_undotted_zero (K : CubeTangle X Y) {x y : ℝ} :
    (x, y, 0) ∈ K.undotted ↔ x ∈ X ∧ y = 0 := by
  refine ⟨fun hp => ?_, fun ⟨hx, h⟩ => h ▸ (K.mem_source_iff _).1 hx⟩
  have h := K.toKirbyTangle.mem_openBox_or_mem_endLines hp
  rw [K.width_eq, K.height_eq] at h
  obtain rfl : y = 0 := h.elim (fun h => absurd h.2.2.2.2.1 (lt_irrefl 0)) fun h => h.2.2.1
  exact ⟨(K.mem_source_iff _).2 hp, rfl⟩

/-- The strands pass each other above the Kirby tangle `H`. -/
theorem IsStack.eq_boxMotion_above {S : CubeTangle B B'} {L : CubeTangle A B'} (hL : H.IsStack S L)
    (hS : ∀ p, p ∈ S.undotted ↔
      p.2.2 ∈ Icc 0 1 ∧ ∃ b ∈ B, (p.1, p.2.1) = φ (exchangeShift p.2.2) (b, 0))
    (h0 : ∀ q, φ 0 q = q) : L.undotted = boxMotion φ (fun z => exchangeShift (2 * z - 1)) ''
      {v | v.2.2 ∈ Icc 0 1 ∧ (v.1, v.2.1, min 1 (2 * v.2.2)) ∈ H.undotted} := by
  rw [hL.1]
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · have hz := mem_Icc_of_mem_undotted hq
      refine ⟨(q.1, q.2.1, q.2.2 / 2), ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩,
        boxMotion_of_eq ?_⟩
      · simp only [mul_div_cancel₀ q.2.2 two_ne_zero, min_eq_right hz.2]
        exact hq
      · simp only [mul_div_cancel₀ q.2.2 two_ne_zero]
        rw [exchangeShift_of_le (by linarith [hz.2]), h0]
    · obtain ⟨hz, b, hb, e⟩ := (hS q).1 hq
      have e2 : 2 * ((q.2.2 + 1) / 2) = q.2.2 + 1 := by ring
      refine ⟨(b, 0, (q.2.2 + 1) / 2), ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩, ?_⟩
      · simp only [e2]
        rw [min_eq_left (by linarith [hz.1]), mem_undotted_one]
        exact ⟨hb, rfl⟩
      · simp only [boxMotion, e2, add_sub_cancel_right, ← e]
  · rintro _ ⟨v, ⟨hz, hv⟩, rfl⟩
    rcases le_total (2 * v.2.2) 1 with h | h
    · rw [min_eq_right h] at hv
      refine Or.inl ⟨_, hv, ?_⟩
      simp only [mul_div_cancel_left₀ v.2.2 two_ne_zero]
      rw [boxMotion_of_eq]
      rw [exchangeShift_of_le (by linarith), h0]
    · rw [min_eq_left h, mem_undotted_one] at hv
      refine Or.inr ⟨((boxMotion φ (fun z => exchangeShift (2 * z - 1)) v).1,
        (boxMotion φ (fun z => exchangeShift (2 * z - 1)) v).2.1, 2 * v.2.2 - 1),
        (hS _).2 ⟨⟨by linarith, by linarith [hz.2]⟩, v.1, hv.1, ?_⟩, ?_⟩
      · simp only [boxMotion, hv.2]
      · simp only [sub_add_cancel, mul_div_cancel_left₀ v.2.2 two_ne_zero]
        rfl

/-- The strands pass each other below the Kirby tangle that arises when the halves of `H` have
changed places. -/
theorem IsStack.eq_boxMotion_below {S : CubeTangle A A'} {R : CubeTangle A B'} (hR : S.IsStack H' R)
    (hS : ∀ p, p ∈ S.undotted ↔
      p.2.2 ∈ Icc 0 1 ∧ ∃ a ∈ A, (p.1, p.2.1) = φ (exchangeShift p.2.2) (a, 0))
    (h1 : H'.undotted = boxMotion φ 1 '' H.undotted) :
    R.undotted = boxMotion φ (fun z => exchangeShift (2 * z)) ''
      {v | v.2.2 ∈ Icc 0 1 ∧ (v.1, v.2.1, max 0 (2 * v.2.2 - 1)) ∈ H.undotted} := by
  rw [hR.1, h1]
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨q, hq, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    · obtain ⟨hz, a, ha, e⟩ := (hS q).1 hq
      refine ⟨(a, 0, q.2.2 / 2), ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩, ?_⟩
      · simp only [mul_div_cancel₀ q.2.2 two_ne_zero]
        rw [max_eq_left (by linarith [hz.2]), mem_undotted_zero]
        exact ⟨ha, rfl⟩
      · simp only [boxMotion, mul_div_cancel₀ q.2.2 two_ne_zero, ← e]
    · have hz := mem_Icc_of_mem_undotted hq
      have e2 : 2 * ((q.2.2 + 1) / 2) = q.2.2 + 1 := by ring
      refine ⟨(q.1, q.2.1, (q.2.2 + 1) / 2), ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩, ?_⟩
      · simp only [e2, add_sub_cancel_right, max_eq_right hz.1]
        exact hq
      · simp only [boxMotion, e2]
        rw [exchangeShift_of_ge (by linarith [hz.1])]
        rfl
  · rintro _ ⟨v, ⟨hz, hv⟩, rfl⟩
    rcases le_total (2 * v.2.2) 1 with h | h
    · rw [max_eq_left (by linarith), mem_undotted_zero] at hv
      refine Or.inl ⟨((boxMotion φ (fun z => exchangeShift (2 * z)) v).1,
        (boxMotion φ (fun z => exchangeShift (2 * z)) v).2.1, 2 * v.2.2),
        (hS _).2 ⟨⟨by linarith [hz.1], h⟩, v.1, hv.1, ?_⟩, ?_⟩
      · simp only [boxMotion, hv.2]
      · simp only [mul_div_cancel_left₀ v.2.2 two_ne_zero]
        rfl
    · rw [max_eq_right (by linarith)] at hv
      refine Or.inr ⟨_, ⟨_, hv, rfl⟩, ?_⟩
      simp only [boxMotion, sub_add_cancel, mul_div_cancel_left₀ v.2.2 two_ne_zero]
      rw [exchangeShift_of_ge (by linarith)]
      rfl

/-- The points of Kirby tangles side by side. -/
theorem IsHalves.mem_undotted (h : K.IsHalves K' H) {x : ℝ} {p : ℝ × ℝ} :
    (x, p) ∈ H.undotted ↔ (2 * x, p) ∈ K.undotted ∨ (2 * x - 1, p) ∈ K'.undotted := by
  rw [h.1]
  constructor
  · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    · exact Or.inl (by rwa [mul_div_cancel₀ _ two_ne_zero])
    · exact Or.inr (by rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right])
  · rintro (h | h)
    · exact Or.inl ⟨_, h, by simp⟩
    · exact Or.inr ⟨_, h, by simp⟩

/-- **Kirby tangles pass each other.**  Let `K` and `K'` stand side by side, in `H` with `K` on the
left and in `H'` with `K` on the right.  Then `H` below the crossing of its upper strands is
isotopic to `H'` above the crossing of its lower strands. -/
theorem exists_isIsotopic_crossing (h : K.IsHalves K' H) (h' : K'.IsHalves K H') :
    ∃ (S : CubeTangle B B') (S' : CubeTangle A A'),
      S.IsPlain (β_ (bundle Y.card) (bundle Y'.card)).hom ∧
        S'.IsPlain (β_ (bundle X.card) (bundle X'.card)).hom ∧
          ∀ L R : CubeTangle A B', H.IsStack S L → S'.IsStack H' R → L.IsIsotopic R := by
  obtain ⟨δ, hδ, hδ4, hwin, hdisk, hbot, htop⟩ := h.exists_window
  obtain ⟨φ, τ, hφ, hτ, hτ0, hτ1, hφτ⟩ := exists_isSupportedFamily_exchange hδ
  have hφp : ∀ p ∈ H.support,
      ∀ᶠ q in 𝓝 (p.1, p.2.1), ∀ t, φ t q = exchange (τ t) q := fun p hp =>
    hφτ.filter_mono (nhds_le_nhdsSet (hwin p hp))
  have hw : ContDiff ℝ ∞ fun z => τ (exchangeShift z) := hτ.comp contDiff_exchangeShift
  have hw0 : ∀ z ≤ 1 / 4, τ (exchangeShift z) = 0 := fun z hz => by rw [exchangeShift_of_le hz, hτ0]
  have hw1 : ∀ z, 3 / 4 ≤ z → τ (exchangeShift z) = 1 := fun z hz => by
    rw [exchangeShift_of_ge hz, hτ1]
  have hX : ∀ {X Y : Finset ℝ} (K : CubeTangle X Y), ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1 := fun K x hx =>
    (K.mem_rectangle_of_mem_undotted ((K.mem_source_iff _).1 hx)).1
  have hY : ∀ {X Y : Finset ℝ} (K : CubeTangle X Y), ∀ y ∈ Y, y ∈ Ioo (0 : ℝ) 1 := fun K y hy =>
    (K.mem_rectangle_of_mem_undotted ((K.mem_target_iff _).1 hy)).1
  obtain ⟨S, hS, hSp⟩ := exists_isPlain_exchange (hY K) (hY K')
    (fun x => by rw [H.mem_target_iff, h.mem_undotted, ← K.mem_target_iff, ← K'.mem_target_iff])
    (fun x => by rw [H'.mem_target_iff, h'.mem_undotted, ← K.mem_target_iff, ← K'.mem_target_iff])
    hw hw0 hw1
  obtain ⟨S', hS', hSp'⟩ := exists_isPlain_exchange (hX K) (hX K')
    (fun x => by rw [H.mem_source_iff, h.mem_undotted, ← K.mem_source_iff, ← K'.mem_source_iff])
    (fun x => by rw [H'.mem_source_iff, h'.mem_undotted, ← K.mem_source_iff, ← K'.mem_source_iff])
    hw hw0 hw1
  refine ⟨S, S', hS, hS', fun L R hL hR => ?_⟩
  -- the ends of the strands
  have hend : ∀ {Z : Finset ℝ} {z₀ : ℝ}, (∀ x ∈ Z, (x, 0, z₀) ∈ H.undotted) → ∀ z : ℝ,
      ∀ p : ℝ × ℝ × ℝ, (∃ x ∈ Z, (p.1, p.2.1) = exchange (τ z) (x, 0)) ↔
        ∃ x ∈ Z, (p.1, p.2.1) = φ z (x, 0) := fun hZ z p =>
    exists_congr fun x => and_congr_right fun hx => by
      rw [(hφp _ (Or.inl (hZ x hx))).self_of_nhds]
  have hL' := hL.eq_boxMotion_above (φ := φ) (fun p => (hSp p).trans (and_congr_right fun _ =>
    hend (fun x hx => (H.mem_target_iff _).1 hx) _ p)) hφ.2.1
  -- the change of the heights
  obtain ⟨ψ₁, hψ₁, hl₁, hr₁⟩ := isIncrDiffeo_id.exists_glue (isIncrDiffeo_affine one_pos (1 / 2))
    (a := δ / 4) (b := δ / 2) (by linarith) (by linarith)
  obtain ⟨ψ, hψ, hl, hr⟩ := hψ₁.exists_glue isIncrDiffeo_id (a := (1 - δ) / 2) (b := 1 - δ / 4)
    (by linarith) (by rw [hr₁ _ (by linarith)]; linarith)
  have hψm : ∀ z ∈ Icc (δ / 2) ((1 - δ) / 2), ψ z = z + 1 / 2 := fun z hz => by
    rw [hl z hz.2, hr₁ z hz.1, one_mul]
  have hψ0 : ∀ z ≤ δ / 4, ψ z = z := fun z hz => by rw [hl z (by linarith), hl₁ z hz]
  have hswap : ∀ p ∈ H.support, swapHalves p = boxMotion φ 1 p := fun p hp => by
    rw [swapHalves, boxMotion, Pi.one_apply, (hφp p hp).self_of_nhds, hτ1]
  have hR' := hR.eq_boxMotion_below (φ := φ) (H := H) (fun p => (hSp' p).trans
    (and_congr_right fun _ => hend (fun x hx => (H.mem_source_iff _).1 hx) _ p)) (by
      rw [(h.eq_swapHalves h').1]
      exact image_congr fun p hp => hswap p (Or.inl hp))
  have hkey : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y, (x, y, min 1 (2 * z)) ∈ H.undotted ↔
      (x, y, max 0 (2 * ψ z - 1)) ∈ H.undotted := fun z hz x y => by
    have h1 := hψ.strictMono.monotone
    have h2 := h1 hz.2
    rw [hr 1 (by linarith)] at h2
    rcases lt_or_ge z (δ / 2) with h3 | h3
    · have h4 := h1 h3.le
      rw [hψm (δ / 2) ⟨le_rfl, by linarith⟩] at h4
      rw [hbot _ ⟨le_min zero_le_one (by linarith [hz.1]), (min_le_right _ _).trans (by linarith)⟩,
        hbot _ ⟨le_max_left _ _, max_le hδ.le (by linarith)⟩]
    rcases lt_or_ge ((1 - δ) / 2) z with h4 | h4
    · have h5 := h1 h4.le
      rw [hψm ((1 - δ) / 2) ⟨by linarith, le_rfl⟩] at h5
      rw [htop _ ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩,
        htop _ ⟨(by linarith : 1 - δ ≤ 2 * ψ z - 1).trans (le_max_right _ _),
          max_le zero_le_one (by linarith)⟩]
    · rw [hψm z ⟨h3, h4⟩, min_eq_right (by linarith), max_eq_right (by linarith)]
      ring_nf
  have ha : ContDiff ℝ ∞ fun z : ℝ => exchangeShift (2 * z - 1) :=
    contDiff_exchangeShift.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hb : ContDiff ℝ ∞ fun z : ℝ => exchangeShift (2 * ψ z) :=
    contDiff_exchangeShift.comp (contDiff_const.mul hψ.contDiff)
  have hLd : ∀ Δ ∈ L.disks, ∀ p ∈ Δ, p.2.2 ∈ Icc (δ / 2) ((1 - δ) / 2) := by
    rw [hL.2, hS.1, image_empty, union_empty]
    rintro _ ⟨Δ, hΔ, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := hdisk q ⟨Δ, hΔ, hq⟩
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  refine isIsotopic_of_stages hφ ha hb hψ (δ := δ / 4) (by positivity) (fun z hz => ?_) hL' ?_
    (fun Δ hΔ p hp => exchangeShift_of_le (by linarith [(hLd Δ hΔ p hp).2])) ?_ fun v hv => ?_
  · rcases lt_or_ge z (δ / 4) with h1 | h1
    · rw [hψ0 z h1.le, exchangeShift_of_le (by linarith), exchangeShift_of_le (by linarith)]
      exact ⟨rfl, rfl⟩
    · have h2 : 1 - δ / 4 < z := not_le.1 fun h => hz ⟨h1, h⟩
      rw [hr z h2.le, exchangeShift_of_ge (by linarith), exchangeShift_of_ge (by linarith)]
      exact ⟨rfl, rfl⟩
  · have hI : ∀ {z}, ψ z ∈ Icc (0 : ℝ) 1 ↔ z ∈ Icc (0 : ℝ) 1 := fun {z} => by
      have h0 := hψ.strictMono.le_iff_le (a := 0) (b := z)
      have h1 := hψ.strictMono.le_iff_le (a := z) (b := 1)
      rw [hψ0 0 (by positivity)] at h0
      rw [hr 1 (by linarith)] at h1
      exact and_congr h0 h1
    rw [hR']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, y, z'⟩, ⟨hz, hv⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hψ.surjective z'
      exact ⟨(x, y, z), ⟨hI.1 hz, (hkey z (hI.1 hz) x y).2 hv⟩, rfl⟩
    · rintro _ ⟨⟨x, y, z⟩, ⟨hz, hv⟩, rfl⟩
      exact ⟨(x, y, ψ z), ⟨hI.2 hz, (hkey z hz x y).1 hv⟩, rfl⟩
  · rw [hR.2, hL.2, hS'.1, hS.1, (h.eq_swapHalves h').2, image_empty, image_empty, empty_union,
      union_empty, image_image, image_image]
    refine image_congr fun Δ hΔ => ?_
    rw [image_image, image_image]
    refine image_congr fun p hp => ?_
    have h1 := hdisk p ⟨Δ, hΔ, hp⟩
    rw [hswap p (Or.inr ⟨Δ, hΔ, hp⟩)]
    simp only [boxMotion, hψm (p.2.2 / 2) ⟨by linarith [h1.1], by linarith [h1.2]⟩]
    rw [exchangeShift_of_ge (by linarith [h1.1]), Pi.one_apply, add_div]
  · have h1 := hφp _ (Or.inl hv.2)
    obtain ⟨α, hα, h2⟩ := exists_fderiv_boxMotion_exchange (v := v) hφ ha h1
    obtain ⟨β, hβ, h3⟩ := exists_fderiv_boxMotion_exchange (v := v) hφ hb h1
    exact ⟨α, β, hα, hβ, h2, h3⟩

end Kirby.CubeTangle

end
