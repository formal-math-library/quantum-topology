/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Above
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Matching
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Shrink

/-!
# Matching whole boxes

An isotopy that matches the boxes of two ribbon graphs near their strata is made to match the whole
boxes: the boxes are narrowed to their strata before, and widened again after it.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_exact`: the isotopy that matches the boxes.
-/

open Set Filter Function Topology RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The inverses of a family of homeomorphisms of a compact space depend continuously on the
parameter. -/
theorem continuous_inverse {K X : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {G H : K → X → X}
    (hG : Continuous fun p : K × X => G p.1 p.2) (hr : ∀ k, RightInverse (H k) (G k))
    (hl : ∀ k, LeftInverse (H k) (G k)) : Continuous fun p : K × X => H p.1 p.2 := by
  let e : K × X ≃ K × X := ⟨fun p => (p.1, G p.1 p.2), fun p => (p.1, H p.1 p.2),
    fun p => Prod.ext rfl (hl p.1 p.2), fun p => Prod.ext rfl (hr p.1 p.2)⟩
  exact continuous_snd.comp (Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_fst.prodMk hG)).symm.continuous

/-- Shears map the unit square onto itself. -/
theorem exists_shear_eq {η : ℝ} {h₀ h₁ : ℝ → ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hm₀ : StrictMono h₀)
    (hm₁ : StrictMono h₁) (hc₀ : Continuous h₀) (hc₁ : Continuous h₁)
    (hi₀ : ∀ s ∉ Ioo (0 : ℝ) 1, h₀ s = s) (hi₁ : ∀ s ∉ Ioo (0 : ℝ) 1, h₁ s = s) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ} (hy : y ∈ unitSquare) :
    ∃ x ∈ unitSquare, shear η h₀ h₁ u x = y := by
  obtain ⟨x, rfl⟩ := (bijective_shear hη.1 hη.2 hm₀ hm₁ hc₀ hc₁ hi₀ hi₁ hu).surjective y
  refine ⟨x, ⟨?_, hy.2⟩, rfl⟩
  by_contra hx
  have h : x.1 ∉ Ioo (0 : ℝ) 1 := fun h => hx (Ioo_subset_Icc_self h)
  rw [shear_of_fixed (hi₀ _ h) (hi₁ _ h)] at hy
  exact hx hy.1

variable {W : HQFT.Cobordism.{0} 2}

/-- **Narrowing a graph and widening it again.** -/
theorem exists_widening (Γ : RibbonGraph W) {B : Set W.W} (hB : IsClosed B)
    (hBΓ : ∀ e, Disjoint B (Γ.thick e '' box)) {η ε : ℝ} (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hε : ε ∈ Ioc (0 : ℝ) 1) {K : ℕ → ℝ → ℝ} (hK : ∀ n, IsSqueeze ε n (K n)) :
    ∃ S T : unitInterval → W.W → W.W, Continuous (fun p : unitInterval × W.W => S p.1 p.2) ∧
      Continuous (fun p : unitInterval × W.W => T p.1 p.2) ∧ (∀ u w, T u (S u w) = w) ∧
      (∀ u w, S u (T u w) = w) ∧ (∀ w, S 0 w = w) ∧ (∀ u, ∀ w ∈ B, S u w = w) ∧
      (∀ u r, S u '' (Γ.arc r '' midline) = Γ.arc r '' midline) ∧
      (∀ u c, S u '' (Γ.coupon c '' (sheet '' unitSquare)) = Γ.coupon c '' (sheet '' unitSquare)) ∧
      (∀ r u, ∀ p ∈ box, S u (Γ.arc r p) = Γ.arc r (narrow (1 - u * (1 - ε)) p)) ∧
      ∀ c u, ∀ p ∈ box, S u (Γ.coupon c p) = Γ.coupon c
        ((shear η (K (Γ.legs c false).length) (K (Γ.legs c true).length) u (p.1, p.2.1)).1, p.2.1,
          (1 - u * (1 - ε)) * p.2.2) := by
  obtain ⟨S, hSc, hSi, hS₀, hSN, hSb, hSa, hSp⟩ := exists_shrinking Γ hB.isOpen_compl
    (fun e => (hBΓ e).subset_compl_left) hη hε hK
  have hS : ∀ u, Bijective (S u) := fun u => (isHomeomorph_of_isotopy hSc hSi hS₀ hSb u).bijective
  set T : unitInterval → W.W → W.W := fun u => (Equiv.ofBijective _ (hS u)).symm with hT
  have hTS : ∀ u w, T u (S u w) = w := fun u => (Equiv.ofBijective _ (hS u)).symm_apply_apply
  have hST : ∀ u w, S u (T u w) = w := fun u => (Equiv.ofBijective _ (hS u)).apply_symm_apply
  refine ⟨S, T, hSc, continuous_inverse hSc hST hTS, hTS, hST, hS₀,
    fun u w hw => hSN u w (not_not.2 hw), fun u r => ?_, fun u c => ?_, hSa, hSp⟩
  · rw [image_image (S u)]
    refine image_congr ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [hSa r u _ (mid_mem_box ht)]
    simp [narrow, mid]
  · have key : ∀ x ∈ unitSquare, S u (Γ.coupon c (sheet x)) = Γ.coupon c (sheet
        (shear η (K (Γ.legs c false).length) (K (Γ.legs c true).length) u x)) := fun x hx => by
      rw [hSp c u _ (sheet_mem_box hx)]
      simp [shear]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      rw [key x hx]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨shear_mem hη (hK _).strictMono (hK _).strictMono
        (hK _).eq_self (hK _).eq_self u.2 hx.1, hx.2⟩)
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxy⟩ := exists_shear_eq hη (hK (Γ.legs c false).length).strictMono
        (hK (Γ.legs c true).length).strictMono (hK _).continuous (hK _).continuous (hK _).eq_self
        (hK _).eq_self u.2 hy
      exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hx), hxy ▸ key x hx⟩

/-- The points of a ribbon graph. -/
theorem support_eq_iUnion (Γ : RibbonGraph W) : Γ.support =
    (⋃ c, Γ.coupon c '' (sheet '' unitSquare)) ∪ ⋃ r, Γ.arc r '' midline := by
  have h₁ : sheet '' unitSquare = Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} := by
    ext ⟨s, t, z⟩
    simp only [mem_image, sheet_apply, unitSquare, mem_prod, Prod.mk.injEq, Prod.exists,
      mem_singleton_iff]
    exact ⟨fun ⟨a, b, h, ha, hb, hz⟩ => ⟨ha ▸ h.1, hb ▸ h.2, hz.symm⟩,
      fun h => ⟨s, t, ⟨h.1, h.2.1⟩, rfl, rfl, h.2.2.symm⟩⟩
  have h₂ : midline = {1 / 2} ×ˢ Icc 0 1 ×ˢ {0} := by
    ext ⟨s, t, z⟩
    simp only [midline, mid, mem_image, mem_prod, Prod.mk.injEq, mem_singleton_iff]
    exact ⟨fun ⟨a, h, hs, ha, hz⟩ => ⟨hs.symm, ha ▸ h, hz.symm⟩,
      fun h => ⟨t, h.2.1, h.1.symm, rfl, h.2.2.symm⟩⟩
  rw [RibbonGraph.support, h₁, h₂]

/-- What holds for small positive numbers holds for their parts. -/
theorem eventually_mul {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝[>] (0 : ℝ), P z) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1, P (ρ * z) := by
  obtain ⟨z₀, hz₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hz₀] with z hz ρ hρ
  exact h ⟨mul_pos hρ.1 hz.1, (mul_le_of_le_one_left hz.1.le hρ.2).trans_lt hz.2⟩

/-- Two parameters that go from zero to one, one after the other. -/
theorem exists_successive : ∃ v j : unitInterval → unitInterval, Continuous v ∧ Continuous j ∧
    v 0 = 0 ∧ j 0 = 0 ∧ v 1 = 1 ∧ j 1 = 1 ∧ ∀ u, j u = 0 ∨ v u = 1 := by
  refine ⟨fun u => projIcc 0 1 zero_le_one (2 * u), fun u => projIcc 0 1 zero_le_one (2 * u - 1),
    continuous_projIcc.comp (by fun_prop), continuous_projIcc.comp (by fun_prop),
    projIcc_of_le_left _ (by simp), projIcc_of_le_left _ (by simp),
    projIcc_of_right_le _ (by norm_num), projIcc_of_right_le _ (by norm_num), fun u => ?_⟩
  rcases le_total (2 * (u : ℝ)) 1 with h | h
  · exact .inl (projIcc_of_le_left _ (by linarith))
  · exact .inr (projIcc_of_right_le _ h)

variable {Γ Γ' : RibbonGraph W}

/-- **Ribbon graphs with the same strata are isotopic with their boxes.**  The isotopy keeps the
strata, a given closed set off the boxes, and the squares that the boxes have in common across the
ends of arcs on the boundary.  Points close above the interior of a stratum stay above it. -/
theorem exists_exact (h : SameStrata Γ Γ') {B : Set W.W} (hB : IsClosed B)
    (hBΓ : ∀ e, Disjoint B (Γ.thick e '' box)) (hBΓ' : ∀ e, Disjoint B (Γ'.thick e '' box)) :
    ∃ J : unitInterval → W.W → W.W, Continuous (fun p : unitInterval × W.W => J p.1 p.2) ∧
      (∀ u, IsHomeomorph (J u)) ∧ (∀ w, J 0 w = w) ∧ (∀ u, ∀ w ∈ B, J u w = w) ∧
      (∀ c, ∀ p ∈ box, J 1 (Γ.coupon c p) = Γ'.coupon (h.coupon c) p) ∧
      (∀ r, ∀ p ∈ box, J 1 (Γ.arc r p) = Γ'.arc (h.arc r) p) ∧
      (∀ u c, J u '' (Γ.coupon c '' (sheet '' unitSquare)) = Γ.coupon c '' (sheet '' unitSquare)) ∧
      (∀ u r, J u '' (Γ.arc r '' midline) = Γ.arc r '' midline) ∧
      (∀ c, ∀ x ∈ openSquare, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        J u (Γ.coupon c (x.1, x.2, z)) ∈ Γ'.coupon (h.coupon c) '' {p ∈ box | 0 < p.2.2}) ∧
      (∀ r, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u,
        J u (Γ.arc r (1 / 2, t, z)) ∈ Γ'.arc (h.arc r) '' {p ∈ box | 0 < p.2.2}) ∧
      ∀ r, ∀ e ∈ freeEnds Γ r,
        (∀ p ∈ box, p.2.1 = level e → Γ'.arc (h.arc r) p = Γ.arc r p) →
          ∀ p ∈ box, p.2.1 = level e → ∀ u, J u (Γ.arc r p) = Γ.arc r p := by
  have hBs : Disjoint B Γ'.support := disjoint_left.2 fun w hw hws => by
    rw [support_eq_iUnion] at hws
    rcases hws with hws | hws
    · obtain ⟨c, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.1 hws
      exact (hBΓ' (.inr c)).ne_of_mem hw (mem_image_of_mem _ (sheet_mem_box hx)) rfl
    · obtain ⟨r, _, ⟨t, ht, rfl⟩, rfl⟩ := mem_iUnion.1 hws
      exact (hBΓ' (.inl r)).ne_of_mem hw (mem_image_of_mem _ (mid_mem_box ht)) rfl
  obtain ⟨J, hJc, hJ, hJ₀, hJB, ⟨ε₀, hε₀, hJp, hJa, hJe⟩, hJs, hJm, -, hJt⟩ :=
    exists_matching h hB hBs
  obtain ⟨v, j, hv, hj, hv₀, hj₀, hv₁, hj₁, hvj⟩ := exists_successive
  have hη : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := by norm_num
  set ε := min ε₀ 1 with hε'
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε₀ one_pos, min_le_right _ _⟩
  choose K hK using fun n => exists_isSqueeze n hε
  obtain ⟨S, R, hSc, -, hRS, hSR, hS₀, hSB, hSm, hSs, hSa, hSp⟩ := exists_widening Γ hB hBΓ hη hε hK
  obtain ⟨S', T, hSc', hTc, hTS', hST', hS₀', hSB', hSm', hSs', hSa', hSp'⟩ :=
    exists_widening Γ' hB hBΓ' hη hε hK
  have hT : ∀ u w, S' u w = w → T u w = w := fun u w hw => (congrArg (T u) hw).symm.trans (hTS' u w)
  have hTi : ∀ u (Q : Set W.W), S' u '' Q = Q → T u '' Q = Q := fun u Q hQ => by
    conv_lhs => rw [← hQ, image_image]
    simp only [hTS', image_id']
  have hρ : ∀ u : unitInterval, 1 - u * (1 - ε) ∈ Icc ε 1 := fun u =>
    ⟨by nlinarith [u.2.2, hε.2], by nlinarith [u.2.1, hε.2]⟩
  have hN : ∀ p ∈ box, narrow ε p ∈ tube ε₀ := fun p hp => by
    have h₁ : ∀ a : ℝ, |a| ≤ 1 → |ε * a| ≤ ε₀ := fun a ha => by
      rw [abs_mul, abs_of_pos hε.1]
      exact (mul_le_of_le_one_right hε.1.le ha).trans (min_le_left _ _)
    have h₂ := h₁ (p.1 - 1 / 2) (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    exact ⟨hp.2.1, max_le (by simpa only [narrow, add_sub_cancel_left]) (h₁ _ (abs_le.2 hp.2.2))⟩
  have hlen : ∀ c top, (Γ'.legs (h.coupon c) top).length = (Γ.legs c top).length := fun c top => by
    rw [h.legs_eq, List.length_map]
  have hL : Continuous fun p : unitInterval × W.W => T (v p.1) (J (j p.1) (S (v p.1) p.2)) :=
    hTc.comp ((hv.comp continuous_fst).prodMk (hJc.comp ((hj.comp continuous_fst).prodMk
      (hSc.comp ((hv.comp continuous_fst).prodMk continuous_snd)))))
  have hLb : ∀ u, Bijective fun w => T (v u) (J (j u) (S (v u) w)) := fun u =>
    Bijective.comp ⟨LeftInverse.injective (hST' _), RightInverse.surjective (hTS' _)⟩
      ((hJ _).bijective.comp ⟨LeftInverse.injective (hRS _), RightInverse.surjective (hSR _)⟩)
  have hLs : ∀ u c, (fun w => T (v u) (J (j u) (S (v u) w))) ''
      (Γ.coupon c '' (sheet '' unitSquare)) = Γ.coupon c '' (sheet '' unitSquare) := fun u c => by
    rw [← image_image (T _), ← image_image (J _), hSs, hJs, h.image_coupon, hTi _ _ (hSs' _ _)]
  have hLp : ∀ c, ∀ p ∈ box, T (v 1) (J (j 1) (S (v 1) (Γ.coupon c p))) =
      Γ'.coupon (h.coupon c) p := by
    intro c p hp
    rw [hv₁, hj₁]
    set q : ℝ × ℝ × ℝ := ((shear (1 / 2) (K (Γ.legs c false).length) (K (Γ.legs c true).length) 1
      (p.1, p.2.1)).1, p.2.1, ε * p.2.2) with hq
    have h₁ : S 1 (Γ.coupon c p) = Γ.coupon c q := by
      rw [hSp c 1 p hp]
      simp [hq]
    have h₂ : S' 1 (Γ'.coupon (h.coupon c) p) = Γ'.coupon (h.coupon c) q := by
      rw [hSp' _ 1 p hp, hlen, hlen]
      simp [hq]
    have h₃ : q ∈ box := ⟨shear_mem hη (hK _).strictMono (hK _).strictMono (hK _).eq_self
      (hK _).eq_self (by norm_num) hp.1, hp.2.1, mul_mem_Icc_neg ⟨hε.1.le, hε.2⟩ hp.2.2⟩
    have h₄ : |q.2.2| ≤ ε₀ := by
      rw [hq, abs_mul, abs_of_pos hε.1]
      exact (mul_le_of_le_one_right hε.1.le (abs_le.2 hp.2.2)).trans (min_le_left _ _)
    rw [h₁, hJp c q h₃ h₄, ← h₂, hTS']
  refine ⟨fun u w => T (v u) (J (j u) (S (v u) w)), hL,
    fun u => isHomeomorph_iff_continuous_bijective.2
      ⟨hL.comp (f := fun w => (u, w)) (by fun_prop), hLb u⟩,
    fun w => ?_, fun u w hw => ?_, hLp, fun r p hp => ?_, hLs, fun u r => ?_,
    fun c x hx => eventually_above hL (fun u => (hLb u).injective) (hLp c)
      (fun u => (hLs u c).trans (h.image_coupon c)) hx,
    fun r t ht => ?_, fun r e he hre p hp hpe u => ?_⟩
  · simp only [hv₀, hj₀, hS₀, hJ₀, hT 0 w (hS₀' w)]
  · simp only [hSB _ w hw, hJB _ w hw, hT _ w (hSB' _ w hw)]
  · have h₁ : S 1 (Γ.arc r p) = Γ.arc r (narrow ε p) := by
      rw [hSa r 1 p hp]
      simp
    have h₂ : S' 1 (Γ'.arc (h.arc r) p) = Γ'.arc (h.arc r) (narrow ε p) := by
      rw [hSa' _ 1 p hp]
      simp
    simp only [hv₁, hj₁, h₁, hJa r _ (hN p hp), ← h₂, hTS']
  · beta_reduce
    rw [← image_image (T _), ← image_image (J _), hSm, hJm, h.image_arc, hTi _ _ (hSm' _ _)]
  · filter_upwards [eventually_mul (hJt r t ht (ε / 2) (half_pos hε.1)), Ioo_mem_nhdsGT one_pos]
      with z hz hz₁ u
    have hρ₀ := hε.1.trans_le (hρ (v u)).1
    have h₁ : S (v u) (Γ.arc r (1 / 2, t, z)) =
        Γ.arc r (1 / 2, t, (1 - v u * (1 - ε)) * z) := by
      rw [hSa r _ _ ⟨by norm_num, Ioo_subset_Icc_self ht, by linarith [hz₁.1], hz₁.2.le⟩]
      simp [narrow]
    obtain ⟨p, ⟨hp, hpg, hpz⟩, e⟩ := hz _ ⟨hρ₀, (hρ (v u)).2⟩ (j u)
    have h₂ : ∀ a : ℝ, |a| < ε / 2 → |(1 - v u * (1 - ε))⁻¹ * a| ≤ 1 / 2 := fun a ha => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hρ₀), inv_mul_le_iff₀ hρ₀]
      linarith [(hρ (v u)).1]
    have h₃ := abs_le.1 (h₂ _ ((le_max_left _ _).trans_lt hpg))
    have h₄ := abs_le.1 (h₂ _ ((le_max_right _ _).trans_lt hpg))
    have h₅ : narrow (1 - v u * (1 - ε))⁻¹ p ∈ box := by
      refine ⟨⟨?_, ?_⟩, hp.2.1, ?_, ?_⟩ <;> simp only [narrow] <;>
        linarith [h₃.1, h₃.2, h₄.1, h₄.2]
    have h₆ : S' (v u) (Γ'.arc (h.arc r) (narrow (1 - v u * (1 - ε))⁻¹ p)) =
        Γ'.arc (h.arc r) p := by
      rw [hSa' _ _ _ h₅, narrow_narrow, mul_inv_cancel₀ hρ₀.ne', narrow_one]
    simp only [h₁, ← e, ← h₆, hTS']
    exact mem_image_of_mem _ ⟨h₅, mul_pos (inv_pos.2 hρ₀) hpz⟩
  · have h₁ : narrow (1 - v u * (1 - ε)) p ∈ box :=
      narrow_mem ⟨hε.1.le.trans (hρ (v u)).1, (hρ (v u)).2⟩ hp
    have h₂ : J (j u) (Γ.arc r (narrow (1 - v u * (1 - ε)) p)) =
        Γ'.arc (h.arc r) (narrow (1 - v u * (1 - ε)) p) := by
      rw [hre _ h₁ hpe]
      rcases hvj u with hu | hu
      · rw [hu, hJ₀]
      · have h₃ : 1 - v u * (1 - ε) = ε := by simp [hu]
        rw [h₃]
        refine hJe r e ⟨he, fun _ => ?_⟩ (narrow ε p) (hN p hp) hpe _
        filter_upwards [eventually_mem_box (level e)] with q hq hqe
        exact hre q (hq (show q.2.1 ∈ Icc (0 : ℝ) 1 from hqe ▸ hpe ▸ hp.2.1)) hqe
    simp only [hSa r _ p hp, h₂, ← hSa' _ _ p hp, hTS', hre p hp hpe]

end FurtherTheorems.GraphHQFT.Thickening

end
