/-
Small discs which are born or die over the planes of two charts.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowthLaws

/-!
# Discs over two planes

A disc is added to the region of a function on a plane in a chart of a 3-manifold.  The map of the
surface of this change depends on the disc in the 3-manifold, but not on the plane.

## Main definition

* `FurtherProofs.SingularCube.IsDisc`: a disc which is added to a region.

## Main results

* `FurtherProofs.SingularCube.IsDisc.exists_eq_neg_one`: near the disc the function may be
  constant.
* `FurtherProofs.SingularCube.LinkGroups.exists_isGrowth_of_isDisc`: **births and deaths** of a
  disc in two charts.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The disc where `p` is at least one lies off the region where `f` is not negative. -/
structure IsDisc (f p : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  contDiff' : ContDiff ℝ ∞ p
  hasCompactSupport : HasCompactSupport p
  nonneg (z : ℂ) : 0 ≤ p z
  fderiv_ne_zero {z : ℂ} : f z = 0 → fderiv ℝ f z ≠ 0
  fderiv_ne_zero' {z : ℂ} : p z = 1 → fderiv ℝ p z ≠ 0
  neg {z : ℂ} : z ∈ tsupport p → f z < 0

namespace IsDisc

variable {f p : ℂ → ℝ}

/-- Near the disc the function may be constant. -/
theorem exists_eq_neg_one (h : IsDisc f p) : ∃ g, IsDisc g p ∧ g =ᶠ[cocompact ℂ] f ∧
    (∀ z, g z = f z ∨ g z < 0 ∧ f z < 0) ∧ ∀ z, p z ≠ 0 → g z = -1 := by
  obtain ⟨χ, hχ, hχ', hχ₁, C, hC, hCf, hχ₀⟩ := Manifold.exists_contDiff_eq_one_near
    h.hasCompactSupport.isCompact (isOpen_lt h.contDiff.continuous continuous_const)
    fun z hz => h.neg hz
  let g (z : ℂ) : ℝ := (1 - χ z) * f z - χ z
  have hg (z) (hz : z ∉ C) : g z = f z := by simp [g, hχ₀ z hz]
  have hgf (z) (hz : f z < 0) : g z < 0 := by
    have h1 := mul_nonneg (sub_nonneg.2 (hχ' z).2) (neg_nonneg.2 hz.le)
    rcases (hχ' z).1.eq_or_lt with h2 | h2
    · simpa [g, ← h2] using hz
    · show (1 - χ z) * f z - χ z < 0
      linarith
  refine ⟨g, ⟨((contDiff_const.sub hχ).mul h.contDiff).sub hχ, h.contDiff', h.hasCompactSupport,
    h.nonneg, fun {z} hz => ?_, h.fderiv_ne_zero', fun hz => hgf _ (h.neg hz)⟩, ?_, fun z => ?_,
    fun z hz => by simp [g, hχ₁.self_of_nhdsSet z (subset_tsupport p hz)]⟩
  · have h1 : g =ᶠ[𝓝 z] f := by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h1 => (hgf z (hCf h1)).ne hz] using hg
    rw [h1.fderiv_eq]
    exact h.fderiv_ne_zero (h1.self_of_nhds ▸ hz)
  · filter_upwards [hC.compl_mem_cocompact] using hg
  · by_cases hz : z ∈ C
    exacts [.inr ⟨hgf z (hCf hz), hCf hz⟩, .inl (hg z hz)]

variable (h : IsDisc f p) (hf : ∀ z, p z ≠ 0 → f z = -1)

include hf in
/-- The zeros while the disc grows. -/
theorem add_mul_eq_zero_iff (c : ℝ) (z : ℂ) : f z + c * p z = 0 ↔ f z = 0 ∨ c * p z = 1 := by
  by_cases hz : p z = 0
  · simp [hz]
  · rw [hf z hz]
    constructor
    · exact fun h => .inr (by linarith)
    · exact fun h => by linarith [h.resolve_left (by norm_num)]

include h hf in
/-- The zeros are simple after the birth of the disc. -/
theorem fderiv_add_ne_zero {z : ℂ} (hz : f z + p z = 0) : fderiv ℝ (f + p) z ≠ 0 := by
  have hz' := (add_mul_eq_zero_iff hf 1 z).1 (by simpa using hz)
  rw [one_mul] at hz'
  rcases hz' with h0 | h1
  · have h2 : f + p =ᶠ[𝓝 z] f := by
      filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds fun h3 => (h.neg h3).ne h0] with w
        hw
      simp [image_eq_zero_of_notMem_tsupport hw]
    rw [h2.fderiv_eq]
    exact h.fderiv_ne_zero h0
  · have h2 : f + p =ᶠ[𝓝 z] fun w => p w + -1 := by
      filter_upwards [h.contDiff'.continuous.continuousAt.eventually_ne (h1 ▸ one_ne_zero)] with w
        hw
      rw [Pi.add_apply, hf w hw, add_comm]
    rw [h2.fderiv_eq, fderiv_add_const]
    exact h.fderiv_ne_zero' h1

end IsDisc

variable {Y : Type*} {κ κ' : ℂ × ℝ → Y} {f p f' p' : ℂ → ℝ} {L L' : Set Y}

/-- The surface of a change where a disc grows or shrinks. -/
private theorem mem_changeSurface_iff_of_eq (hκ : Injective κ) (hf : ∀ z, p z ≠ 0 → f z = -1)
    (hL : ∀ q, κ q ∈ L ↔ f q.1 = 0 ∧ q.2 = 0) {M : Set Y} (hM : ∀ y ∉ range κ, y ∈ M ↔ y ∈ L)
    {g g' : ℂ → ℝ} {t c : ℝ}
    (hc : ∀ z, g z + Real.smoothTransition t * (g' z - g z) = f z + c * p z) (y : Y) :
    (t, y) ∈ changeSurface κ g g' M ↔ y ∈ L ∨ ∃ z, κ (z, 0) = y ∧ c * p z = 1 := by
  by_cases hy : y ∈ range κ
  · obtain ⟨q, rfl⟩ := hy
    rw [mem_changeSurface_iff hκ, hc, IsDisc.add_mul_eq_zero_iff hf, hL, or_and_right]
    refine or_congr_right ⟨fun h => ⟨q.1, congrArg κ (Prod.ext rfl h.2.symm), h.1⟩, ?_⟩
    rintro ⟨z, hz, h⟩
    obtain rfl := hκ hz
    exact ⟨h, rfl⟩
  · rw [mem_changeSurface_iff_of_notMem hy, hM y hy, or_iff_left]
    exact fun ⟨z, hz, _⟩ => hy ⟨_, hz⟩

/-- The change and its two surfaces. -/
private theorem exists_isChange_of_isDisc (hκ : Injective κ) (h : IsDisc f p)
    (hL : ∀ q, κ q ∈ L ↔ f q.1 = 0 ∧ q.2 = 0)
    (hL' : ∀ y, y ∈ L' ↔ y ∈ L ∨ ∃ z, κ (z, 0) = y ∧ p z = 1) :
    ∃ g, IsChange κ g (g + p) L L' ∧ ∀ t y,
      ((t, y) ∈ changeSurface κ g (g + p) L ↔
        y ∈ L ∨ ∃ z, κ (z, 0) = y ∧ Real.smoothTransition t * p z = 1) ∧
      ((t, y) ∈ changeSurface κ (g + p) g L' ↔
        y ∈ L ∨ ∃ z, κ (z, 0) = y ∧ (1 - Real.smoothTransition t) * p z = 1) := by
  obtain ⟨g, hg, -, hgf, hg₁⟩ := h.exists_eq_neg_one
  have hg₀ (z) : g z = 0 ↔ f z = 0 := by
    rcases hgf z with h1 | h1
    exacts [by rw [h1], iff_of_false h1.1.ne h1.2.ne]
  have hL₁ (q) : κ q ∈ L ↔ g q.1 = 0 ∧ q.2 = 0 := by rw [hL, hg₀]
  have hr (y) (hy : y ∉ range κ) : y ∈ L' ↔ y ∈ L :=
    (hL' y).trans (or_iff_left fun ⟨z, hz, _⟩ => hy ⟨_, hz⟩)
  refine ⟨g, ⟨hg.contDiff, hg.contDiff.add hg.contDiff', hg.fderiv_ne_zero,
    hg.fderiv_add_ne_zero hg₁, ?_, hL₁, fun q => ?_, fun hy => (hr _ hy).symm⟩, fun t y =>
    ⟨mem_changeSurface_iff_of_eq hκ hg₁ hL₁ (fun _ _ => Iff.rfl) (fun z => by simp) y,
      mem_changeSurface_iff_of_eq hκ hg₁ hL₁ hr (fun z => by simp only [Pi.add_apply]; ring) y⟩⟩
  · filter_upwards [hg.hasCompactSupport.isCompact.compl_mem_cocompact] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  · have h1 := IsDisc.add_mul_eq_zero_iff hg₁ 1 q.1
    rw [one_mul] at h1
    rw [hL', hL₁, Pi.add_apply, h1, or_and_right]
    refine or_congr_right ⟨?_, fun h => ⟨q.1, congrArg κ (Prod.ext rfl h.2.symm), h.1⟩⟩
    rintro ⟨z, hz, h⟩
    obtain rfl := hκ hz
    exact ⟨h, rfl⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {U L₀ : Set Y}
  {T : LinkGroups U L₀}

/-- **Births and deaths of a disc** in one chart are births and deaths in another one, if it is the
same disc in the 3-manifold. -/
theorem LinkGroups.exists_isGrowth_of_isDisc (hκ : IsChartOff U κ) (hκ' : IsChartOff U κ')
    (h : IsDisc f p) (h' : IsDisc f' p') (hL : ∀ q, κ q ∈ L ↔ f q.1 = 0 ∧ q.2 = 0)
    (hL₁ : ∀ q, κ' q ∈ L ↔ f' q.1 = 0 ∧ q.2 = 0)
    (hL' : ∀ y, y ∈ L' ↔ y ∈ L ∨ ∃ z, κ (z, 0) = y ∧ p z = 1)
    (hpp' : ∀ r ≥ 1, ∀ y, (∃ z, κ (z, 0) = y ∧ p z = r) ↔ ∃ z, κ' (z, 0) = y ∧ p' z = r) :
    (∀ b, T.IsGrowth κ L L' b → ∃ n, T.IsGrowth κ' L L' n ∧ ∃ s : ℤˣ, ∀ x, b x = s • n x) ∧
    ∀ d, T.IsGrowth κ L' L d → ∃ n, T.IsGrowth κ' L' L n ∧ ∃ s : ℤˣ, ∀ x, d x = s • n x := by
  have hc {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (y) :
      (∃ z, κ (z, 0) = y ∧ c * p z = 1) ↔ ∃ z, κ' (z, 0) = y ∧ c * p' z = 1 := by
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · simpa only [mul_eq_one_iff_inv_eq₀ hc.ne', eq_comm (a := c⁻¹)] using
        hpp' c⁻¹ ((one_le_inv₀ hc).2 hc') y
  obtain ⟨g, hg, hgD⟩ := exists_isChange_of_isDisc hκ.injective h hL hL'
  obtain ⟨g', hg', hgD'⟩ := exists_isChange_of_isDisc hκ'.injective h' hL₁ fun y =>
    (hL' y).trans (or_congr_right (hpp' 1 le_rfl y))
  have hS (t) := Real.smoothTransition.nonneg t
  have hS' (t) := Real.smoothTransition.le_one t
  have hle : g ≤ g + p := fun z => le_add_of_nonneg_right (h.nonneg z)
  have hle' : g' ≤ g' + p' := fun z => le_add_of_nonneg_right (h'.nonneg z)
  refine ⟨fun b hb => ?_, fun d hd => ?_⟩
  · obtain ⟨n, hn, hs⟩ := hb.exists_isMap hκ hg (.inl hle)
    refine ⟨n, ⟨g', g' + p', hg', .inl hle', ?_⟩, hs⟩
    convert hn using 1
    ext ⟨t, y⟩
    rw [(hgD t y).1, (hgD' t y).1, hc (hS t) (hS' t)]
  · obtain ⟨n, hn, hs⟩ := hd.exists_isMap hκ hg.symm (.inr hle)
    refine ⟨n, ⟨g' + p', g', hg'.symm, .inr hle', ?_⟩, hs⟩
    convert hn using 1
    ext ⟨t, y⟩
    rw [(hgD t y).2, (hgD' t y).2, hc (sub_nonneg.2 (hS' t)) (sub_le_self _ (hS t))]

end FurtherProofs.SingularCube
