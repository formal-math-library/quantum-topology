/-
A dotted unknot round a row of strands slides over their maxima.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BentStrands
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows
import Canon.Lemmas.Kirby.EmbeddedTangle.TubeShift
import Canon.Lemmas.Tangle.BendFamily

/-!
# Dotted unknots and nested maxima

A strip of the plane that is bent over is the diagram of a tube, the lines of which are nested arcs.
So a dotted unknot round a row of strands slides over their maxima to the other side.

## Main results

* `Kirby.CubeTangle.isTube_bentStrip`: the tube of a bent strip.
* `Kirby.CubeTangle.related_ring_turn`: a dotted unknot slides over nested maxima.
-/

open Function Set TangleB
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

/-- The coordinates of a bent strip: the lines over `{(w, 0)}` run up on the left of the cube, turn
over, and run down on the right. -/
def bentStrip (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((bendMap id (1 / 2) (q.2.1, q.1)).1, q.2.2, 1 / 2 + (bendMap id (1 / 2) (q.2.1, q.1)).2 / 4)

theorem contDiff_bentStrip : ContDiff ℝ ∞ bentStrip := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => bendMap id (1 / 2) (q.2.1, q.1) :=
    (contDiff_bendMap contDiff_id _).comp (by fun_prop)
  exact h.fst.prodMk ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2).prodMk
    (contDiff_const.add (h.snd.div_const _)))

theorem injOn_bentStrip : InjOn bentStrip {q | q.2.1 < 1 / 2} := fun q hq q' hq' e => by
  obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := ⟨congrArg Prod.fst e, congrArg (fun p => p.2.1) e,
    congrArg (fun p => p.2.2) e⟩
  have h4 : bendMap id (1 / 2) (q.2.1, q.1) = bendMap id (1 / 2) (q'.2.1, q'.1) :=
    Prod.ext h1 (by simp only [bentStrip] at h3; linarith)
  have h5 := injOn_bendMap injective_id _ (show (q.2.1, q.1).1 < 1 / 2 from hq)
    (show (q'.2.1, q'.1).1 < 1 / 2 from hq') h4
  exact Prod.ext (Prod.mk.inj h5).2 (Prod.ext (Prod.mk.inj h5).1 h2)

theorem fderiv_bentStrip (q v : ℝ × ℝ × ℝ) : fderiv ℝ bentStrip q v =
    ((fderiv ℝ (bendMap id (1 / 2)) (q.2.1, q.1) (v.2.1, v.1)).1, v.2.2,
      (fderiv ℝ (bendMap id (1 / 2)) (q.2.1, q.1) (v.2.1, v.1)).2 / 4) := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => bendMap id (1 / 2) (q.2.1, q.1))
      ((fderiv ℝ (bendMap id (1 / 2)) (q.2.1, q.1)).comp L) q :=
    ((contDiff_bendMap contDiff_id _).differentiable (by simp) _).hasFDerivAt.comp q L.hasFDerivAt
  have h1 := h.fst.prodMk (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk
      ((h.snd.mul_const (4 : ℝ)⁻¹).const_add (1 / 2)))
  have h2 : bentStrip = fun q => ((bendMap id (1 / 2) (q.2.1, q.1)).1, q.2.2,
      1 / 2 + (bendMap id (1 / 2) (q.2.1, q.1)).2 * (4 : ℝ)⁻¹) := by
    ext1 q
    simp only [bentStrip, div_eq_mul_inv _ (4 : ℝ)]
  rw [h2]
  refine (congrArg (· v) h1.fderiv).trans ?_
  simp [L, div_eq_mul_inv, mul_comm]

/-- The coordinates of a bent strip are regular. -/
theorem bijective_fderiv_bentStrip {q : ℝ × ℝ × ℝ} (hq : q.2.1 < 1 / 2) :
    Bijective (fderiv ℝ bentStrip q) := by
  have hinj : Function.Injective (fderiv ℝ bentStrip q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_bentStrip] at hv
    obtain ⟨h1, h2, h3⟩ := (Prod.ext_iff.1 hv).imp_right Prod.ext_iff.1
    have h4 : (v.2.1, v.1) = 0 := eq_zero_of_det2_ne_zero _
      (det2_fderiv_bendMap_pos isIncrDiffeo_id (p := (q.2.1, q.1)) hq).ne'
      (Prod.ext h1 ((div_eq_zero_iff.1 h3).resolve_right four_ne_zero))
    exact Prod.ext (Prod.ext_iff.1 h4).2 (Prod.ext (Prod.ext_iff.1 h4).1 h2)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **The tube of a bent strip.** -/
theorem isTube_bentStrip {ι : Type*} [Finite ι] {e : ι → ℝ} (he : ∀ i, e i ∈ Ioo (0 : ℝ) (1 / 2))
    {S : Set (ℝ × ℝ × ℝ)}
    (hS : ∀ p, p ∈ S ↔ ∃ i, ∃ t ∈ Icc (-2 : ℝ) 3, p = bentStrip (t, e i, 0)) :
    IsTube S bentStrip (Ioo (-2) 3 ×ˢ (Ioo 0 (1 / 2) ×ˢ Ioo (-1) 1)) (range fun i => (e i, 0)) := by
  refine ⟨isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo), contDiff_bentStrip.contDiffOn,
    injOn_bentStrip.mono fun q hq => hq.2.1.2, fun q hq => bijective_fderiv_bentStrip hq.2.1.2,
    finite_range _, fun q hq => ?_, fun q hq hqe => ?_⟩
  · rw [hS]
    constructor
    · rintro ⟨i, t, ht, h⟩
      exact ⟨i, (congrArg Prod.snd (injOn_bentStrip hq.2.1.2 (he i).2 h)).symm⟩
    · rintro ⟨i, h⟩
      exact ⟨i, q.1, Ioo_subset_Icc_self hq.1, congrArg bentStrip (Prod.ext rfl h.symm)⟩
  · simp [fderiv_bentStrip, Prod.mk_zero_zero]

/-- The bent strip stays in the cube. -/
theorem mapsTo_bentStrip :
    MapsTo bentStrip (Ioo (-2) 3 ×ˢ (Ioo 0 (1 / 2) ×ˢ Ioo (-1) 1)) (openBox 1 1) := by
  rintro ⟨t, w, y⟩ ⟨ht, hw, hy⟩
  have h1 := bend_abscissa_mem (C := 1 / 2) (p := (w, t)) hw.2.le
  have h2 := smoothHump_le_bendMap_snd id (C := 1 / 2) (p := (w, t)) hw.2.le
  have h3 := bendMap_snd_le id (C := 1 / 2) (p := (w, t)) hw.2.le
  have h4 : -2 < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
  have h5 := h4.trans_le ((min_le_smoothHump t).trans h2)
  exact ⟨hw.1.trans_le h1.1, h1.2.trans_lt (by linarith [hw.1]), hy.1, hy.2,
    by simp only [bentStrip]; linarith, by simp only [bentStrip]; linarith [hw.1]⟩

theorem bendMap_half_of_le {x t : ℝ} (ht : t ≤ 1 / 3) : bendMap id (1 / 2) (x, t) = (x, t) :=
  bendMap_of_le id (1 / 2) ht

theorem bendMap_half_of_ge {x t : ℝ} (ht : 2 / 3 ≤ t) :
    bendMap id (1 / 2) (x, t) = (1 - x, 1 - t) :=
  (bendMap_of_ge id (1 / 2) ht).trans (by norm_num)

/-- A line of the bent strip consists of vertical lines and of the bent line above them. -/
theorem exists_eq_bentStrip_iff {x a y z : ℝ} :
    (∃ t ∈ Icc (-2 : ℝ) 3, (a, y, z) = bentStrip (t, x, 0)) ↔
      (a = x ∨ 1 - a = x) ∧ y = 0 ∧ 2 * z ∈ Icc 0 1 ∨ (a, y, 2 * z - 1) ∈ bentLine x := by
  constructor
  · rintro ⟨t, ht, e⟩
    obtain ⟨h1, rfl, h⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    rcases le_total t 0 with h0 | h0
    · rw [bendMap_half_of_le (by linarith)] at h1 h
      exact Or.inl ⟨Or.inl h1, rfl, by linarith [ht.1], by linarith⟩
    rcases le_total t 1 with h2 | h2
    · exact Or.inr ⟨t, ⟨h0, h2⟩, Prod.ext h1 (Prod.ext rfl (by linarith))⟩
    · rw [bendMap_half_of_ge (by linarith)] at h1 h
      exact Or.inl ⟨Or.inr (by linarith), rfl, by linarith [ht.2], by linarith⟩
  · rintro (⟨rfl | rfl, rfl, h⟩ | ⟨t, ht, e⟩)
    · refine ⟨4 * z - 2, ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
      rw [bentStrip, bendMap_half_of_le (by linarith [h.2])]
      exact Prod.ext rfl (Prod.ext rfl (by ring))
    · refine ⟨3 - 4 * z, ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩
      rw [bentStrip, bendMap_half_of_ge (by linarith [h.2])]
      exact Prod.ext (by ring) (Prod.ext rfl (by ring))
    · obtain ⟨rfl, rfl, h⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
      exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        Prod.ext rfl (Prod.ext rfl (by simp only [bentStrip]; linarith))⟩

/-- **A dotted unknot round a row of strands slides over their maxima.** -/
theorem related_ring_turn (n : ℕ) : Related
    (((KirbyDiagram.ring n).tensor (.id n)).comp (.nestedCap n))
    (((KirbyDiagram.id n).tensor (.ring n)).comp (.nestedCap n)) := by
  -- the places
  obtain ⟨U, hU, rfl⟩ := (Ioo_infinite (by norm_num : (1 / 8 : ℝ) < 3 / 8)).exists_subset_card_eq n
  have hUb : AreBendPlaces ∅ U ∅ :=
    ⟨by simp, fun u hu => ⟨by linarith [(hU hu).1], by linarith [(hU hu).2]⟩, by simp⟩
  have key : ∀ {f : ℝ → ℝ}, Function.Injective f → (∀ u ∈ U, |f u - 1 / 2| < (1 / 3 : ℝ)) →
      ∃ X : Finset ℝ, X.card = U.card ∧ (∀ u, f u ∈ X ↔ u ∈ U) ∧ (∀ e ∈ X, e ∈ Ioo (0 : ℝ) 1) ∧
        ∀ e ∈ X, |e - 1 / 2| < (1 / 3 : ℝ) := fun {f} hf h => by
    have h1 : ∀ e ∈ U.image f, |e - 1 / 2| < (1 / 3 : ℝ) := by simpa using h
    exact ⟨U.image f, Finset.card_image_of_injective U hf, fun u => hf.mem_finset_image,
      fun e he => ⟨by linarith [(abs_lt.1 (h1 e he)).1], by linarith [(abs_lt.1 (h1 e he)).2]⟩, h1⟩
  obtain ⟨X, hXn, hX, h01, hr⟩ := key (f := fun t => 2 * t) (mul_right_injective₀ two_ne_zero)
    fun u hu => abs_lt.2 ⟨by linarith [(hU hu).1], by linarith [(hU hu).2]⟩
  obtain ⟨X', hXn', hX', h01', hr'⟩ := key (f := fun t => 1 - 2 * t)
    (sub_right_injective.comp (mul_right_injective₀ two_ne_zero))
    fun u hu => abs_lt.2 ⟨by linarith [(hU hu).2], by linarith [(hU hu).1]⟩
  have hX'' : ∀ e, 2 * e - 1 ∈ X' ↔ 1 - e ∈ U := fun e => by rw [← hX' (1 - e)]; ring_nf
  obtain ⟨Y, hY⟩ : ∃ Y : Finset ℝ, ∀ e, e ∈ Y ↔ 2 * e ∈ X ∨ 2 * e - 1 ∈ X' :=
    ⟨U ∪ U.image fun u => 1 - u, fun e => by
      rw [Finset.mem_union, hX, hX'', Finset.mem_image]
      exact or_congr_right ⟨fun ⟨u, hu, h⟩ => by rwa [← h, sub_sub_cancel],
        fun h => ⟨_, h, sub_sub_cancel _ _⟩⟩⟩
  -- the pieces
  obtain ⟨R, hR⟩ := exists_isRow h01 (by norm_num) (by norm_num)
    (by norm_num : 1 / 2 ∈ Ioo (0 : ℝ) 1) fun e he => (hr e he).ne
  obtain ⟨R', hR'⟩ := exists_isRow h01' (by norm_num) (by norm_num)
    (by norm_num : 1 / 2 ∈ Ioo (0 : ℝ) 1) fun e he => (hr' e he).ne
  obtain ⟨V, hV, hVu⟩ := exists_isPlain_strands h01 hXn
  obtain ⟨V', hV', hVu'⟩ := exists_isPlain_strands h01' hXn'
  obtain ⟨N, hN, hNm, hNc⟩ := exists_nestedCap hUb (X := Y) (Y := ∅) (by simp [hY, hX, hX''])
    (by simp)
  obtain ⟨A, hA⟩ := exists_isHalves R V' hY hY
  obtain ⟨A', hA'⟩ := exists_isHalves V R' hY hY
  obtain ⟨K, hK⟩ := exists_isStack A N
  obtain ⟨K', hK'⟩ := exists_isStack A' N
  have hN' : HasClass (.nestedCap U.card) N := (hasClass_strands_comp _).1
    ((related_zero_tensor _).hasClass_iff.1 ((hasClass_comp_strands _).2
      ((related_tensor_zero _).hasClass_iff.1 hNc)))
  refine ⟨Y, ∅, K, K',
    ((hasClass_ring hR hr hXn).halves (hasClass_of_isPlain (w := .id _) hV') hA).stack hN' hK,
    ((hasClass_of_isPlain (w := .id _) hV).halves (hasClass_ring hR' hr' hXn') hA').stack hN' hK',
    IsIsotopic.twoEquivalent ?_⟩
  -- the tube
  have hS : ∀ p, p ∈ K.undotted ↔ ∃ i : U, ∃ t ∈ Icc (-2 : ℝ) 3, p = bentStrip (t, i, 0) := by
    rintro ⟨a, y, z⟩
    rw [hK.mem_undotted_iff, hA.mem_undotted_iff, hR.1, hVu', hNm]
    simp only [mem_ofPred_eq, hX, hX'', exists_eq_bentStrip_iff, mem_union, mem_iUnion, exists_or,
      exists_and_right, or_and_right, Subtype.exists, exists_prop, exists_eq_right',
      Finset.notMem_empty, false_and, false_or]
  let D : Set (ℝ × ℝ) := {w | (2 * w.1 - 1 / 2) ^ 2 + w.2 ^ 2 ≤ (1 / 3) ^ 2}
  have hDQ : D ⊆ Ioo 0 (1 / 2) ×ˢ Ioo (-1) 1 := fun w hw => by
    have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := 2 * w.1 - 1 / 2) (b := 1 / 3)
      (by linarith [sq_nonneg w.2, hw.out]) (by norm_num))
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := w.2) (b := 1 / 3)
      (by linarith [sq_nonneg (2 * w.1 - 1 / 2), hw.out]) (by norm_num))
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hD : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    exact ((Metric.isBounded_Ioo 0 _).prod (Metric.isBounded_Ioo (-1) 1)).subset hDQ
  refine (isTube_bentStrip (fun i : U => hUb.middle i i.2) hS).isIsotopic mapsTo_bentStrip hD
    (s := -1) (t := 2) (prod_mono (ordConnected_Ioo.uIcc_subset (by norm_num) (by norm_num)) hDQ)
    (𝒟 := ∅) (by simp) ?_ ?_ ?_
  · ext ⟨a, y, z⟩
    rw [hK.mem_undotted_iff, hA.mem_undotted_iff, hK'.mem_undotted_iff, hA'.mem_undotted_iff, hR.1,
      hVu', hR'.1, hVu]
  · rw [hK.2, hA.2, hR.2, hV'.1, hN]
    simp only [image_empty, union_empty, image_singleton, insert_empty_eq]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨⟨a, y, z⟩, ⟨h, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(-1, a / 2, y), ⟨rfl, ?_⟩, ?_⟩
      · simpa only [D, mem_ofPred_eq, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h
      · rw [bentStrip, bendMap_half_of_le (by norm_num)]
        norm_num
    · rintro _ ⟨⟨t, w, y⟩, ⟨rfl, h⟩, rfl⟩
      refine ⟨_, ⟨(2 * w, y, 1 / 2), ⟨h, rfl⟩, rfl⟩, ?_⟩
      rw [bentStrip, bendMap_half_of_le (by norm_num)]
      norm_num
  · rw [hK'.2, hA'.2, hR'.2, hV.1, hN]
    simp only [image_empty, union_empty, empty_union, image_singleton, insert_empty_eq]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨⟨a, y, z⟩, ⟨h, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(2, (1 - a) / 2, y), ⟨rfl, ?_⟩, ?_⟩
      · have h1 : (2 * ((1 - a) / 2) - 1 / 2) ^ 2 + y ^ 2 = (a - 1 / 2) ^ 2 + y ^ 2 := by ring
        exact h1.trans_le h
      · rw [bentStrip, bendMap_half_of_ge (by norm_num)]
        exact Prod.ext (by ring) (Prod.ext rfl (by norm_num))
    · rintro _ ⟨⟨t, w, y⟩, ⟨rfl, h⟩, rfl⟩
      have h1 : (1 - 2 * w - 1 / 2) ^ 2 + y ^ 2 = (2 * w - 1 / 2) ^ 2 + y ^ 2 := by ring
      refine ⟨_, ⟨(1 - 2 * w, y, 1 / 2), ⟨h1.trans_le h, rfl⟩, rfl⟩, ?_⟩
      rw [bentStrip, bendMap_half_of_ge (by norm_num)]
      exact Prod.ext (by ring) (Prod.ext rfl (by norm_num))

end Kirby.CubeTangle

end
