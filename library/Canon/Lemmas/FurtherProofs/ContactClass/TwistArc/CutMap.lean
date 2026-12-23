/-
The map that closes the gaps of a surface cut along strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CutHeight

/-!
# Closing the gaps of a surface cut along strips

A surface with gaps about the middles of its strips is mapped onto the surface without gaps by
stretching the strips.  The two sides of a gap go to the middle of the strip, and nothing else is
identified.

## Main results

* `FurtherProofs.ContactClass.IsPlaneStrips.exists_cutMap`: the map.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The numbers `u` with `w ≤ |u|` stretched over the line, fixed where `2 ≤ |u|`. -/
def stretch (w u : ℝ) : ℝ :=
  u / |u| * min |u| (2 * (|u| - w) / (2 - w))

variable {w : ℝ}

/-- Stretching fixes the numbers of absolute value at least two. -/
theorem stretch_of_two_le (h0 : 0 < w) (h1 : w ≤ 1) {u : ℝ} (hu : 2 ≤ |u|) : stretch w u = u := by
  rw [stretch, min_eq_left, div_mul_cancel₀ _ ((zero_lt_two.trans_le hu).ne')]
  rw [le_div_iff₀ (sub_pos.2 (h1.trans_lt one_lt_two))]
  nlinarith

/-- The absolute value of a stretched number. -/
theorem abs_stretch (h0 : 0 < w) (h1 : w ≤ 1) {u : ℝ} (hu : w ≤ |u|) :
    |stretch w u| = min |u| (2 * (|u| - w) / (2 - w)) := by
  have hu0 : |u| ≠ 0 := (h0.trans_le hu).ne'
  rw [stretch, abs_mul, abs_div, abs_abs, div_self hu0, one_mul, abs_of_nonneg]
  exact le_min (abs_nonneg u) (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hu))
      (sub_nonneg.2 (h1.trans one_le_two)))

/-- Only the ends of the gap are stretched to zero. -/
theorem stretch_eq_zero_iff (h0 : 0 < w) (h1 : w ≤ 1) {u : ℝ} (hu : w ≤ |u|) :
    stretch w u = 0 ↔ |u| = w := by
  rw [← abs_eq_zero, abs_stretch h0 h1 hu]
  constructor
  · intro h
    rcases min_eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    · linarith
    · rcases div_eq_zero_iff.1 h with h | h <;> linarith
  · intro h
    rw [h, sub_self, mul_zero, zero_div, min_eq_right h0.le]

/-- Stretching is injective but for the ends of the gap. -/
theorem eq_or_eq_neg_of_stretch_eq (h0 : 0 < w) (h1 : w ≤ 1) {u v : ℝ} (hu : w ≤ |u|)
    (hv : w ≤ |v|) (h : stretch w u = stretch w v) : u = v ∨ |u| = w ∧ v = -u := by
  have hmono : StrictMono fun x => min x (2 * (x - w) / (2 - w)) := fun x y hxy =>
    lt_min ((min_le_left _ _).trans_lt hxy) ((min_le_right _ _).trans_lt
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) zero_lt_two)
          (sub_pos.2 (h1.trans_lt one_lt_two))))
  have he : |u| = |v| := hmono.injective
    ((abs_stretch h0 h1 hu).symm.trans ((congrArg _ h).trans (abs_stretch h0 h1 hv)))
  rcases abs_eq_abs.1 he with h' | h'
  · exact Or.inl h'
  · refine Or.inr ⟨(stretch_eq_zero_iff h0 h1 hu).1 ?_, by rw [h', neg_neg]⟩
    have hn : stretch w u = -stretch w v := by
      rw [h', stretch, stretch, abs_neg, neg_div, neg_mul]
    linarith

/-- Stretching is onto. -/
theorem exists_stretch_eq (h0 : 0 < w) (h1 : w ≤ 1) (v : ℝ) : ∃ u, w ≤ |u| ∧ stretch w u = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨w, (abs_of_pos h0).ge, (stretch_eq_zero_iff h0 h1 (abs_of_pos h0).ge).2 (abs_of_pos h0)⟩
  have hv0 : 0 < |v| := abs_pos.2 hv
  rcases le_or_gt 2 |v| with h2 | h2
  · exact ⟨v, h1.trans (one_le_two.trans h2), stretch_of_two_le h0 h1 h2⟩
  set x := w + |v| * (2 - w) / 2 with hx
  have hxw : w ≤ x := by rw [hx]; linarith [mul_nonneg hv0.le (by linarith : (0 : ℝ) ≤ 2 - w)]
  have hu : |v / |v| * x| = x := by
    rw [abs_mul, abs_div, abs_abs, div_self hv0.ne', one_mul, abs_of_nonneg (h0.le.trans hxw)]
  have hx0 : x ≠ 0 := (h0.trans_le hxw).ne'
  refine ⟨v / |v| * x, hxw.trans hu.ge, ?_⟩
  have h3 : 2 * (x - w) / (2 - w) = |v| := by
    rw [hx]
    field_simp [((sub_pos.2 (h1.trans_lt one_lt_two)).ne' : (2 : ℝ) - w ≠ 0)]
    ring
  rw [stretch, hu, h3, min_eq_right (by nlinarith), mul_div_assoc, div_self hx0, mul_one,
    div_mul_cancel₀ _ hv0.ne']

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  {h : Y → ℝ} {e : κ → ℝ × ℝ → Y}

/-- **Closing the gaps.**  The part of a surface where a height `H` with gaps along strips is not
negative is mapped onto the part where the height `h` is not negative; exactly the two sides of each
gap are identified. -/
theorem IsPlaneStrips.exists_cutMap [T2Space Y] [Finite κ] (he : IsPlaneStrips h e) {H : Y → ℝ}
    {w : κ → ℝ → ℝ} (hwc : ∀ i, Continuous (w i)) (hw : ∀ i s, 0 < w i s ∧ w i s ≤ 1)
    (hoff : ∀ y, (∀ i p, e i p ≠ y) → H y = h y)
    (hnn : ∀ i s u, 0 ≤ H (e i (s, u)) ↔ s ∈ Icc 0 1 ∧ w i s ≤ |u|)
    (hpos : ∀ i s u, 0 < H (e i (s, u)) ↔ s ∈ Ioo 0 1 ∧ w i s < |u|) :
    ∃ θ : Y → Y, ContinuousOn θ {y | 0 ≤ H y} ∧ θ '' {y | 0 ≤ H y} = {y | 0 ≤ h y} ∧
      (∀ i s u, |u| = w i s → θ (e i (s, u)) = e i (s, 0)) ∧
      (∀ x y, 0 ≤ H x → 0 ≤ H y → θ x = θ y → x = y ∨
        ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ u, |u| = w i s ∧ x = e i (s, u) ∧ y = e i (s, -u)) ∧
      (∀ y, 0 ≤ H y →
        (0 < H y ↔ 0 < h (θ y) ∧ ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, e i (s, 0) ≠ θ y)) ∧
      ∀ y, 0 ≤ H y →
        (h (θ y) = 0 ↔ H y = 0 ∧ ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u, |u| = w i s → e i (s, u) ≠ y) := by
  let f : κ × ℝ × ℝ → Y := fun q => e q.1 q.2
  have hf : Injective f := fun p q hpq =>
    Prod.ext (he.eq_of_apply_eq hpq).1 (he.eq_of_apply_eq hpq).2
  let θ : Y → Y := extend f (fun q => e q.1 (q.2.1, stretch (w q.1 q.2.1) q.2.2)) id
  have hθ : ∀ i s u, θ (e i (s, u)) = e i (s, stretch (w i s) u) := fun i s u =>
    hf.extend_apply _ _ (i, s, u)
  have hθoff : ∀ y, (∀ i p, e i p ≠ y) → θ y = y := fun y hy =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => hy q.1 q.2 hq
  have hcase : ∀ y, (∃ i s u, e i (s, u) = y) ∨ ∀ i p, e i p ≠ y := fun y => by
    by_cases hy : ∃ i p, e i p = y
    · obtain ⟨i, ⟨s, u⟩, hp⟩ := hy
      exact Or.inl ⟨i, s, u, hp⟩
    · push Not at hy
      exact Or.inr hy
  refine ⟨θ, fun y hy => ?_, ?_, fun i s u hu => ?_, fun x y hx hy hxy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · rcases hcase y with ⟨i, s, u, rfl⟩ | hy'
    · have hu : u ≠ 0 := abs_pos.1 ((hw i s).1.trans_le ((hnn i s u).1 hy).2)
      have hei : IsOpenEmbedding (e i) :=
        (he.isLocalDiffeomorph i).isLocalHomeomorph.isOpenEmbedding_of_injective
          fun p q hpq => (he.eq_of_apply_eq hpq).2
      refine ContinuousAt.continuousWithinAt (hei.continuousAt_iff.1 ?_)
      rw [show θ ∘ e i = fun p => e i (p.1, stretch (w i p.1) p.2) from
        funext fun p => hθ i p.1 p.2]
      have hw' : ContinuousAt (fun p : ℝ × ℝ => w i p.1) (s, u) :=
        ((hwc i).comp continuous_fst).continuousAt
      have h2 : (2 : ℝ) - w i s ≠ 0 := (sub_pos.2 ((hw i s).2.trans_lt one_lt_two)).ne'
      exact hei.continuous.continuousAt.comp (continuousAt_fst.prodMk
        ((continuousAt_snd.div continuousAt_snd.abs (abs_ne_zero.2 hu)).mul
          (continuousAt_snd.abs.min ((continuousAt_const.mul (continuousAt_snd.abs.sub hw')).div
            (continuousAt_const.sub hw') h2))))
    · have hK : IsCompact (⋃ i, e i '' (Icc 0 1 ×ˢ Icc (-2) 2)) := isCompact_iUnion fun i =>
        (isCompact_Icc.prod isCompact_Icc).image (he.isLocalDiffeomorph i).contMDiff.continuous
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hθoff y hy')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds
        (x := y) (by simp [hy'])), self_mem_nhdsWithin] with z hz hzR
      rcases hcase z with ⟨i, s, u, rfl⟩ | hz'
      · rw [hθ, stretch_of_two_le (hw i s).1 (hw i s).2, id]
        exact (not_le.1 fun h =>
          hz (mem_iUnion.2 ⟨i, _, ⟨((hnn i s u).1 hzR).1, abs_le.1 h⟩, rfl⟩)).le
      · exact hθoff z hz'
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hcase y with ⟨i, s, u, rfl⟩ | hy'
      · rw [hθ]
        exact (he.height_nonneg_iff i s _).2 ((hnn i s u).1 hy).1
      · rw [hθoff y hy', mem_ofPred_eq, ← hoff y hy']
        exact hy
    · intro hz
      rcases hcase z with ⟨i, s, v, rfl⟩ | hz'
      · obtain ⟨u, hu, hv⟩ := exists_stretch_eq (hw i s).1 (hw i s).2 v
        exact ⟨e i (s, u), (hnn i s u).2 ⟨(he.height_nonneg_iff i s v).1 hz, hu⟩, by rw [hθ, hv]⟩
      · exact ⟨z, (hoff z hz').ge.trans' hz, hθoff z hz'⟩
  · rw [hθ, (stretch_eq_zero_iff (hw i s).1 (hw i s).2 hu.ge).2 hu]
  · rcases hcase x with ⟨i, s, u, rfl⟩ | hx' <;> rcases hcase y with ⟨j, t, v, rfl⟩ | hy'
    · rw [hθ, hθ] at hxy
      obtain ⟨rfl, hst⟩ := he.eq_of_apply_eq hxy
      obtain ⟨rfl, huv⟩ := Prod.mk.inj hst
      have hs := (hnn i s u).1 hx
      rcases eq_or_eq_neg_of_stretch_eq (hw i s).1 (hw i s).2 hs.2 ((hnn i s v).1 hy).2 huv with
        rfl | ⟨hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, s, hs.1, u, hu, rfl, rfl⟩
    · rw [hθ, hθoff y hy'] at hxy
      exact absurd hxy (hy' _ _)
    · rw [hθ, hθoff x hx'] at hxy
      exact absurd hxy.symm (hx' _ _)
    · rw [hθoff x hx', hθoff y hy'] at hxy
      exact Or.inl hxy
  · rcases hcase y with ⟨i, s, u, rfl⟩ | hy'
    · have hs := (hnn i s u).1 hy
      rw [hθ, he.height_pos_iff, hpos]
      refine and_congr_right fun hso => ⟨fun hu j t _ hjt => hu.ne' ?_, fun h0 => ?_⟩
      · exact (stretch_eq_zero_iff (hw i s).1 (hw i s).2 hs.2).1
          (Prod.mk.inj (he.eq_of_apply_eq hjt).2).2.symm
      · refine lt_of_le_of_ne hs.2 fun hu => h0 i s hs.1 ?_
        rw [(stretch_eq_zero_iff (hw i s).1 (hw i s).2 hs.2).2 hu.symm]
    · rw [hθoff y hy', hoff y hy']
      exact (and_iff_left fun i s _ => hy' i _).symm
  · rcases hcase y with ⟨i, s, u, rfl⟩ | hy'
    · have hs := (hnn i s u).1 hy
      have h1 : ∀ v, h (e i (s, v)) = 0 ↔ s ∉ Ioo 0 1 := fun v => by
        rw [← he.height_pos_iff i s v, not_lt]
        exact ⟨le_of_eq, fun h => le_antisymm h ((he.height_nonneg_iff i s v).2 hs.1)⟩
      have h2 : H (e i (s, u)) = 0 ↔ ¬ (s ∈ Ioo 0 1 ∧ w i s < |u|) := by
        rw [← hpos i s u, not_lt]
        exact ⟨le_of_eq, fun h => le_antisymm h hy⟩
      rw [hθ, h1, h2]
      refine ⟨fun h => ⟨fun h' => h h'.1, fun j t ht v _ hjt => ?_⟩, fun h hso => ?_⟩
      · obtain ⟨rfl, h'⟩ := he.eq_of_apply_eq hjt
        exact h ((Prod.mk.inj h').1 ▸ ht)
      · exact h.2 i s hso u (le_antisymm (not_lt.1 fun hu => h.1 ⟨hso, hu⟩) hs.2) rfl
    · rw [hθoff y hy', hoff y hy']
      exact (and_iff_left fun i s _ u _ => hy' i _).symm

end FurtherProofs.ContactClass
