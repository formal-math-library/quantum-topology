/-
The product handlebody in standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Columns
import Canon.Lemmas.FurtherNotions.KirbyStack.VerticalStrands
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.CylinderStrips
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Heights

/-!
# The identity in standard form

The product `M_s × [0, 1]` is 2-equivalent to the relative 2-handlebody in standard form that is
built from `2 s` vertical strands.  Its attaching bands lie flat in the plane of the picture, while
those of the standard form are perpendicular to it.  So the bands are given a quarter turn, and then
the front face is stretched.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isBuiltFrom_cylinder`: the product in standard form.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s : ℕ} {p : Space}

/-! ### A quarter turn -/

/-- The bands of the product lie flat in the plane of the picture. -/
theorem mem_trace_cylinder_iff : p ∈ (Handlebody.cylinder s).trace ↔
    p ∈ (cylinderBase s).region.outside ∧ p 1 = 0 ∧
      ∃ k < 2 * s, |p 0 - (k + 1 / 2)| ≤ stripWidth (p 2) / 4 := by
  rw [mem_trace_cylinder, exists_lt_two_mul_iff]
  constructor
  · rintro ⟨hp, i, hi, b, w, ⟨h1, h0⟩, rfl⟩
    refine ⟨hp, by cases b <;> simp [standardFoot, h1], i, hi, b, ?_⟩
    rw [standardFoot_apply_zero, standardFoot_apply_two, add_sub_cancel_left, zero_add, abs_div,
      abs_mul]
    cases b <;> simp <;> linarith
  · rintro ⟨hp, h1, i, hi, b, h0⟩
    refine ⟨hp, i, hi, b, !₂[8 * ((if b then -1 else 1) * (p 0 - ((2 * i + b.toNat : ℕ) + 1 / 2))),
      8 * p 1, 8 * p 2], ⟨by simp [h1], ?_⟩, ?_⟩
    · have h : |(if b then -1 else 1 : ℝ)| = 1 := by cases b <;> simp
      have e : |8 * ((if b then -1 else 1) * (p 0 - ((2 * i + b.toNat : ℕ) + 1 / 2)))| ≤
          2 * stripWidth (8 * p 2 / 8) := by
        rw [mul_div_cancel_left₀ _ (by norm_num), abs_mul, abs_mul, h,
          abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      exact e
    · ext j
      cases b <;> fin_cases j <;> simp [standardFoot]
      all_goals ring

/-- A quarter turn of the columns, near their axes. -/
theorem exists_turnColumns_eq {θ : ℝ} (hθ : |θ| = Real.pi / 2) {k : ℕ}
    (h : axisDist (k + 1 / 2) p ≤ 9 / 64) :
    ∃ e : ℝ, |e| = 1 ∧ turnColumns θ p = !₂[k + 1 / 2 - p 1 * e, (p 0 - (k + 1 / 2)) * e, p 2] := by
  have h1 : |(-1) ^ k * θ| = Real.pi / 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hθ]
  have h2 : Real.cos ((-1) ^ k * θ) = 0 ∧ |Real.sin ((-1) ^ k * θ)| = 1 := by
    obtain h | h := (abs_eq (by positivity)).1 h1 <;> simp [h]
  refine ⟨_, h2.2, ?_⟩
  rw [turnColumns_of_le (k := k) (by simpa using h)]
  ext j
  fin_cases j <;> simp [h2.1]

/-- The bands of the product after a quarter turn. -/
theorem exists_isotopicB_cylinder (s : ℕ) : ∃ L, (Handlebody.cylinder s).link.IsotopicB L ∧
    ((Handlebody.cylinder s).withLink L).trace = ((cylinderBase s).region.outside : Set Space) ∩
      verticalStrips (2 * s) fun z => stripWidth z / 4 := by
  have hV : ∀ φ ∈ (cylinderBase s).region.feet, ∃ i z, φ = standardFoot i z := by
    rintro φ ((⟨i, -, rfl⟩ | hφ) | ⟨i, -, rfl⟩)
    · exact ⟨i, _, rfl⟩
    · exact hφ.elim
    · exact ⟨i, _, rfl⟩
  have hE := isEmbedding_turnColumns (cylinderBase s) hV
  obtain ⟨L, hL, hLt⟩ := (Handlebody.cylinder s).exists_isotopicB_turnColumns hV (Real.pi / 2)
  have h1 : ∀ w : ℝ, |w| ≤ 3 / 8 → w ^ 2 ≤ 9 / 64 := fun w hw =>
    (sq_le_sq.2 (hw.trans (le_abs_self _))).trans (by norm_num)
  have h2 : ∀ {p : Space}, p ∈ (cylinderBase s).region.outside → stripWidth (p 2) / 4 ≤ 3 / 8 :=
    fun hp => by linarith [stripWidth_le hp.1.1 hp.1.2]
  have hpi : |Real.pi / 2| = Real.pi / 2 := abs_of_pos (by positivity)
  refine ⟨L, hL, hLt.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ho, hp1, k, hk, hp0⟩ := mem_trace_cylinder_iff.1 hp
    refine ⟨(hE _).mem_outside p ho, ?_⟩
    obtain ⟨e, he, h⟩ := exists_turnColumns_eq (k := k) (p := p) hpi (by
      rw [axisDist, hp1]
      linarith [h1 _ (hp0.trans (h2 ho))])
    rw [h]
    exact ⟨by simpa [abs_mul, he] using hp0, k, hk, by simp [hp1]⟩
  · rintro q ⟨ho, hq1, k, hk, hq0⟩
    refine ⟨turnColumns (-(Real.pi / 2)) q, ?_, by
      rw [turnColumns_turnColumns, neg_add_cancel, turnColumns_zero]⟩
    obtain ⟨e, he, h⟩ := exists_turnColumns_eq (k := k) (p := q) ((abs_neg _).trans hpi) (by
      rw [axisDist, hq0]
      linarith [h1 _ (hq1.trans (h2 ho))])
    refine mem_trace_cylinder_iff.2 ⟨(hE _).mem_outside q ho, ?_⟩
    rw [h]
    exact ⟨by simp [hq0], k, hk, by simpa [abs_mul, he] using hq1⟩

/-- An isotopy of the front face carries exactly the points outside the feet to points outside the
feet. -/
theorem OneHandlebody.IsCarriedTo.mem_outside_iff {s t : ℕ} {V V' : OneHandlebody s t}
    {F : ℝ → Space → Space} (h : V.IsCarriedTo V' (F 1))
    (hF : Handlebody.IsFaceIsotopy s t V.height V'.height F) :
    F 1 p ∈ V'.region.outside ↔ p ∈ V.region.outside := by
  refine ⟨fun hp => ⟨hF.apply_mem_slab_iff.1 hp.1, fun hp' => hp.2 ?_⟩,
    (h.isEmbedding hF).mem_outside p⟩
  simp only [mem_iUnion] at hp' ⊢
  obtain ⟨φ, hφ, b, v, hv, rfl⟩ := hp'
  obtain ⟨ψ, hψ, hφψ⟩ := h.exists_feet hF hφ
  exact ⟨ψ, hψ, b, v, hv, hφψ b (closedBall_subset_closedBall (by norm_num) hv)⟩

/-! ### The product in standard form -/

/-- The ratio of two positive functions on an interval that agree near its ends. -/
theorem exists_ratio {h : ℝ} {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha0 : ∀ z ∈ Ioo 0 h, 0 < a z) (hb0 : ∀ z ∈ Ioo 0 h, 0 < b z)
    (hab : ∀ z, z ≤ 1 / 4 ∨ h - 1 / 4 ≤ z → a z = b z) :
    ∃ m, ContDiff ℝ ∞ m ∧ (∀ z, 0 < m z) ∧ (∀ z, z ≤ 1 / 4 ∨ h - 1 / 4 ≤ z → m z = 1) ∧
      ∀ z ∈ Ioo 0 h, a z * m z = b z := by
  have h1 : ∀ z, z ≤ 1 / 4 ∨ h - 1 / 4 ≤ z → (if z ∈ Ioo 0 h then b z / a z else 1) = 1 :=
    fun z hz => by
      split_ifs with hz'
      · rw [hab z hz, div_self (hb0 z hz').ne']
      · rfl
  refine ⟨fun z => if z ∈ Ioo 0 h then b z / a z else 1, contDiff_iff_contDiffAt.2 fun z => ?_,
    fun z => ?_, h1, fun z hz => ?_⟩
  · by_cases hz : z ∈ Ioo 0 h
    · refine (hb.contDiffAt.div ha.contDiffAt (ha0 z hz).ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using if_pos hy
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      obtain hz | hz := not_and_or.1 hz
      · filter_upwards [Iio_mem_nhds (show z < 1 / 4 by linarith)] with y hy
        exact h1 y (Or.inl hy.le)
      · filter_upwards [Ioi_mem_nhds (show h - 1 / 4 < z by linarith)] with y hy
        exact h1 y (Or.inr hy.le)
  · beta_reduce
    split_ifs with hz
    · exact div_pos (hb0 z hz) (ha0 z hz)
    · exact one_pos
  · beta_reduce
    rw [if_pos hz, mul_div_cancel₀ _ (ha0 z hz).ne']

/-- The product `M_s × [0, 1]` is 2-equivalent to a relative 2-handlebody in standard form, built
from vertical strands. -/
theorem exists_isBuiltFrom_cylinder {w : List Bool} (hw : w.length = 2 * s) (k : ℕ → ℕ) :
    ∃ W : Handlebody s s, W.IsBuiltFrom 0 k (FramedTangleB.strands w) ∧
      (Handlebody.cylinder s).TwoEquivalent W := by
  obtain ⟨L, hL, hLt⟩ := exists_isotopicB_cylinder s
  obtain ⟨σ, hσ, hσd, hσ0, hσ1⟩ := exists_stretch (h := 2) (h' := 3) (by norm_num) (by norm_num)
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  have hσ2 : ∀ z ∈ Ioo (0 : ℝ) 2, 0 < σ z ∧ σ z < 3 := fun z hz => by
    have h1 := hσm hz.1
    have h2 := hσm hz.2
    rw [hσ0 0 (by norm_num)] at h1
    rw [hσ1 2 (by norm_num)] at h2
    exact ⟨h1, by linarith⟩
  obtain ⟨m, hm, hm0, hm1, hab⟩ := exists_ratio (h := 2) (a := fun z => stripWidth z / 4)
    (b := fun z => 3 / 32 * (spread (σ z) * spread (3 - σ z)))
    (contDiff_stripWidth.div_const _) (contDiff_const.mul ((contDiff_spread.comp hσ).mul
      (contDiff_spread.comp (contDiff_const.sub hσ))))
    (fun z hz => div_pos (stripWidth_pos hz.1 hz.2) (by norm_num))
    (fun z hz => mul_pos (by norm_num) (mul_pos (spread_pos (hσ2 z hz).1)
      (spread_pos (by linarith [hσ2 z hz])))) (by
      rintro z (hz | hz)
      · rw [hσ0 z hz, stripWidth_of_le (by linarith), spread_of_le hz, spread_of_ge (by linarith)]
        ring
      · rw [hσ1 z hz, stripWidth_of_ge (by linarith), spread_of_ge (by linarith),
          spread_of_le (by linarith)]
        ring)
  obtain ⟨F, hF, hF1⟩ := Handlebody.exists_isFaceIsotopy_stretch s s hσ hσd hσ0 hσ1 hm hm0 hm1
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  let W₁ : Handlebody s s := (Handlebody.cylinder s).withLink L
  have hF₁ : Handlebody.IsFaceIsotopy s s W₁.height 3 F := hF
  have hV := W₁.isCarriedTo_carry hF₁ h3
  refine ⟨W₁.carry hF₁ h3, ⟨isPlaced_strands hw k, ?_, ?_, 3 / 32,
    isThin_strands (by norm_num) (by norm_num), ?_⟩, ?_⟩
  · show (3 : ℝ) = 1 + 2
    norm_num
  · refine (image_empty _).trans (eq_empty_of_forall_notMem ?_).symm
    rintro φ ⟨i, hi, -⟩
    exact absurd hi (Nat.not_lt_zero i)
  · have hmem : ∀ {p}, p ∈ W₁.region.outside → (F 1 p ∈ verticalStrips (2 * s) (fun z =>
        3 / 32 * (spread z * spread (3 - z))) ↔ p ∈ verticalStrips (2 * s) fun z =>
          stripWidth z / 4) := fun {p} hp => by
      rw [hF1]
      refine and_congr ?_ Iff.rfl
      show |p 1 * m (p 2)| ≤ 3 / 32 * (spread (σ (p 2)) * spread (3 - σ (p 2))) ↔ _
      rw [← hab _ hp.1, abs_mul, abs_of_pos (hm0 _), mul_le_mul_iff_left₀ (hm0 _)]
    refine (W₁.trace_carry hF₁ h3).trans ?_
    rw [hLt]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨ho, hp⟩, rfl⟩
      have ho' := (hV.mem_outside_iff hF₁).2 ho
      exact ⟨ho', (mem_legs_union_ribbon_iff hw ho'.1.1 ho'.1.2).2 ((hmem ho).2 hp)⟩
    · rintro q ⟨ho', hq⟩
      obtain ⟨p, rfl⟩ := (hF₁.bijective 1).2 q
      have ho := (hV.mem_outside_iff hF₁).1 ho'
      exact ⟨p, ⟨ho, (hmem ho).1 ((mem_legs_union_ribbon_iff hw ho'.1.1 ho'.1.2).1 hq)⟩, rfl⟩
  · exact .trans _ _ _ (.rel _ _ (Or.inl (Or.inr ⟨L, hL, rfl⟩)))
      (.rel _ _ (Or.inl (W₁.isIsotopic_carry hF₁ h3)))

end FurtherNotions.RelativeHandlebody

end
