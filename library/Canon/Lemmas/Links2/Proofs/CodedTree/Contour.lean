/-
Contours on circles cut into arcs, and the official contour functions.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourTree
import Canon.Published2.CodedTree
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Contours on circles cut into arcs

A permutation of a finite set and a positive length for each element give circles cut into arcs. A
contour `Surface.Contour` on them is a family of official contour functions, one on each circle, and
it identifies two points exactly when the official relation of the coded tree does.

## Main statements

* `Published2.Links.CodedTree.exists_height_eq_iff`: contours are families of contour functions.
* `Published2.Links.CodedTree.rel_iff`: the identified points.
-/

noncomputable section

open Filter Function Set Surface
open scoped Topology

namespace Published2.Links.CodedTree

variable {D : Type} (π : Equiv.Perm D) (ℓ : D → ℝ)

/-- The length of the circle on which an arc lies. -/
def perimeter (d : D) : ℝ :=
  arcSum π ℓ d (minimalPeriod π d)

variable {π ℓ}

/-- The height function of a contour on the circle of an arc, read from the start of the arc. -/
def onCircle (c : Contour π ℓ) (d : D) : AddCircle (perimeter π ℓ d) → ℝ :=
  (c.height_periodic d).lift

theorem onCircle_coe (c : Contour π ℓ) (d : D) (t : ℝ) : onCircle c d t = c.height d t :=
  rfl

variable [Finite D] (hℓ : ∀ d, 0 < ℓ d)
include hℓ

/-- On every circle the height function of a contour is an official contour function. -/
theorem isContour_onCircle (c : Contour π ℓ) (d : D) :
    Published2.CodedTree.IsContour (onCircle c d) where
  continuous := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (c.line hℓ d).continuous_f
  nonneg := by
    rintro ⟨t⟩
    exact c.height_nonneg d t
  exists_eq_zero := let ⟨t, ht⟩ := c.exists_height_eq_zero d; ⟨t, ht⟩
  exists_slopes := by
    have : Fact (0 < perimeter π ℓ d) := ⟨c.circle_pos hℓ d⟩
    refine ⟨(↑) '' ⋃ v ∈ (c.line hℓ d).crit, {t ∈ Icc 0 (perimeter π ℓ d) | c.height d t = v},
      ((c.line hℓ d).finite_crit.biUnion fun v _ => (c.line hℓ d).finite_level v _ _).image _,
      fun x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨ε, hε, s, hs, h⟩ := (c.line hℓ d).straight t fun h =>
      hx (mem_image_of_mem _ (mem_biUnion h ⟨Ico_subset_Icc_self ht, rfl⟩))
    have key : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) = s := by
      rcases hs with rfl | rfl
      exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
    obtain ⟨σ, rfl⟩ := key
    refine ⟨σ, Filter.mem_of_superset (Icc_mem_nhds (neg_lt_zero.2 hε) hε) fun u hu => ?_⟩
    exact h u hu

/-- **Contours are families of contour functions.** A family of functions on the line is the family
of the heights of a contour exactly when the function of an arc, moved by the length of the arc, is
that of the next arc, and each function comes from an official contour function on the circle of the
arc. Here there are finitely many arcs, of positive length. -/
theorem exists_height_eq_iff {h : D → ℝ → ℝ} :
    (∃ c : Contour π ℓ, c.height = h) ↔ (∀ d t, h (π d) t = h d (t + ℓ d)) ∧
      ∀ d, ∃ f : AddCircle (perimeter π ℓ d) → ℝ, Published2.CodedTree.IsContour f ∧
        ∀ t : ℝ, f t = h d t := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.height_shift, fun d => ⟨_, isContour_onCircle hℓ c d, fun t => rfl⟩⟩
  · rintro ⟨hs, hf⟩
    choose f hf hfh using hf
    choose s hfin hslope using fun d => (hf d).exists_slopes
    have hinj : ∀ d, ((↑) ⁻¹' s d ∩ Ioo 0 (ℓ d)).Finite := fun d => by
      have hle : ℓ d ≤ perimeter π ℓ d := by
        have := arcSum_mono (π := π) (d := d) hℓ
          (minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts d))
        simpa [arcSum, perimeter] using this
      have : Fact (0 < perimeter π ℓ d) := ⟨(hℓ d).trans_le hle⟩
      refine .of_finite_image ((hfin d).subset (image_subset_iff.2 inter_subset_left)) ?_
      refine fun t ht u hu h => (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ?_ ?_).1 h
      · exact ⟨ht.2.1.le, by linarith [ht.2.2]⟩
      · exact ⟨hu.2.1.le, by linarith [hu.2.2]⟩
    refine ⟨⟨h, hs, fun d t => hfh d t ▸ (hf d).nonneg t, fun d => ?_, fun d => (hinj d).toFinset,
      fun d a b ha hab hb hbr => ?_⟩, rfl⟩
    · obtain ⟨⟨t⟩, ht⟩ := (hf d).exists_eq_zero
      exact ⟨t, (hfh d t).symm.trans ht⟩
    · rcases hab.eq_or_lt with rfl | hab
      · simp
      have hc : Continuous (h d) :=
        ((hf d).continuous.comp (AddCircle.continuous_mk' _)).congr (hfh d)
      have hd : ∀ x ∈ Ioo a b, ∃ σ : ℤˣ, HasDerivAt (h d) (σ : ℤ) x := fun x hx => by
        obtain ⟨σ, hσ⟩ := hslope d x fun hxs => by
          have := hbr x ((hinj d).mem_toFinset.2 ⟨hxs, ha.trans_lt hx.1, hx.2.trans_le hb⟩)
          rcases this with h | h
          exacts [h.not_gt hx.1, h.not_gt hx.2]
        have hl : HasDerivAt (fun y => h d x + (σ : ℤ) * (y - x)) ((σ : ℤ) : ℝ) x := by
          simpa using (((hasDerivAt_id x).sub_const x).const_mul ((σ : ℤ) : ℝ)).const_add (h d x)
        have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) :=
          Continuous.tendsto' (by fun_prop) _ _ (sub_self x)
        refine ⟨σ, hl.congr_of_eventuallyEq ((ht.eventually hσ).mono fun y hy => ?_)⟩
        rwa [← AddCircle.coe_add, hfh, hfh, add_sub_cancel] at hy
      choose! σ hσ using hd
      obtain ⟨x, -, hx⟩ := exists_hasDerivAt_eq_slope (h d) _ hab hc.continuousOn hσ
      rw [eq_div_iff (sub_pos.2 hab).ne'] at hx
      rcases Int.units_eq_one_or (σ x) with e | e <;> rw [e] at hx
      · exact Or.inl (by simpa using hx.symm)
      · exact Or.inr (by simpa using hx.symm)

/-- **The identified points agree.** Two points of arcs are identified by a contour exactly when
they lie on one circle and are one point of the official tree coded by the contour function of this
circle. The second arc follows after `n` steps, so that its points are found on the circle beyond
the first `n` arcs. -/
theorem rel_iff (c : Contour π ℓ) {p q : D} {t t' : ℝ} (ht : t ∈ Icc 0 (ℓ p))
    (ht' : t' ∈ Icc 0 (ℓ q)) :
    c.Rel (p, t) (q, t') ↔ ∃ n : ℕ, (π ^ n) p = q ∧
      Published2.CodedTree.circleSetoid (onCircle c p) t (arcSum π ℓ p n + t' : ℝ) := by
  obtain ⟨r, hr⟩ : minimalPeriod π p ∣ orderOf π :=
    IsPeriodicPt.minimalPeriod_dvd (by
      simp [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one])
  have hr0 : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ orderOf_pos π)
  have hC : Contour.linePeriod π ℓ p = r * perimeter π ℓ p := by
    have := c.arcSum_add_period p 0 r
    rwa [add_zero, mul_comm r, ← hr, arcSum_zero, add_zero] at this
  rw [c.rel_iff hℓ ht ht']
  constructor
  · rintro ⟨n, k, hn, h⟩
    refine ⟨n, hn, t, _, rfl, ?_, h⟩
    rw [hC, AddCircle.coe_add _ (arcSum π ℓ p n + t'), add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨k * r, by simp [mul_assoc]⟩
  · rintro ⟨n, hn, x, y, hx, hy, he, hmin⟩
    obtain ⟨a, ha⟩ := QuotientAddGroup.eq.1 hx
    obtain ⟨b, hb⟩ := QuotientAddGroup.eq.1 hy
    have ha' : t = x + a * perimeter π ℓ p := by simp at ha; linarith
    have hb' : arcSum π ℓ p n + t' = y + b * perimeter π ℓ p := by simp at hb; linarith
    have hm : 0 ≤ a - b + |a - b| * r := by
      have : |a - b| ≤ |a - b| * r := le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hr0)
      linarith [neg_abs_le (a - b)]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm
    have hm' : (a - b + |a - b| * r : ℝ) = m := by exact_mod_cast hm
    have hper : ∀ z, c.height p (z + a * perimeter π ℓ p) = c.height p z :=
      (c.height_periodic p).int_mul a
    refine ⟨m * minimalPeriod π p + n, -|a - b|, ?_, ?_⟩
    · rw [add_comm, pow_add, Equiv.Perm.mul_apply, Contour.pow_minimalPeriod, hn]
    · have e : arcSum π ℓ p (m * minimalPeriod π p + n) + t' +
          ((-|a - b| : ℤ) : ℝ) * Contour.linePeriod π ℓ p = y + a * perimeter π ℓ p := by
        rw [c.arcSum_add_period, hC, ← hm']
        push_cast
        show (_ : ℝ) * perimeter π ℓ p + _ + _ + _ = _
        linear_combination hb'
      rw [e, ha']
      refine ⟨(hper x).trans (he.trans (hper y).symm), ?_⟩
      rw [← image_add_const_uIcc, forall_mem_image]
      intro z hz
      exact (hper x).trans_le ((hmin z hz).trans_eq (hper z).symm)

end Published2.Links.CodedTree
