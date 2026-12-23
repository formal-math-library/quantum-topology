import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration

/-!
# Levels and segments of weighted flags

A weighted flag is determined by its levels. In an apartment the levels of the straight segment
between two flags are sums of meets of their levels, so the segment does not depend on the
apartment; by the inequality of Bruhat and Tits it is the only geodesic.

* `GarsideBaxter.Orthoscheme.WeightedFlag.eq_of_level_eq`: a flag is given by its levels.
* `GarsideBaxter.Orthoscheme.WeightedFlag.segment`: the segment between two flags.
* `GarsideBaxter.Orthoscheme.WeightedFlag.level_segment`: its levels.
* `GarsideBaxter.Orthoscheme.WeightedFlag.eq_segment`: its uniqueness.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*}
  (v w : WeightedFlag K V)

/-- The levels decrease. -/
theorem level_antitone : Antitone v.level :=
  fun _ _ h _ hx => le_trans (WithTop.coe_le_coe.2 h) hx

variable {v w}

/-- A flag is determined by its levels. -/
theorem eq_of_level_eq (h : ∀ s, v.level s = w.level s) : v = w := by
  refine WeightedFlag.ext (funext fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [v.map_zero', w.map_zero']
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (v.map_ne_top' x hx)
  obtain ⟨r', hr'⟩ := WithTop.ne_top_iff_exists.1 (w.map_ne_top' x hx)
  have h₁ : x ∈ w.level r := h r ▸ v.mem_level.2 hr.le
  have h₂ : x ∈ v.level r' := (h r').symm ▸ w.mem_level.2 hr'.le
  rw [mem_level, ← hr', WithTop.coe_le_coe] at h₁
  rw [mem_level, ← hr, WithTop.coe_le_coe] at h₂
  rw [← hr, ← hr', le_antisymm h₁ h₂]

/-- The levels of a flag in an adapted basis. -/
theorem Adapted.level_eq {b : Basis ι K V} {a : ι → ℝ} (h : v.Adapted b a) (s : ℝ) :
    v.level s = Submodule.span K (b '' {i | s ≤ a i}) := by
  refine le_antisymm (fun x hx => b.mem_span_image.2 fun i hi => WithTop.coe_le_coe.1
    (le_trans hx (h.apply_le (Finsupp.mem_support_iff.1 hi)))) (Submodule.span_le.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  simpa [h.apply_basis] using hi

/-- A level of the straight segment in an apartment is spanned by the meets of the levels of the
ends at values whose combination lies above it. -/
theorem level_ofBasis_mix {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℝ) :
    (ofBasis b fun i => (1 - t) * a i + t * c i).level s =
      ⨆ (α : ℝ) (β : ℝ) (_ : s ≤ (1 - t) * α + t * β), v.level α ⊓ w.level β := by
  rw [(adapted_ofBasis b _).level_eq]
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun α => iSup_le fun β => iSup_le ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (a i) (Submodule.mem_iSup_of_mem (c i)
      (Submodule.mem_iSup_of_mem hi ⟨(hv.apply_basis i).ge, (hw.apply_basis i).ge⟩))
  · rintro hs x ⟨hxv, hxw⟩
    refine b.mem_span_image.2 fun i hi => hs.trans ?_
    have ha := WithTop.coe_le_coe.1 (le_trans hxv (hv.apply_le (Finsupp.mem_support_iff.1 hi)))
    have hc := WithTop.coe_le_coe.1 (le_trans hxw (hw.apply_le (Finsupp.mem_support_iff.1 hi)))
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hc h0]

/-- The levels of the straight segment in an apartment lie in every set that contains `⊥`, is
closed under sums and contains the meets of the levels of the ends. -/
theorem level_ofBasis_mix_mem [Fintype ι] {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {P : Set (Submodule K V)}
    (hbot : ⊥ ∈ P) (hsup : ∀ p ∈ P, ∀ q ∈ P, p ⊔ q ∈ P)
    (hinf : ∀ α β, v.level α ⊓ w.level β ∈ P) (s : ℝ) :
    (ofBasis b fun i => (1 - t) * a i + t * c i).level s ∈ P := by
  have heq : (ofBasis b fun i => (1 - t) * a i + t * c i).level s =
      ({i | s ≤ (1 - t) * a i + t * c i} : Finset ι).sup
        fun i => v.level (a i) ⊓ w.level (c i) := by
    refine le_antisymm ?_ (Finset.sup_le fun i hi => ?_)
    · rw [(adapted_ofBasis b _).level_eq, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Finset.le_sup (f := fun i => v.level (a i) ⊓ w.level (c i))
        (mem_filter.2 ⟨mem_univ i, hi⟩) ⟨(hv.apply_basis i).ge, (hw.apply_basis i).ge⟩
    · rw [level_ofBasis_mix hv hw h0 h1]
      exact le_iSup_of_le (a i) (le_iSup_of_le (c i) (le_iSup_of_le (mem_filter.1 hi).2 le_rfl))
  exact heq ▸ Finset.sup_induction hbot hsup fun i _ => hinf _ _

/-- The values of two flags in a common adapted basis differ by at most their distance. -/
theorem Adapted.abs_sub_le_dist [Finite V] [Fintype ι] {b : Basis ι K V} {a c : ι → ℝ}
    (hv : v.Adapted b a) (hw : w.Adapted b c) (i : ι) : |a i - c i| ≤ dist v w := by
  rw [dist_eq_of_adapted hv hw, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (single_le_sum (f := fun j => (a j - c j) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))

/-! ### The segment -/

variable [Finite V] (v w)

/-- The segment between two flags: the combination of their values in a common adapted basis. -/
noncomputable def segment (t : ℝ) : WeightedFlag K V :=
  ofBasis (exists_common_adapted v w).choose fun i =>
    (1 - t) * (exists_common_adapted v w).choose_spec.choose i +
      t * (exists_common_adapted v w).choose_spec.choose_spec.choose i

variable {v w} {t : ℝ}

/-- The levels of the segment. -/
theorem level_segment (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℝ) :
    (v.segment w t).level s =
      ⨆ (α : ℝ) (β : ℝ) (_ : s ≤ (1 - t) * α + t * β), v.level α ⊓ w.level β :=
  level_ofBasis_mix (exists_common_adapted v w).choose_spec.choose_spec.choose_spec.1
    (exists_common_adapted v w).choose_spec.choose_spec.choose_spec.2 h0 h1 s

/-- The levels of the segment lie in every set that contains `⊥`, is closed under sums and
contains the meets of the levels of the ends. -/
theorem level_segment_mem (h0 : 0 ≤ t) (h1 : t ≤ 1) {P : Set (Submodule K V)} (hbot : ⊥ ∈ P)
    (hsup : ∀ p ∈ P, ∀ q ∈ P, p ⊔ q ∈ P) (hinf : ∀ α β, v.level α ⊓ w.level β ∈ P) (s : ℝ) :
    (v.segment w t).level s ∈ P :=
  level_ofBasis_mix_mem (exists_common_adapted v w).choose_spec.choose_spec.choose_spec.1
    (exists_common_adapted v w).choose_spec.choose_spec.choose_spec.2 h0 h1 hbot hsup hinf s

/-- In every common adapted basis the segment is the combination of the values. -/
theorem adapted_segment {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (v.segment w t).Adapted b fun i => (1 - t) * a i + t * c i := by
  have h : v.segment w t = ofBasis b fun i => (1 - t) * a i + t * c i :=
    eq_of_level_eq fun s =>
      (level_segment h0 h1 s).trans (level_ofBasis_mix hv hw h0 h1 s).symm
  exact h ▸ adapted_ofBasis b _

/-- The segment satisfies the inequality of Bruhat and Tits. -/
theorem dist_segment_sq_le (h0 : 0 ≤ t) (h1 : t ≤ 1) (z : WeightedFlag K V) :
    dist z (v.segment w t) ^ 2 ≤
      (1 - t) * dist z v ^ 2 + t * dist z w ^ 2 - t * (1 - t) * dist v w ^ 2 :=
  dist_sq_segment_le (exists_common_adapted v w).choose_spec.choose_spec.choose_spec.1
    (exists_common_adapted v w).choose_spec.choose_spec.choose_spec.2 h0 h1 z

/-- The segment runs at constant speed. -/
theorem dist_segment_segment {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist (v.segment w s) (v.segment w t) = |s - t| * dist v w := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  rw [dist_eq_of_adapted (adapted_segment hv hw hs0 hs1) (adapted_segment hv hw h0 h1),
    dist_eq_of_adapted hv hw]
  rw [show ∑ i, ((1 - s) * a i + s * c i - ((1 - t) * a i + t * c i)) ^ 2 =
      (s - t) ^ 2 * ∑ i, (a i - c i) ^ 2 by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The segment starts at the first flag. -/
@[simp]
theorem segment_zero : v.segment w 0 = v := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  exact (adapted_segment hv hw le_rfl zero_le_one).eq (by simpa using hv)

/-- The segment ends at the second flag. -/
@[simp]
theorem segment_one : v.segment w 1 = w := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  exact (adapted_segment hv hw zero_le_one le_rfl).eq (by simpa using hw)

/-- A point that divides the distance of two flags is the corresponding point of the segment. -/
theorem eq_segment (h0 : 0 ≤ t) (h1 : t ≤ 1) {m : WeightedFlag K V}
    (hl : dist v m = t * dist v w) (hr : dist m w = (1 - t) * dist v w) :
    m = v.segment w t := by
  have h := dist_segment_sq_le (v := v) (w := w) h0 h1 m
  rw [dist_comm m v, hl, hr] at h
  have hz : dist m (v.segment w t) ^ 2 ≤ 0 := h.trans (le_of_eq (by ring))
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hz (sq_nonneg _)))

end GarsideBaxter.Orthoscheme.WeightedFlag
