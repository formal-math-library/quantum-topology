import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic

/-!
# Admissibility of the windings

A periodic domain of a winding has, at the tips of the two last levels in a direction, the
opposite multiples of the exponent in this direction.  So one without negative coefficients has no
exponent and vanishes, also when the base point is moved to a tip of a smaller level.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isAdmissible`: at
  the base point.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isAdmissible_tipPoint`:
  at the tips. -/

open scoped Manifold ContDiff Topology

open Set Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- The multiplicity of a periodic domain of a winding at a tip. -/
theorem apply_tipPoint (hw : F.IsWinding n h) {f : X → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    {i : Fin k} (hi : i ∈ A) {l : ℤ} (hl : |l| ≤ |n|) :
    f (F.tipPoint n l i) = -(l * F.exponent f i) := by
  have := F.isOfType.compactSpace
  obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A i hi
  obtain ⟨x, y, -, -, hy, -⟩ := exists_null_jumps F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw.isAttachingFamily A)
    (isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family A)) hf
  exact hρ.apply_tipPoint_of_isPeriodicDomain (hw.isAttachingFamily A).isCurveFamily hf
    (hy (F.idx i)) hl

/-- A periodic domain that, moved by a constant, has no negative value has no exponent in the
direction of a last level above the constant. -/
theorem exponent_eq_zero (hw : F.IsWinding n h) {f : X → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    {i : Fin k} (hi : i ∈ A) {l : ℤ} (hl : |l| < |n|)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h),
      0 ≤ f p + l * F.exponent f i) : F.exponent f i = 0 := by
  have h₁ := hpos _ (hw.tipPoint_notMem A i n le_rfl (Or.inl hi))
  have h₂ := hpos _ (hw.tipPoint_notMem A i (-n) (abs_neg n).le (Or.inl hi))
  rw [hw.apply_tipPoint hf hi le_rfl] at h₁
  rw [hw.apply_tipPoint hf hi (abs_neg n).le] at h₂
  rcases le_or_gt 0 n with hn | hn
  · rw [abs_of_nonneg hn, abs_lt] at hl
    rcases lt_trichotomy (F.exponent f i) 0 with he | he | he
    · nlinarith
    · exact he
    · nlinarith
  · rw [abs_of_neg hn, abs_lt] at hl
    rcases lt_trichotomy (F.exponent f i) 0 with he | he | he
    · nlinarith
    · exact he
    · nlinarith

/-- A periodic domain of a winding without negative values vanishes. -/
theorem eq_zero_of_nonneg (hw : F.IsWinding n h) (hn : n ≠ 0) {f : X → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), 0 ≤ f p) :
    ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), f p = 0 := by
  obtain ⟨P, x, y, -, -, hspan, -⟩ := hw.exists_periodicBasis A
  intro p hp
  rw [hspan f hf p hp, Finset.sum_eq_zero fun b hb => by
    rw [hw.exponent_eq_zero hf hb (l := 0) (by simpa using hn) (by simpa using hpos), zero_mul]]

/-- **The windings are admissible at the base point.** -/
theorem isAdmissible (hw : F.IsWinding n h) (hd : 0 < d) (hn : n ≠ 0) (A : Finset (Fin k)) :
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).IsAdmissible := by
  intro f hf hpos q hq
  refine hw.eq_zero_of_nonneg hn ⟨hf.1, fun w hw' => hf.2.1 w ?_, hf.2.2⟩
    (fun p hp => hpos p ⟨mem_univ _, hp⟩) q hq.2
  exact ⟨⟨0, Nat.one_pos⟩, (mem_singleton_iff.1 hw').symm⟩

/-- **The windings are admissible at the tips** of the levels below the last. -/
theorem isAdmissible_tipPoint (hw : F.IsWinding n h) (hd : 0 < d) (A : Finset (Fin k))
    {i : Fin k} (hi : i ∈ A) {l : ℤ} (hl : |l| < |n|) :
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) (F.tipPoint n l i)
      (hw.tipPoint_notMem A i l hl.le (Or.inl hi))).IsAdmissible := by
  intro f' hf hpos q hq
  set f : X → ℤ := fun p => f' p - f' F.z with hfdef
  have hf0 : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f :=
    ⟨fun u hu v hv => by simp only [hfdef]; rw [show f' v = f' u from hf.1 u hu v hv],
      fun u hu => by simp only [hfdef, mem_singleton_iff.1 hu]; exact sub_self _,
      fun u hu c hc r hr => by
        have h₁ := hf.2.2 u hu c hc r hr
        rw [sum_neg_one_pow_mul_quarter fun j => f (r j)]
        rw [sum_neg_one_pow_mul_quarter fun j => f' (r j)] at h₁
        simp only [hfdef]
        linarith⟩
  have hc : f' F.z = l * F.exponent f i := by
    have h₀ : f' (F.tipPoint n l i) = 0 := hf.2.1 _ ⟨⟨0, Nat.one_pos⟩, rfl⟩
    have h₁ := hw.apply_tipPoint hf0 hi hl.le
    simp only [hfdef] at h₁ ⊢
    linarith
  have he : F.exponent f i = 0 := hw.exponent_eq_zero hf0 hi hl fun p hp => by
    rw [← hc]
    simpa [hfdef] using hpos p ⟨mem_univ _, hp⟩
  rw [he, mul_zero] at hc
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd hl (by simp)
  have := hw.eq_zero_of_nonneg hn hf0
    (fun p hp => by simpa [hfdef, hc] using hpos p ⟨mem_univ _, hp⟩) q hq.2
  simpa [hfdef, hc] using this

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding

end
