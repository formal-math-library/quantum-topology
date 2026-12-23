/-
Weak admissibility of the diagrams of the windings.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Admissibility of the windings

A periodic domain of a winding has, at the tips of the two last levels in a direction, the
opposite multiples of the exponent in this direction.  So one without negative coefficients has no
exponent and vanishes, also when the base point is moved to a tip of a smaller level or any point
where the periodic domains have small combinations of their exponents.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isAdmissible`: at the base point.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isAdmissible_at`: at other points.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isAdmissible_tipPoint`: at the tips.
-/

open scoped Manifold ContDiff Topology
open Set Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- Numbers vanish if `|n|` times the size of each is at most a combination of them by coefficients
of total size less than `|n|`. -/
theorem eq_zero_of_abs_mul_le {ι : Type*} {A : Finset ι} {e u : ι → ℤ} {n : ℤ}
    (hu : ∑ b ∈ A, |u b| < |n|) (h : ∀ i ∈ A, |n| * |e i| ≤ -∑ b ∈ A, e b * u b) :
    ∀ i ∈ A, e i = 0 := fun i hi => by
  obtain ⟨m, hm, hmax⟩ := A.exists_max_image (fun b => |e b|) ⟨i, hi⟩
  have h₁ : -∑ b ∈ A, e b * u b ≤ (∑ b ∈ A, |u b|) * |e m| := by
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => (neg_le_abs _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmax b hb) (abs_nonneg _)
  have h₂ : |e m| = 0 := by
    by_contra h₂
    exact (mul_lt_mul_of_pos_right hu ((abs_nonneg _).lt_of_ne' h₂)).not_ge ((h m hm).trans h₁)
  exact abs_eq_zero.1 (le_antisymm (h₂ ▸ hmax i hi) (abs_nonneg _))

namespace WindFrame.IsWinding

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

/-- A periodic domain that has no negative value after taking away a small combination of its
exponents has no exponents. -/
theorem exponent_eq_zero (hw : F.IsWinding n h) {f : X → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    {u : Fin k → ℤ} (hu : ∑ b ∈ A, |u b| < |n|)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h),
      0 ≤ f p - ∑ b ∈ A, F.exponent f b * u b) : ∀ i ∈ A, F.exponent f i = 0 :=
  eq_zero_of_abs_mul_le hu fun i hi => by
    have h₁ := hpos _ (hw.tipPoint_notMem A i n le_rfl (Or.inl hi))
    have h₂ := hpos _ (hw.tipPoint_notMem A i (-n) (abs_neg n).le (Or.inl hi))
    rw [hw.apply_tipPoint hf hi le_rfl] at h₁
    rw [hw.apply_tipPoint hf hi (abs_neg n).le] at h₂
    rw [← abs_mul, abs_le']
    constructor <;> linarith

/-- A periodic domain of a winding without negative values vanishes. -/
theorem eq_zero_of_nonneg (hw : F.IsWinding n h) (hn : n ≠ 0) {f : X → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), 0 ≤ f p) :
    ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), f p = 0 := by
  obtain ⟨P, x, y, -, -, hspan, -⟩ := hw.exists_periodicBasis A
  intro p hp
  rw [hspan f hf p hp, Finset.sum_eq_zero fun b hb => by
    rw [hw.exponent_eq_zero hf (u := 0) (by simpa using hn) (by simpa using hpos) b hb, zero_mul]]

/-- **The windings are admissible at the base point.** -/
theorem isAdmissible (hw : F.IsWinding n h) (hd : 0 < d) (hn : n ≠ 0) (A : Finset (Fin k)) :
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).IsAdmissible := by
  intro f hf hpos q hq
  refine hw.eq_zero_of_nonneg hn ⟨hf.1, fun w hw' => hf.2.1 w ?_, hf.2.2⟩
    (fun p hp => hpos p ⟨mem_univ _, hp⟩) q hq.2
  exact ⟨⟨0, Nat.one_pos⟩, (mem_singleton_iff.1 hw').symm⟩

/-- **The windings are admissible at all points** where the periodic domains have small combinations
of their exponents. -/
theorem isAdmissible_at (hw : F.IsWinding n h) (hd : 0 < d) (A : Finset (Fin k)) {v : X}
    (hv : v ∉ circleSet F.lower ∪ circleSet (F.family A n h)) {u : Fin k → ℤ}
    (hu : ∀ f : X → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z}
      f → f v = ∑ b ∈ A, F.exponent f b * u b) (hun : ∑ b ∈ A, |u b| < |n|) :
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) v hv).IsAdmissible := by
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
  have hc : f' F.z = -∑ b ∈ A, F.exponent f b * u b := by
    have h₀ : f' v = 0 := hf.2.1 _ ⟨⟨0, Nat.one_pos⟩, rfl⟩
    have h₁ := hu f hf0
    simp only [hfdef] at h₁ ⊢
    linarith
  have he := hw.exponent_eq_zero hf0 hun fun p hp => by
    rw [sub_eq_add_neg, ← hc]
    simpa [hfdef] using hpos p ⟨mem_univ _, hp⟩
  rw [Finset.sum_eq_zero fun b hb => by rw [he b hb, zero_mul], neg_zero] at hc
  have hn : n ≠ 0 := abs_pos.1 ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans_lt hun)
  have := hw.eq_zero_of_nonneg hn hf0
    (fun p hp => by simpa [hfdef, hc] using hpos p ⟨mem_univ _, hp⟩) q hq.2
  simpa [hfdef, hc] using this

/-- **The windings are admissible at the tips** of the levels below the last. -/
theorem isAdmissible_tipPoint (hw : F.IsWinding n h) (hd : 0 < d) (A : Finset (Fin k))
    {i : Fin k} (hi : i ∈ A) {l : ℤ} (hl : |l| < |n|) :
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) (F.tipPoint n l i)
      (hw.tipPoint_notMem A i l hl.le (Or.inl hi))).IsAdmissible := by
  classical
  refine hw.isAdmissible_at hd A _ (u := Pi.single i (-l)) (fun f hf => ?_) ?_
  · rw [hw.apply_tipPoint hf hi hl.le, Finset.sum_eq_single i (fun b _ hb => by
      rw [Pi.single_eq_of_ne hb, mul_zero]) fun h => absurd hi h, Pi.single_eq_same]
    ring
  · rwa [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, abs_zero])
      fun h => absurd hi h, Pi.single_eq_same, abs_neg]

end WindFrame.IsWinding

end FloerTheory.TorsionNonvanishing

end
