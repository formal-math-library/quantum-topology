/-
Grouping the terms of a summable family of Laurent series, and the degree of the tetrahedron index.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIndex

/-!
# Summable families of Laurent series

A family is summable when in each range of degrees bounded above only finitely many members have
a nonzero coefficient.  Its sum can be computed fibre by fibre.  The tetrahedron index has no
coefficients below degree `max 0 (-3 e - C m)`.
-/

noncomputable section

open HahnSeries Finset

namespace ThreeDIndex

variable {α β : Type*}

/-- A family with finitely many members below each degree is summable. -/
theorem exists_family_of_finite (f : α → LaurentSeries ℤ)
    (h : ∀ D : ℤ, {a | ∃ d ≤ D, (f a).coeff d ≠ 0}.Finite) :
    ∃ s : SummableFamily ℤ ℤ α, ∀ a, s a = f a := by
  refine ⟨⟨f, ?_, fun d => (h d).subset fun a ha => ⟨d, le_rfl, ha⟩⟩, fun _ => rfl⟩
  have hb : BddBelow (⋃ a ∈ {a | ∃ d ≤ (0 : ℤ), (f a).coeff d ≠ 0}, (f a).support) :=
    (h 0).bddBelow_biUnion.2 fun a _ =>
      ⟨(f a).order, fun m hm => order_le_of_coeff_ne_zero hm⟩
  obtain ⟨L, hL⟩ := hb
  refine BddBelow.isWF ⟨min L 0, ?_⟩ |>.isPWO
  rintro d hd
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hd
  rcases le_total d 0 with hd' | hd'
  · exact (min_le_left _ _).trans (hL (Set.mem_biUnion ⟨d, hd', ha⟩ ha))
  · exact (min_le_right _ _).trans hd'

/-- A summable family has finitely many members below each degree. -/
theorem finite_of_family (s : SummableFamily ℤ ℤ α) (D : ℤ) :
    {a | ∃ d ≤ D, (s a).coeff d ≠ 0}.Finite := by
  obtain ⟨L, hL⟩ : ∃ L, L ∈ lowerBounds (⋃ a, (s a).support) := by
    rcases Set.eq_empty_or_nonempty (⋃ a, (s a).support) with h | h
    · exact ⟨0, by simp [h]⟩
    · refine ⟨s.isPWO_iUnion_support.isWF.min h, fun d hd => ?_⟩
      exact Set.IsWF.min_le _ h hd
  refine ((Set.finite_Icc L D).biUnion fun d _ => s.finite_co_support d).subset ?_
  rintro a ⟨d, hd, ha⟩
  exact Set.mem_biUnion (Set.mem_Icc.2 ⟨hL (Set.mem_iUnion.2 ⟨a, ha⟩), hd⟩) ha

/-- The sums over the fibres of a map form a summable family with the same sum. -/
theorem exists_fiberwise (s : SummableFamily ℤ ℤ α) (g : α → β) :
    ∃ t : SummableFamily ℤ ℤ β,
      (∀ b d, (t b).coeff d = ∑ᶠ a ∈ g ⁻¹' {b}, (s a).coeff d) ∧ t.hsum = s.hsum := by
  classical
  let r : β → SummableFamily ℤ ℤ α := fun b =>
    SummableFamily.smulFamily (fun a => if g a = b then (1 : ℤ) else 0) s
  have hr : ∀ b d, (r b).hsum.coeff d = ∑ᶠ a ∈ g ⁻¹' {b}, (s a).coeff d := fun b d => by
    rw [SummableFamily.coeff_hsum, finsum_mem_def]
    refine finsum_congr fun a => ?_
    by_cases ha : g a = b <;> simp [r, ha, SummableFamily.smulFamily]
  obtain ⟨t, ht⟩ := exists_family_of_finite (fun b => (r b).hsum) fun D =>
    ((finite_of_family s D).image g).subset fun b hb => by
      obtain ⟨d, hd, hne⟩ := hb
      rw [hr] at hne
      obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      exact ⟨a, ⟨d, hd, hne⟩, ha⟩
  have ht' : ∀ b d, (t b).coeff d = ∑ᶠ a ∈ g ⁻¹' {b}, (s a).coeff d := fun b d => by
    rw [ht, hr]
  refine ⟨t, ht', ?_⟩
  ext d
  rw [SummableFamily.coeff_hsum, SummableFamily.coeff_hsum]
  simp only [ht']
  set F := (s.finite_co_support d).toFinset with hF
  have hmem : ∀ a, a ∈ F ↔ (s a).coeff d ≠ 0 := fun a => by simp [hF, Function.support]
  have hfib : ∀ b, ∑ᶠ a ∈ g ⁻¹' {b}, (s a).coeff d =
      ∑ a ∈ F with g a = b, (s a).coeff d := fun b =>
    finsum_mem_eq_sum_of_inter_support_eq _ (by
      ext a; simp [hmem, Function.mem_support, and_comm])
  rw [finsum_eq_sum_of_support_subset (s := F.image g), sum_congr rfl fun b _ => hfib b,
    sum_fiberwise_of_maps_to fun a ha => mem_image_of_mem g ha,
    finsum_eq_sum_of_support_subset (s := F)]
  · intro a ha; exact (hmem a).2 ha
  · intro b hb
    obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_finsum_mem_ne_zero hb
    exact mem_coe.2 (mem_image.2 ⟨a, (hmem a).2 hne, ha⟩)

/-- A fibre supported in a finite set gives a finite sum. -/
theorem eq_sum_of_fiber {t : SummableFamily ℤ ℤ β} {s : SummableFamily ℤ ℤ α} {g : α → β}
    (ht : ∀ b d, (t b).coeff d = ∑ᶠ a ∈ g ⁻¹' {b}, (s a).coeff d) (b : β) (F : Finset α)
    (hF : ∀ a ∈ F, g a = b) (hs : ∀ a, g a = b → a ∉ F → s a = 0) :
    t b = ∑ a ∈ F, s a := by
  ext d
  rw [ht, coeff_sum]
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext a
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Function.mem_support,
    mem_coe]
  exact ⟨fun ⟨h, hne⟩ => ⟨by_contra fun hF' => hne (by rw [hs a h hF']; rfl), hne⟩,
    fun ⟨h, hne⟩ => ⟨hF a h, hne⟩⟩

/-- A fibre parametrised by another family gives the sum of that family. -/
theorem eq_hsum_of_fiber {γ : Type*} {t : SummableFamily ℤ ℤ β} {s : SummableFamily ℤ ℤ α}
    {g : α → β} (ht : ∀ b d, (t b).coeff d = ∑ᶠ a ∈ g ⁻¹' {b}, (s a).coeff d) (b : β)
    (u : SummableFamily ℤ ℤ γ) (φ : γ → α) (hφ : Function.Injective φ)
    (hrange : Set.range φ = g ⁻¹' {b}) (hu : ∀ c, s (φ c) = u c) : t b = u.hsum := by
  ext d
  rw [ht, SummableFamily.coeff_hsum, ← hrange, finsum_mem_range hφ]
  simp only [hu]

/-- A bound above which the exponents `lowestExponent e 0 (-m)` lie. -/
def degreeBound (m : ℤ) : ℤ :=
  (|m| + 4) ^ 2

/-- The tetrahedron index starts in degree at least `max 0 (-3 e - degreeBound m)`. -/
theorem coeff_tetrahedronIndex_eq_zero {m e d : ℤ}
    (h : d < max 0 (-3 * e - degreeBound m)) : (tetrahedronIndex m e).coeff d = 0 := by
  have hJ : tetrahedronIndex m e = symmetricIndex e 0 (-m) := by
    simp [symmetricIndex, negVarPow]
  rw [hJ]
  refine coeff_symmetricIndex_eq_zero (lt_of_lt_of_le h (max_le ?_ ?_))
  · set μ := min e (min 0 (-m)) with hμ
    have h0 : μ ≤ 0 := by omega
    have h1 : 0 ≤ e - μ := by omega
    have h2 : 0 ≤ -m - μ := by omega
    have h3 : 0 ≤ 0 - μ := by omega
    rw [lowestExponent, ← hμ]
    nlinarith [mul_nonneg h1 h3, mul_nonneg h3 h2, mul_nonneg h1 h2]
  · set μ := min e (min 0 (-m)) with hμ
    have h0 : μ ≤ 0 := by omega
    have h1 : 0 ≤ e - μ := by omega
    have h2 : 0 ≤ -m - μ := by omega
    have h3 : 0 ≤ 0 - μ := by omega
    have hm : 0 ≤ |m| := abs_nonneg m
    rw [lowestExponent, ← hμ, degreeBound]
    rcases le_or_gt e (min 0 (-m)) with hc | hc
    · have : μ = e := by omega
      rw [this]
      nlinarith [sq_nonneg (2 * e + m + 2), abs_le.1 (le_refl |m|), sq_abs m]
    · have : -3 * e ≤ 3 * |m| := by
        have := le_abs_self m
        have := neg_abs_le m
        omega
      nlinarith [mul_nonneg h1 h3, mul_nonneg h3 h2, mul_nonneg h1 h2]

/-- Multiplying a family that is bounded below by a shifted index and `q ^ z` or `q ^ (z / 2)`
gives a summable family. -/
theorem exists_family_mul_tetrahedronIndex (f : ℤ → LaurentSeries ℤ) (L : ℤ)
    (hf : ∀ z d, d < L → (f z).coeff d = 0) (M c k p : ℤ) (hp : p = 1 ∨ p = 2) :
    ∃ s : SummableFamily ℤ ℤ ℤ,
      ∀ z, s z = varPow (p * z + k) * (f z * tetrahedronIndex M (z + c)) := by
  refine exists_family_of_finite _ fun D => ?_
  obtain ⟨B, hB⟩ : ∃ B, B = |D| + |k| + |L| + degreeBound M + 3 * |c| := ⟨_, rfl⟩
  refine (Set.finite_Icc (-B) B).subset ?_
  rintro z ⟨d, hd, hne⟩
  rw [coeff_varPow_mul] at hne
  by_contra hz
  refine hne (coeff_mul_eq_zero (hf z) (fun d' hd' => coeff_tetrahedronIndex_eq_zero hd') ?_)
  have := le_abs_self D
  have := le_abs_self k
  have := neg_abs_le k
  have := le_abs_self L
  have := neg_abs_le L
  have := le_abs_self c
  have := neg_abs_le c
  have : 0 ≤ degreeBound M := sq_nonneg _
  rw [Set.mem_Icc, not_and_or] at hz
  rcases hp with rfl | rfl <;> omega

end ThreeDIndex

end
