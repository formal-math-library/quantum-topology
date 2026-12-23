/-
Root data with odd roots of both kinds: an isotropic odd root as a sum of an even root and an
odd root of non-zero length.
-/
import Canon.Lemmas.LieSuper.Kac.RootComponentForm

/-!
# Root data with odd roots of both kinds: the first steps

In a root datum of a Lie superalgebra with odd roots of length zero and of non-zero length, some
odd root of length zero is the sum `ε + d` of an even root `ε` and an odd root `d` of non-zero
length, orthogonal to each other and of opposite lengths, and `ε` and `2 d` lie in different
components of the even roots.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V)

omit [CharZero K] in
/-- The Cartan number with respect to an even root vanishes only for orthogonal vectors. -/
theorem form_eq_zero_of_cartan_eq_zero [NeZero (2 : K)] {v e : V} (he : e ∈ D.even)
    (h : D.cartan v e = 0) : D.form v e = 0 := by
  rw [cartan, div_eq_zero_iff] at h
  rcases h with h | h
  · exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · exact absurd h (D.form_self_ne_zero e he)

/-- For an even root `e` and an odd root `b` with `2 (b, e) = n (e, e)`, the vector `b - n e` is
an odd root. -/
theorem sub_zsmul_mem_odd {e b : V} (he : e ∈ D.even) (hb : b ∈ D.odd) {n : ℤ}
    (hn : 2 * D.form b e = n * D.form e e) : b - n • e ∈ D.odd := by
  obtain ⟨m, hm, hmem⟩ := D.exists_int_odd he hb
  have hmn : m = n := D.int_eq_of_mul_form_eq he (by rw [← hm, hn])
  rwa [hmn] at hmem

/-- If there are odd roots of length zero and of non-zero length, then some odd root of length
zero is not orthogonal to some odd root of non-zero length. -/
theorem exists_form_ne_zero_of_mixed (h0 : ∃ a ∈ D.odd, D.form a a = 0)
    (h1 : ∃ a ∈ D.odd, D.form a a ≠ 0) :
    ∃ a ∈ D.odd, ∃ c ∈ D.odd, D.form a a = 0 ∧ D.form c c ≠ 0 ∧ D.form a c ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a₀, ha₀, ha₀a₀⟩ := h0
  obtain ⟨c₀, hc₀, hc₀c₀⟩ := h1
  let S : Set V := {v | (v ∈ D.odd ∧ D.form v v ≠ 0) ∨
    (v ∈ D.even ∧ ∃ c ∈ D.odd, D.form c c ≠ 0 ∧ D.form v c ≠ 0)}
  have horth : ∀ u ∈ S, u ∈ D.even ∪ D.odd → ∀ r ∉ S, r ∈ D.even ∪ D.odd →
      D.form u r = 0 := by
    intro u hu _ r hrS hr
    have hR1 : ∀ c ∈ D.odd, D.form c c ≠ 0 → D.form r c = 0 := by
      intro c hc hcc
      rcases hr with hr | hr
      · by_contra hne
        exact hrS (Or.inr ⟨hr, c, hc, hcc, hne⟩)
      · have hrr : D.form r r = 0 := by
          by_contra hne
          exact hrS (Or.inl ⟨hr, hne⟩)
        exact hcon r hr c hc hrr hcc
    rcases hu with ⟨hu, huu⟩ | ⟨hu, c, hc, hcc, huc⟩
    · rw [D.form_symm]
      exact hR1 u hu huu
    · by_contra hne
      have hu0 := D.form_self_ne_zero u hu
      rcases hr with hr | hr
      · have hc' := D.reflect_mem_odd hu hc
        have hc'c' : D.form (D.reflect u c) (D.reflect u c) ≠ 0 := by
          rwa [D.form_reflect_reflect hu0]
        have h2 := hR1 _ hc' hc'c'
        rw [reflect_apply, map_sub, map_smul, hR1 c hc hcc, zero_sub, smul_eq_mul, neg_eq_zero,
          mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · exact huc (by rw [D.form_symm]; exact D.form_eq_zero_of_cartan_eq_zero hu h2)
        · exact hne (by rw [D.form_symm]; exact h2)
      · have hrr : D.form r r = 0 := by
          by_contra hne'
          exact hrS (Or.inl ⟨hr, hne'⟩)
        have hr' := D.reflect_mem_odd hu hr
        have hr'r' : D.form (D.reflect u r) (D.reflect u r) = 0 := by
          rwa [D.form_reflect_reflect hu0]
        have h2 := hcon _ hr' c hc hr'r' hcc
        rw [reflect_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
          hR1 c hc hcc, zero_sub, smul_eq_mul, neg_eq_zero, mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · exact hne (by rw [D.form_symm]; exact D.form_eq_zero_of_cartan_eq_zero hu h2)
        · exact huc h2
  rcases D.mem_of_orthogonal S horth c₀ (Or.inl ⟨hc₀, hc₀c₀⟩) (Or.inr hc₀) a₀ (Or.inr ha₀)
    with ⟨-, h⟩ | ⟨h, -⟩
  · exact h ha₀a₀
  · exact D.notMem_odd a₀ h ha₀

/-- If an odd root of length zero is not orthogonal to an odd root of non-zero length, then
there are an even root `ε` and an odd root `d` of non-zero length, orthogonal to each other,
with `(ε, ε) = -(d, d)` and `ε + d` an odd root. -/
theorem exists_even_add_odd {a c : V} (ha : a ∈ D.odd) (haa : D.form a a = 0) (hc : c ∈ D.odd)
    (hcc : D.form c c ≠ 0) (hac : D.form a c ≠ 0) :
    ∃ ε ∈ D.even, ∃ d ∈ D.odd, ε + d ∈ D.odd ∧ D.form d d ≠ 0 ∧ D.form ε d = 0 ∧
      D.form ε ε = -D.form d d := by
  have hE : (2 : K) • c ∈ D.even := D.two_smul_mem_even c hc hcc
  obtain ⟨n, hn, hn1, hn2⟩ := D.exists_int_isotropic ha haa hE
  have hn' : D.form a c = n * D.form c c := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hn
    linear_combination hn / 4
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at hn'
    exact hac hn'
  have key : ∀ (s : K) (si : ℤ), (si : K) = s → si = 1 ∨ si = -1 → c + s • a ∈ D.even →
      s • a ∈ D.odd → ∃ ε ∈ D.even, ∃ d ∈ D.odd, ε + d ∈ D.odd ∧ D.form d d ≠ 0 ∧
        D.form ε d = 0 ∧ D.form ε ε = -D.form d d := by
    intro s si hsi hs hg hsa
    obtain ⟨m, hm, -⟩ := D.exists_int_odd hg hc
    have h1 : D.form c (c + s • a) = ((1 + si * n : ℤ) : K) * D.form c c := by
      simp only [map_add, map_smul, smul_eq_mul, D.form_symm c a, hn', ← hsi]
      push_cast
      ring
    have h2 : D.form (c + s • a) (c + s • a) = ((1 + 2 * si * n : ℤ) : K) * D.form c c := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        D.form_symm c a, hn', haa, ← hsi]
      push_cast
      ring
    rw [h1, h2] at hm
    have h3 : (2 * (1 + si * n) : ℤ) = m * (1 + 2 * si * n) := by
      have : ((2 * (1 + si * n) : ℤ) : K) * D.form c c =
          ((m * (1 + 2 * si * n) : ℤ) : K) * D.form c c := by
        push_cast
        push_cast at hm
        linear_combination hm
      exact Int.cast_injective (mul_right_cancel₀ hcc this)
    have h4 : si * n = -1 := by
      rcases hs with rfl | rfl <;> interval_cases n <;> norm_num at h3 ⊢ <;> omega
    refine ⟨c + s • a, hg, -c, D.neg_mem_odd c hc, ?_, ?_, ?_, ?_⟩
    · rwa [add_neg_cancel_comm]
    · simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hcc
    · rw [map_neg, D.form_symm, h1, h4]
      simp
    · rw [h2, mul_assoc, h4]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      push_cast
      ring
  rcases D.isotropic_odd a ha haa c hc hac with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact key 1 1 (by simp) (Or.inl rfl) (by rwa [one_smul]) (by rwa [one_smul])
  · exact key (-1) (-1) (by simp) (Or.inr rfl) (by rwa [neg_one_smul, ← sub_eq_add_neg])
      (by rw [neg_one_smul]; exact D.neg_mem_odd a ha)

/-- An even root `ε` and an odd root `d` of non-zero length, orthogonal with opposite lengths
and with `ε + d` an odd root: `ε` is not in the component of `2 d`. -/
theorem notMem_component_two_smul {ε d : V} (hd : d ∈ D.odd) (hεd : ε + d ∈ D.odd)
    (hdd : D.form d d ≠ 0) (hεd0 : D.form ε d = 0) (hεε : D.form ε ε = -D.form d d) :
    ε ∉ D.component ((2 : K) • d) := by
  intro hmem
  have hE : (2 : K) • d ∈ D.even := D.two_smul_mem_even d hd hdd
  have hspan : ε + d ∈ Submodule.span K (D.component ((2 : K) • d)) := by
    refine Submodule.add_mem _ (Submodule.subset_span hmem) ?_
    have := Submodule.smul_mem _ (2⁻¹ : K) (Submodule.subset_span (D.self_mem_component hE))
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this
  refine D.form_self_ne_zero_of_integral hE hspan
    (fun g hg => D.exists_int_cartan_odd hg.1 hεd) (D.ne_zero_of_mem_odd hεd) ?_
  simp [hεd0, D.form_symm d ε, hεε]

end SuperRootDatum

end LieSuperalgebraB
