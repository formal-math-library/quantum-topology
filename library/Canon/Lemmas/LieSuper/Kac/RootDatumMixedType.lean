/-
Root data with odd roots of both kinds: the shapes `osp(2m + 1 | 2n)` and `G(3)`.
-/
import Canon.Lemmas.LieSuper.Kac.RootSmallOrbit
import Canon.Lemmas.LieSuper.Kac.SmallOrbitRoot
import Canon.Lemmas.LieSuper.Kac.RootDatumFrameC
import Canon.Lemmas.LieSuper.Kac.RootDatumHexagon
import Canon.Lemmas.LieSuper.Kac.RootDatumMixedFrame
import Canon.Lemmas.LieSuper.Kac.RootDatumMixedSplit

/-!
# Root data with odd roots of both kinds

A root datum of a Lie superalgebra that has an odd root of length zero and an odd root of
non-zero length is the root datum of `osp(2m + 1 | 2n)` with `m, n ≥ 1` or that of `G(3)`:
`LieSuperalgebraB.SuperRootDatum.exists_isTypeB_or_isTypeG`.

Some odd root of length zero is a sum `ε + d` of an even root `ε` and an odd root `d` of
non-zero length, and `ε` and `2 d` lie in different components of the even roots.  The component
of `2 d` is a frame of type `C` on the orbit of `d`; the orbit of `ε` in its component is small
and consists of roots, so this component is a frame of type `B` or the hexagon; the two frames
and the odd root `ε + d` determine all the roots.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V)

/-- **Root data with odd roots of both kinds.** A root datum of a Lie superalgebra that has an
odd root of length zero and an odd root of non-zero length is that of `osp(2m + 1 | 2n)` with
`m, n ≥ 1`, or that of `G(3)`. -/
theorem exists_isTypeB_or_isTypeG (h0 : ∃ a ∈ D.odd, D.form a a = 0)
    (h1 : ∃ a ∈ D.odd, D.form a a ≠ 0) :
    (∃ m n ε δ c, 0 < m ∧ 0 < n ∧ D.IsTypeB m n ε δ c) ∨ ∃ d x y a, D.IsTypeG d x y a := by
  obtain ⟨a, ha, c, hc, haa, hcc, hac⟩ := D.exists_form_ne_zero_of_mixed h0 h1
  obtain ⟨ε, hε, d, hd, hεd, hdd, hεd0, hεε⟩ := D.exists_even_add_odd ha haa hc hcc hac
  have hE : (2 : K) • d ∈ D.even := D.two_smul_mem_even d hd hdd
  have hεE : ε ∉ D.component ((2 : K) • d) :=
    D.notMem_component_two_smul hd hεd hdd hεd0 hεε
  have hEε : (2 : K) • d ∉ D.component ε := D.notMem_component_symm hε hεE
  have hiso : D.form (ε + d) (ε + d) = 0 := by
    simp [hεd0, D.form_symm d ε, hεε]
  have hproj : D.proj ε (ε + d) = ε := by
    have h2 : D.proj ε ((2 : K) • d) = 0 := D.proj_eq_zero_of_notMem_component hE hEε
    rw [map_smul, smul_eq_zero, or_iff_right two_ne_zero] at h2
    rw [map_add, D.proj_apply_of_mem_span hε (Submodule.subset_span (D.self_mem_component hε)),
      h2, add_zero]
  have hroot := D.isRootSet_componentFinset hε
  have hsmall := D.isSmallOrbit_projOrbit hε hεd hiso
    (by rw [hproj]; exact D.ne_zero_of_mem_even hε)
  have hεX : ε ∈ D.projOrbit ε (ε + d) :=
    (D.mem_projOrbit_iff hε hεd).2 (by rw [hproj]; exact D.self_mem_orbit _ _)
  have hεΦ : ε ∈ D.componentFinset ε := D.mem_componentFinset.2 (D.self_mem_component hε)
  -- the members of the orbit of `ε` are even roots of the component of `ε`, of the length of `ε`
  have hXlen : ∀ v ∈ D.projOrbit ε (ε + d), D.form v v = D.form ε ε := by
    intro v hv
    have hv' := (D.mem_projOrbit_iff hε hεd).1 hv
    rw [hproj] at hv'
    exact D.form_self_of_mem_orbit (D.component_subset ε) hv'
  -- the members of the component of `ε` are orthogonal to `d`
  have hΦd : ∀ v ∈ D.component ε, D.form d v = 0 := by
    intro v hv
    have h2 := D.form_eq_zero_of_notMem_component hv hE hEε
    rw [map_smul, smul_eq_zero, or_iff_right two_ne_zero] at h2
    rw [D.form_symm, h2]
  rcases hsmall.isFrameShapeB_or_isHexagonShape hroot hεX hεΦ with hB | hG
  · left
    obtain ⟨m, x, a', ⟨ha', hxx, hxorth, hX⟩, hΦ⟩ := hB
    obtain ⟨i₀, hi₀⟩ := (hX ε).1 hεX
    have hxX : ∀ i, x i ∈ D.projOrbit ε (ε + d) := fun i => (hX _).2 ⟨i, Or.inl rfl⟩
    have hxΦ : ∀ i, x i ∈ D.component ε := fun i =>
      D.mem_componentFinset.1 ((hΦ _).2 (Or.inr ⟨i, Or.inl rfl⟩))
    have ha'ε : a' = D.form ε ε := by rw [← hxx i₀, hXlen _ (hxX i₀)]
    have hda' : D.form d d = -a' := by rw [ha'ε, hεε, neg_neg]
    have hxeven : ∀ i, x i ∈ D.even := fun i => (hxΦ i).1
    -- the odd root `x i₀ + d`
    have hodd : x i₀ + d ∈ D.odd := by
      rcases hi₀ with h | h
      · rwa [← h]
      · rw [h] at hεd
        have := D.sub_zsmul_mem_odd (hxeven i₀) hεd (n := -2) (by
          simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hxx,
            hΦd _ (hxΦ i₀)]
          push_cast
          ring)
        convert this using 1
        rw [neg_smul, two_smul]
        abel
    obtain ⟨n, δ, j₀, hδj₀, hδδ, hδodd, hδΦ⟩ := D.exists_frameC_of_form_ne_zero hd hdd
    have hδ2 : ∀ j, (2 : K) • δ j ∈ D.component ((2 : K) • d) := fun j =>
      (hδΦ _).2 (Or.inr ⟨j, 1, Or.inl rfl, by rw [mul_one]⟩)
    refine ⟨m, n, x, δ, a', Fin.pos i₀, Fin.pos j₀, D.isTypeB_of_frames x δ a' ha' ?_ ?_ ?_
      hxeven ?_ ?_ hδodd ?_ ?_ i₀ j₀ (by rwa [hδj₀])⟩
    · intro i k
      rcases eq_or_ne i k with rfl | hik
      · rw [if_pos rfl, hxx]
      · rw [if_neg hik, hxorth i k hik]
    · intro j l
      rw [hδδ, hda']
    · intro i j
      have h2 := D.form_eq_zero_of_notMem_component (hxΦ i) (D.component_subset _ (hδ2 j))
        (D.notMem_component_of_mem_component hE hEε (hδ2 j))
      rwa [map_smul, smul_eq_zero, or_iff_right two_ne_zero] at h2
    · intro i k hik s t hs ht
      refine D.component_subset ε (D.mem_componentFinset.1 ((hΦ _).2 (Or.inl ?_)))
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact ⟨i, k, hik, Or.inl (by rw [one_smul, one_smul])⟩
      · exact ⟨i, k, hik, Or.inr (Or.inl (by rw [one_smul, neg_one_smul, sub_eq_add_neg]))⟩
      · exact ⟨k, i, hik.symm, Or.inr (Or.inl (by
          rw [one_smul, neg_one_smul, sub_eq_add_neg, add_comm]))⟩
      · exact ⟨i, k, hik, Or.inr (Or.inr (by rw [neg_one_smul, neg_one_smul, neg_add]))⟩
    · rintro v hv ⟨i, hi⟩
      have hvΦ : v ∈ D.componentFinset ε := D.mem_componentFinset.2
        (D.mem_component_of_form_ne_zero (hxΦ i) hv (by rwa [D.form_symm]))
      rcases (hΦ v).1 hvΦ with ⟨p, q, hpq, h | h | h⟩ | ⟨p, h | h⟩
      · exact Or.inl ⟨p, q, 1, 1, hpq, Or.inl rfl, Or.inl rfl, by rw [h, one_smul, one_smul]⟩
      · exact Or.inl ⟨p, q, 1, -1, hpq, Or.inl rfl, Or.inr rfl, by
          rw [h, one_smul, neg_one_smul, sub_eq_add_neg]⟩
      · exact Or.inl ⟨p, q, -1, -1, hpq, Or.inr rfl, Or.inr rfl, by
          rw [h, neg_one_smul, neg_one_smul, neg_add]⟩
      · exact Or.inr ⟨p, 1, Or.inl rfl, by rw [h, one_smul]⟩
      · exact Or.inr ⟨p, -1, Or.inr rfl, by rw [h, neg_one_smul]⟩
    · intro j l hjl s t hs ht
      exact D.component_subset _ ((hδΦ _).2 (Or.inl ⟨j, l, s, t, hjl, hs, ht, rfl⟩))
    · rintro v hv ⟨j, hj⟩
      exact (hδΦ v).1 (D.mem_component_of_form_ne_zero (hδ2 j) hv (by
        rw [D.form_symm, map_smul, smul_eq_mul]
        exact mul_ne_zero two_ne_zero hj))
  · right
    obtain ⟨x, y, a', ha', hxx, hyy, hxy, hX, hΦ⟩ := hG
    have hxX : x ∈ D.projOrbit ε (ε + d) := (hX x).2 (Or.inl rfl)
    have hyX : y ∈ D.projOrbit ε (ε + d) := (hX y).2 (Or.inr (Or.inr (Or.inl rfl)))
    have hxΦ : x ∈ D.component ε := D.mem_componentFinset.1 ((hΦ x).2 (Or.inl hxX))
    have hyΦ : y ∈ D.component ε := D.mem_componentFinset.1 ((hΦ y).2 (Or.inl hyX))
    have ha'ε : a' = D.form ε ε := by rw [← hxx, hXlen _ hxX]
    have hlist : ∀ v, v ∈ D.componentFinset ε ↔ (v = x ∨ v = -x ∨ v = y ∨ v = -y ∨
        v = x - y ∨ v = -(x - y) ∨ v = x + y ∨ v = -(x + y) ∨ v = 2 • x - y ∨
        v = -(2 • x - y) ∨ v = 2 • y - x ∨ v = -(2 • y - x)) := by
      intro v
      rw [hΦ v, hX v]
      simp only [or_assoc]
    refine ⟨d, x, y, a', D.isTypeG_of_hexagon ha' hxx hyy hxy
      (fun v hv => D.component_subset ε (D.mem_componentFinset.1 ((hlist v).2 hv))) ?_
      ((hX ε).1 hεX) hd (by rw [ha'ε, hεε, neg_neg]) (hΦd x hxΦ) (hΦd y hyΦ) hεd⟩
    rintro v hv (h | h)
    · exact (hlist v).1 (D.mem_componentFinset.2
        (D.mem_component_of_form_ne_zero hxΦ hv (by rwa [D.form_symm])))
    · exact (hlist v).1 (D.mem_componentFinset.2
        (D.mem_component_of_form_ne_zero hyΦ hv (by rwa [D.form_symm])))

end SuperRootDatum

end LieSuperalgebraB
