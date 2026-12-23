/-
The common points of two closed curves of the torus.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Product
import Canon.Lemmas.FurtherNotions.LoopClass.LocalShape
import Canon.Lemmas.FurtherNotions.TorusBracket.Simple
import Canon.Lemmas.Surface.CrossingSides

/-!
# The common points of two closed curves of the torus

* `FurtherNotions.TorusBracket.even_ncard_inter`: a simple closed curve of class `(p, q)` and a closed
  curve of class `(r, s)` that cross transversally have at least `|p s - q r|` common points, and
  their number has the parity of `p s - q r`.
-/

open Set Topology MarkedSurface FurtherNotions.LoopClass
open scoped Real

namespace FurtherNotions.TorusBracket

/-- A continuous function that grows by the integer `n` takes at least `|n|` integral values. -/
theorem natAbs_le_ncard {h : ℝ → ℝ} (hc : Continuous h) {a b : ℝ} {n : ℤ} (hab : a ≤ b)
    (hn : h b = h a + n) (ha : ∀ k : ℤ, h a ≠ k)
    (hfin : {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k}.Finite) :
    n.natAbs ≤ {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k}.ncard := by
  set m : ℤ := ⌊h a⌋
  have h1 : (m : ℝ) < h a := lt_of_le_of_ne (Int.floor_le _) (ha m).symm
  have h2 : h a < m + 1 := Int.lt_floor_add_one _
  have hsub : (fun k : ℤ => (k : ℝ)) '' Ioc (min m (m + n)) (max m (m + n)) ⊆
      h '' {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k} := by
    rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩
    have hk : (k : ℝ) ∈ uIcc (h a) (h b) := by
      rw [hn]
      rcases le_total 0 n with h0 | h0
      · rw [min_eq_left (by omega)] at hk1
        rw [max_eq_right (by omega)] at hk2
        have h3 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk1
        have h4 : (k : ℝ) ≤ m + n := by exact_mod_cast hk2
        exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · rw [min_eq_right (by omega)] at hk1
        rw [max_eq_left (by omega)] at hk2
        have h3 : (m : ℝ) + n + 1 ≤ k := by exact_mod_cast hk1
        have h4 : (k : ℝ) ≤ m := by exact_mod_cast hk2
        exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    obtain ⟨t, ht, htk⟩ := intermediate_value_uIcc hc.continuousOn hk
    rw [uIcc_of_le hab] at ht
    exact ⟨t, ⟨ht, k, htk⟩, htk⟩
  calc n.natAbs = (Ioc (min m (m + n)) (max m (m + n))).ncard := by
        rw [← Finset.coe_Ioc, ncard_coe_finset, Int.card_Ioc]
        omega
    _ = ((fun k : ℤ => (k : ℝ)) '' Ioc (min m (m + n)) (max m (m + n))).ncard :=
        (ncard_image_of_injective _ Int.cast_injective).symm
    _ ≤ (h '' {t | t ∈ Icc a b ∧ ∃ k : ℤ, h t = k}).ncard := ncard_le_ncard hsub (hfin.image h)
    _ ≤ _ := ncard_image_le hfin

/-- **The common points of two closed curves of the torus.** A simple closed curve of class `a` and
a closed curve of class `b` that meet transversally have at least `|det (a, b)|` common points, and
their number has the parity of the determinant. -/
theorem even_ncard_inter {α β : ℝ → Circle × Circle} {T₁ T₂ : ℝ} {a b : ℤ × ℤ}
    (hα : IsGenericLoop α T₁) (ha : HasClass α T₁ a) (hi : ∀ u u', α u = α u' → Congruent T₁ u u')
    (hβ : IsGenericLoop β T₂) (hb : HasClass β T₂ b) (ht : Transverse ∅ (range α) (range β)) :
    Even ((range α ∩ range β).ncard + (a.2 * b.1 - a.1 * b.2) : ℤ) ∧
      (a.2 * b.1 - a.1 * b.2).natAbs ≤ (range α ∩ range β).ncard := by
  have hpi := Real.pi_pos
  obtain ⟨γ, hγ, hγr, hγc⟩ := exists_isEmbedding hα.pos hα.continuous hα.periodic ha hi
  obtain ⟨f, G, hf, hcut₁, hcut₂⟩ := exists_cutsOut hγ hγc
  rw [hγr] at hcut₁ hcut₂
  obtain ⟨B₁, hB₁, hB₁T⟩ := exists_angle (c := fun u => (β u).1) hb.1
  obtain ⟨B₂, hB₂, hB₂T⟩ := exists_angle (c := fun u => (β u).2) hb.2
  set D : ℤ := a.2 * b.1 - a.1 * b.2 with hD
  have hβc := hβ.continuous
  set Φ : ℝ → ℝ := fun u => a.2 * B₁ u - a.1 * B₂ u + G (β u) with hΦdef
  have hΦc : Continuous Φ := by fun_prop
  have hΦ : ∀ u, Circle.exp (Φ u) = f (β u) := fun u => by
    rw [hf, ← hB₁, ← hB₂, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add,
      ← Circle.exp_add]
    congr 1
    simp only [hΦdef, zsmul_eq_mul]
    push_cast
    ring
  have hΦT : ∀ u, Φ (u + T₂) = Φ u + D * (2 * π) := fun u => by
    simp only [hΦdef, hB₁T, hB₂T, hβ.periodic u, hD]
    push_cast
    ring
  -- the curves have finitely many common points, and `β` passes once through each
  have hfin : (range α ∩ range β).Finite := ht.finite_inter
    (hα.periodic.compact_of_continuous hα.pos.ne' hα.continuous)
    (hβ.periodic.compact_of_continuous hβ.pos.ne' hβ.continuous).isClosed
  have honce : ∀ u u', β u = β u' → β u ∈ range α → Congruent T₂ u u' := fun u u' h hu => by
    by_contra hn
    have h1 := (hβ.isCrossing_iff (M := ∅) (fun u => Published3.hasPlaneCharts_torus (β u))
      fun u => notMem_empty _).2 ⟨u, u', rfl, h.symm, hn⟩
    exact (CrossesAt.planarAt_right (ht.1 _ ⟨hu, mem_range_self u⟩ (notMem_empty _))).not_cross
      h1.2.2
  have him : ∀ u, ((f (β u) : Circle) : ℂ).im = Real.sin (Φ u) := fun u => by
    rw [← hΦ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  -- at a common point, `β` passes from one side of `α` to the other
  have hside : ∀ u, β u ∈ range α → ∀ U ∈ 𝓝 u,
      (∃ t ∈ U, 0 < Real.sin (Φ t)) ∧ ∃ t ∈ U, Real.sin (Φ t) < 0 := fun u hu U hU => by
    obtain ⟨δ, hδ, -, hδi⟩ := hβ.exists_injOn u
    have hre : ∀ᶠ y in 𝓝 (β u), 0 < ((f y : Circle) : ℂ).re := by
      have h1 : Continuous fun y => ((f y : Circle) : ℂ).re := by fun_prop
      refine continuousAt_const.eventually_lt h1.continuousAt ?_
      rw [(hcut₁ _).1 hu]
      simp
    have hone : ∀ᶠ y in 𝓝 (β u), ContinuousAt (fun y => ((f y : Circle) : ℂ).im) y ∧
        (y ∈ range α ↔ ((f y : Circle) : ℂ).im = 0) := hre.mono fun y hy => by
      refine ⟨by fun_prop, (hcut₁ y).trans ⟨fun h => by simp [h], fun h => ?_⟩⟩
      have h1 := Circle.normSq_coe (f y)
      rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at h1
      exact Circle.ext
        (Complex.ext (by simpa using h1.resolve_right (by linarith)) (by simpa using h))
    obtain ⟨σ, κ, hσ, hκ, h₁, h₂⟩ := Surface.exists_sides_of_crossing hβc mem_range_self hδ hδi hone
      (hcut₂ _ hu).1 (hcut₂ _ hu).2 (ht.1 _ ⟨hu, mem_range_self u⟩ (notMem_empty _))
    simp only [him] at h₁ h₂
    obtain ⟨t₁, ht₁U, ht₁⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds hU) (Ioc_mem_nhdsGT (by linarith : u < u + κ)))
    obtain ⟨t₂, ht₂U, ht₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds hU) (Ico_mem_nhdsLT (by linarith : u - κ < u)))
    have h₃ := h₁ t₁ ht₁
    have h₄ := h₂ t₂ ht₂
    rcases hσ with rfl | rfl
    · exact ⟨⟨t₁, ht₁U, by linarith⟩, t₂, ht₂U, by linarith⟩
    · exact ⟨⟨t₂, ht₂U, by linarith⟩, t₁, ht₁U, by linarith⟩
  -- a parameter at which `β` is off `α`
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, β u₀ ∉ range α := by
    by_contra! hcon
    obtain ⟨⟨t, -, ht⟩, -⟩ := hside 0 (hcon 0) univ Filter.univ_mem
    rw [← him, (hcut₁ _).1 (hcon t)] at ht
    simp at ht
  have hzero : ∀ u, β u ∈ range α ↔ ∃ k : ℤ, Φ u / (2 * π) = k := fun u => by
    rw [hcut₁, ← hΦ, Circle.exp_eq_one]
    exact exists_congr fun k => by rw [div_eq_iff (by positivity)]
  have hT := hβ.pos
  have hper : β (u₀ + T₂) ∉ range α := by rwa [hβ.periodic]
  set Z : Set ℝ := {t | t ∈ Icc u₀ (u₀ + T₂) ∧ ∃ k : ℤ, Φ t / (2 * π) = k} with hZ
  have hZlt : ∀ t ∈ Z, t ∈ Ico u₀ (u₀ + T₂) := fun t ht => ⟨ht.1.1, lt_of_le_of_ne ht.1.2 fun h =>
    hper (h ▸ (hzero t).2 ht.2)⟩
  have hinj : InjOn β Z := fun t ht t' ht' h =>
    (honce t t' h ((hzero t).2 ht.2)).eq_of_abs_sub_lt hT (abs_lt.2
      ⟨by linarith [(hZlt t ht).1, (hZlt t' ht').2], by linarith [(hZlt t ht).2, (hZlt t' ht').1]⟩)
  have himage : β '' Z = range α ∩ range β := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hzero t).2 ht.2, mem_range_self t⟩
    · rintro _ ⟨hp, u, rfl⟩
      obtain ⟨t, ht, htu⟩ := Congruent.exists_mem_Ico hT u₀ u
      rw [← hβ.apply_eq htu] at hp ⊢
      exact ⟨t, ⟨⟨ht.1, ht.2.le⟩, (hzero t).1 hp⟩, rfl⟩
  have hZfin : Z.Finite := Finite.of_finite_image (himage ▸ hfin) hinj
  rw [← himage, hinj.ncard_image]
  refine ⟨?_, natAbs_le_ncard (h := fun u => Φ u / (2 * π)) (by fun_prop) (by linarith)
    (by simp only [hΦT]; field_simp) (fun k hk => hu₀ ((hzero u₀).2 ⟨k, hk⟩)) hZfin⟩
  have hsin : ∀ t, Real.sin (Φ t / 2) = 0 ↔ ∃ k : ℤ, Φ t / (2 * π) = k := fun t => by
    rw [Real.sin_eq_zero_iff]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
    · rw [div_eq_iff (by positivity)]
      linarith
    · rw [div_eq_iff (by positivity)] at h
      linarith
  -- at the parameters of the common points, the sine of the half angle changes its sign
  have hchange : ∀ t ∈ Ioo u₀ (u₀ + T₂), Real.sin (Φ t / 2) = 0 → ∀ U ∈ 𝓝 t,
      (∃ x ∈ U, 0 < Real.sin (Φ x / 2)) ∧ ∃ x ∈ U, Real.sin (Φ x / 2) < 0 := fun t _ ht U hU => by
    have hdouble : ∀ x, Real.sin (Φ x) = 2 * Real.sin (Φ x / 2) * Real.cos (Φ x / 2) := fun x => by
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    obtain ⟨s, hs, hst⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ x in 𝓝 t, 0 < s * Real.cos (Φ x / 2) := by
      have hc : Continuous fun x => Real.cos (Φ t / 2) * Real.cos (Φ x / 2) := by fun_prop
      have hs := Real.sin_eq_zero_iff_cos_eq.1 ht
      refine ⟨_, hs, continuousAt_const.eventually_lt hc.continuousAt ?_⟩
      rcases hs with h | h <;> simp [h]
    obtain ⟨⟨x, ⟨hxU, hx⟩, hx0⟩, y, ⟨hyU, hy⟩, hy0⟩ := hside t ((hzero t).2 ((hsin t).1 ht)) _
      (Filter.inter_mem hU hst)
    rw [hdouble] at hx0 hy0
    replace hx : 0 < s * Real.cos (Φ x / 2) := hx
    replace hy : 0 < s * Real.cos (Φ y / 2) := hy
    rcases hs with rfl | rfl
    · exact ⟨⟨x, hxU, by nlinarith⟩, y, hyU, by nlinarith⟩
    · exact ⟨⟨y, hyU, by nlinarith⟩, x, hxU, by nlinarith⟩
  have key := Surface.TorusEven.neg_one_pow_mul_pos_of_sign_changes
    (g := fun t => Real.sin (Φ t / 2)) (by fun_prop) (a := u₀)
    (fun h => hu₀ ((hzero _).2 ((hsin _).1 h))) Z.ncard (u₀ + T₂) (by linarith)
    (fun h => hper ((hzero _).2 ((hsin _).1 h))) (by simpa only [hsin] using hZfin)
    (by simp only [hsin]; rfl) hchange
  have hend : Real.sin (Φ (u₀ + T₂) / 2) = (-1 : ℝ) ^ D * Real.sin (Φ u₀ / 2) := by
    rw [hΦT, show (Φ u₀ + D * (2 * π)) / 2 = Φ u₀ / 2 + D * π by ring, Real.sin_add_int_mul_pi]
  rw [hend] at key
  have hsq := mul_self_nonneg (Real.sin (Φ u₀ / 2))
  rcases Nat.even_or_odd Z.ncard with hn | hn <;> rcases Int.even_or_odd D with hd | hd
  · exact ((Int.even_coe_nat _).2 hn).add hd
  · rw [hn.neg_one_pow, hd.neg_one_zpow] at key
    nlinarith
  · rw [hn.neg_one_pow, hd.neg_one_zpow] at key
    nlinarith
  · exact ((Int.odd_coe_nat _).2 hn).add_odd hd

end FurtherNotions.TorusBracket
