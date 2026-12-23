/-
The string of roots along an isotropic root of a metrized Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.RootSpace
import Canon.Lemmas.LieSuper.Kac.IsotropicString

/-!
# The string rule of an isotropic root

Let `g` be a finite-dimensional metrized Lie superalgebra with trivial centre over a field of
characteristic zero, with a Cartan subspace `H` whose root spaces are lines.
Let `a` be an isotropic root and `b` a linear form with `(a, b) ≠ 0`.  Then at most two of the
forms `b + k a` are roots, and two such roots are neighbours: if `b` is a root then exactly one
of `b + a`, `b - a` is a root, of the other degree.

The proof combines the Clifford module structure of the string (two roots of the string killed
by `ad y` give two dominoes `{t, t + 1}`) with the integrality of the Cartan integers of the
even roots `c` or `2c` of two roots `c`, `c'` of non-zero length on the string: these force the
lengths of `c` and `c'` to be opposite.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.weightForm_self_eq_or_eq_neg`: two roots `c`, `c'` of
  non-zero length with `2 (c, c') = (c, c) + (c', c')` have equal or opposite lengths.
* `LieSuperalgebraB.IsCartanSubspace.eq_or_eq_add_one_of_isotropic`: two roots on a string
  along an isotropic root are equal or neighbours.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_add_or_sub_of_isotropic`: exactly one of
  `b + a`, `b - a` is a root, of the other degree.
-/

namespace LieSuperalgebraB

/-- Two non-zero scalars `u`, `u'` such that `(e / e') (1 + u / u')` and `(e' / e) (1 + u' / u)`
are integers, for `e`, `e'` in `{1, 2}`, are equal or opposite. -/
theorem eq_or_eq_neg_of_intCast_mul_eq {K : Type*} [Field K] [CharZero K] {u u' e e' : K}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (he : e = 1 ∨ e = 2) (he' : e' = 1 ∨ e' = 2) {n n' : ℤ}
    (h1 : (n : K) * e' * u' = e * (u + u')) (h2 : (n' : K) * e * u = e' * (u + u')) :
    u' = u ∨ u' = -u := by
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · have h3 : (n - 1) * (n' - 1) = 1 := by
      have h4 : (((n - 1) * (n' - 1) : ℤ) : K) * u = ((1 : ℤ) : K) * u := by
        push_cast
        linear_combination ((n : K) - 1) * h2 + h1
      exact Int.cast_injective (mul_right_cancel₀ hu h4)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h4 | h4
    · obtain rfl : n = 2 := by omega
      exact Or.inl (by push_cast at h1; linear_combination h1)
    · obtain rfl : n = 0 := by omega
      exact Or.inr (by push_cast at h1; linear_combination -h1)
  · have h3 : (2 * n - 1) * (n' - 2) = 2 := by
      have h4 : (((2 * n - 1) * (n' - 2) : ℤ) : K) * u' = ((2 : ℤ) : K) * u' := by
        push_cast
        linear_combination ((n' : K) - 2) * h1 + h2
      exact Int.cast_injective (mul_right_cancel₀ hu' h4)
    have h5 : 2 * n - 1 ∣ 2 := Dvd.intro _ h3
    have h6 := Int.le_of_dvd (by norm_num) h5
    have h7 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr h5)
    obtain rfl | rfl : n = 1 ∨ n = 0 := by omega
    · exact Or.inl (by push_cast at h1; linear_combination h1)
    · exact Or.inr (by push_cast at h1; linear_combination -h1)
  · have h3 : (n - 2) * (2 * n' - 1) = 2 := by
      have h4 : (((n - 2) * (2 * n' - 1) : ℤ) : K) * u = ((2 : ℤ) : K) * u := by
        push_cast
        linear_combination ((n : K) - 2) * h2 + h1
      exact Int.cast_injective (mul_right_cancel₀ hu h4)
    have h5 : 2 * n' - 1 ∣ 2 := Dvd.intro_left _ h3
    have h6 := Int.le_of_dvd (by norm_num) h5
    have h7 := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr h5)
    obtain rfl | rfl : n' = 1 ∨ n' = 0 := by omega
    · exact Or.inl (by push_cast at h2; linear_combination -h2)
    · exact Or.inr (by push_cast at h2; linear_combination -h2)
  · have h3 : (n - 1) * (n' - 1) = 1 := by
      have h4 : (((n - 1) * (n' - 1) : ℤ) : K) * u = ((1 : ℤ) : K) * u := by
        push_cast
        linear_combination (((n : K) - 1) * h2 + h1) / 2
      exact Int.cast_injective (mul_right_cancel₀ hu h4)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h4 | h4
    · obtain rfl : n = 2 := by omega
      exact Or.inl (by push_cast at h1; linear_combination h1 / 2)
    · obtain rfl : n = 0 := by omega
      exact Or.inr (by push_cast at h1; linear_combination -h1 / 2)

namespace IsCartanSubspace

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {H : Submodule K L}

/-- A root `c` of non-zero length or its double `2c` is an even root. -/
theorem exists_smul_inf_part_zero_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {c : Module.Dual K H} (hcc : weightForm B H c c ≠ 0) (hne : g.weightSpace H c ≠ ⊥) :
    ∃ e : K, (e = 1 ∨ e = 2) ∧ g.weightSpace H (e • c) ⊓ g.part 0 ≠ ⊥ := by
  by_cases hev : g.weightSpace H c ⊓ g.part 0 = ⊥
  · refine ⟨2, Or.inr rfl, ?_⟩
    rw [two_smul]
    refine hH.weightSpace_add_self_inf_part_zero_ne_bot h hcc fun hodd => hne ?_
    exact le_bot_iff.mp ((weightSpace_le_inf_part_sup_inf_part hH.le_part_zero c).trans
      (by rw [hev, hodd, bot_sup_eq]))
  · exact ⟨1, Or.inl rfl, by rwa [one_smul]⟩

/-- Two roots `c`, `c'` of non-zero length with `2 (c, c') = (c, c) + (c', c')`, that is, with an
isotropic difference, have equal or opposite lengths: the Cartan integers of the even roots `c`
or `2c` and `c'` or `2c'` leave no other possibility. -/
theorem weightForm_self_eq_or_eq_neg (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {c c' : Module.Dual K H}
    (hc : g.weightSpace H c ≠ ⊥) (hc' : g.weightSpace H c' ≠ ⊥)
    (hu : weightForm B H c c ≠ 0) (hu' : weightForm B H c' c' ≠ 0)
    (hcc' : 2 * weightForm B H c c' = weightForm B H c c + weightForm B H c' c') :
    weightForm B H c' c' = weightForm B H c c ∨ weightForm B H c' c' = -weightForm B H c c := by
  obtain ⟨e, he, hev⟩ := hH.exists_smul_inf_part_zero_ne_bot h hu hc
  obtain ⟨e', he', hev'⟩ := hH.exists_smul_inf_part_zero_ne_bot h hu' hc'
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have he0' : e' ≠ 0 := by rcases he' with rfl | rfl <;> norm_num
  have hc0 : c ≠ 0 := fun h0 => hu (by rw [h0, weightForm, LinearMap.zero_apply])
  have hc0' : c' ≠ 0 := fun h0 => hu' (by rw [h0, weightForm, LinearMap.zero_apply])
  have hne : g.weightSpace H (e • c) ≠ ⊥ := fun h1 => hev (by rw [h1, bot_inf_eq])
  have hne' : g.weightSpace H (e' • c') ≠ ⊥ := fun h1 => hev' (by rw [h1, bot_inf_eq])
  obtain ⟨n, hn⟩ := hH.exists_int_apply_coroot h hz (smul_ne_zero he0' hc0') hev' hne
  obtain ⟨n', hn'⟩ := hH.exists_int_apply_coroot h hz (smul_ne_zero he0 hc0) hev hne'
  rw [apply_coroot, hH.weightForm_smul_smul h, hH.weightForm_smul_smul h,
    hH.weightForm_comm h c' c] at hn
  rw [apply_coroot, hH.weightForm_smul_smul h, hH.weightForm_smul_smul h] at hn'
  refine eq_or_eq_neg_of_intCast_mul_eq hu hu' he he' (n := n) (n' := n') ?_ ?_
  · rw [← hn, ← hcc']
    field_simp
  · rw [← hn', ← hcc']
    field_simp

omit [CharZero K] in
/-- The pairings of the linear forms `b + s a`, for an isotropic form `a`. -/
theorem weightForm_add_smul_add_smul (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    {a : Module.Dual K H} (haa : weightForm B H a a = 0) (b : Module.Dual K H) (s t : ℤ) :
    weightForm B H (b + s • a) (b + t • a) =
      weightForm B H b b + ((s : K) + t) * weightForm B H a b := by
  have haa' : a (coweight B H a) = 0 := haa
  have hcomm : a (coweight B H b) = b (coweight B H a) := hH.weightForm_comm h b a
  rw [← Int.cast_smul_eq_zsmul K s a, ← Int.cast_smul_eq_zsmul K t a]
  unfold weightForm
  rw [hH.coweight_add h, hH.coweight_smul h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa',
    hcomm]
  ring

/-- **The string of an isotropic root.**  Let the root spaces be lines, `a` an isotropic root and
`b` a linear form with `(a, b) ≠ 0`.  Two roots `b + k a` and `b + l a` are equal or
neighbours. -/
theorem eq_or_eq_add_one_of_isotropic (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    {a b : Module.Dual K H} (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (hne : g.weightSpace H a ≠ ⊥) (hab : weightForm B H a b ≠ 0) {k l : ℤ}
    (hk : g.weightSpace H (b + k • a) ≠ ⊥) (hl : g.weightSpace H (b + l • a) ≠ ⊥) :
    l = k ∨ l = k + 1 ∨ k = l + 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hodd := hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz ha haa
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx (hodd hx) hx0
  have hX2 := g.bracket_bracket_eq_zero_of_bracket_self_eq_zero P.odd_left
    (hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz ha haa (a := 1) (b := 1) (by norm_num)
      (by rw [one_smul]; exact P.mem_left) P.odd_left (by rw [one_smul]; exact P.mem_left)
      P.odd_left)
  have hY2 := g.bracket_bracket_eq_zero_of_bracket_self_eq_zero P.odd_right
    (hH.bracket_eq_zero_of_weightForm_self_eq_zero h hz ha haa (a := -1) (b := -1)
      (by norm_num) (by rw [show (-1 : K) • a = -a by module]; exact P.mem_right) P.odd_right
      (by rw [show (-1 : K) • a = -a by module]; exact P.mem_right) P.odd_right)
  -- the pairing with `a` is constant along the string
  have hlam : ∀ t : ℤ, weightForm B H a (b + t • a) ≠ 0 := fun t => by
    have h1 : weightForm B H a (b + t • a) = weightForm B H a b := by
      have haa' : a (coweight B H a) = 0 := haa
      rw [weightForm, LinearMap.add_apply, LinearMap.smul_apply, haa', smul_zero, add_zero,
        weightForm]
    rw [h1]
    exact hab
  have hu : ∀ t : ℤ, weightForm B H (b + t • a) (b + t • a) =
      weightForm B H b b + 2 * (t : K) * weightForm B H a b := fun t => by
    rw [hH.weightForm_add_smul_add_smul h haa]
    ring
  -- the roots of the string killed by `ad y`
  have hT : ∀ t : ℤ, g.weightSpace H (b + t • a) ≠ ⊥ →
      (∃ v ∈ g.weightSpace H (b + t • a), v ≠ 0 ∧ g.bracket y v = 0) ∨
        ∃ v ∈ g.weightSpace H (b + (t - 1) • a), v ≠ 0 ∧ g.bracket y v = 0 := fun t ht => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    by_cases hyv : g.bracket y v = 0
    · exact Or.inl ⟨v, hv, hv0, hyv⟩
    · refine Or.inr ⟨g.bracket y v, ?_, hyv, hY2 v⟩
      have h1 := g.bracket_mem_weightSpace hH.le_part_zero P.mem_right hv
      rwa [show -a + (b + t • a) = b + (t - 1) • a by rw [sub_smul, one_smul]; abel] at h1
  have hS : ∀ t : ℤ, (∃ v ∈ g.weightSpace H (b + t • a), v ≠ 0 ∧ g.bracket y v = 0) →
      g.weightSpace H (b + t • a) ≠ ⊥ ∧ g.weightSpace H (b + (t + 1) • a) ≠ ⊥ := by
    rintro t ⟨v, hv, hv0, hyv⟩
    refine ⟨(Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩,
      (Submodule.ne_bot_iff _).mpr ⟨g.bracket x v, ?_, fun h0 => hv0 ?_⟩⟩
    · have h1 := g.bracket_mem_weightSpace hH.le_part_zero P.mem_left hv
      rwa [show a + (b + t • a) = b + (t + 1) • a by rw [add_smul, one_smul]; abel] at h1
    · exact P.eq_zero_of_bracket_eq_zero hH h (hlam t) hv h0 hyv
  -- a domino `{t, t + 1}` determines the length of `b` up to three values
  have hdom : ∀ t : ℤ, (∃ v ∈ g.weightSpace H (b + t • a), v ≠ 0 ∧ g.bracket y v = 0) →
      ∃ m : ℤ, 2 * t ≤ m ∧ m ≤ 2 * t + 2 ∧
        weightForm B H b b = -(m : K) * weightForm B H a b := fun t ht => by
    obtain ⟨h1, h2⟩ := hS t ht
    by_cases hu1 : weightForm B H (b + t • a) (b + t • a) = 0
    · refine ⟨2 * t, le_rfl, by omega, ?_⟩
      rw [hu] at hu1
      push_cast
      linear_combination hu1
    by_cases hu2 : weightForm B H (b + (t + 1) • a) (b + (t + 1) • a) = 0
    · refine ⟨2 * t + 2, by omega, le_rfl, ?_⟩
      rw [hu] at hu2
      push_cast at hu2 ⊢
      linear_combination hu2
    refine ⟨2 * t + 1, by omega, by omega, ?_⟩
    have h3 := hH.weightForm_self_eq_or_eq_neg h hz h1 h2 hu1 hu2 (by
      rw [hH.weightForm_add_smul_add_smul h haa, hu, hu]
      push_cast
      ring)
    rw [hu, hu] at h3
    push_cast at h3 ⊢
    rcases h3 with h3 | h3
    · exact absurd (by linear_combination h3 / 2 : weightForm B H a b = 0) hab
    · linear_combination h3 / 2
  have hm : ∀ m m' : ℤ, -(m : K) * weightForm B H a b = -(m' : K) * weightForm B H a b →
      m = m' := fun m m' h1 =>
    Int.cast_injective (neg_injective (mul_right_cancel₀ hab h1))
  -- two overlapping dominoes contradict the multiplicity one of the middle root
  have hover : ∀ t : ℤ, (∃ v ∈ g.weightSpace H (b + t • a), v ≠ 0 ∧ g.bracket y v = 0) →
      (∃ v ∈ g.weightSpace H (b + (t + 1) • a), v ≠ 0 ∧ g.bracket y v = 0) → False := by
    intro t ht ht'
    obtain ⟨w, hw, hw0, hyw⟩ := ht
    obtain ⟨v, hv, hv0, hyv⟩ := ht'
    have hxw : g.bracket x w ∈ g.weightSpace H (b + (t + 1) • a) := by
      have h1 := g.bracket_mem_weightSpace hH.le_part_zero P.mem_left hw
      rwa [show a + (b + t • a) = b + (t + 1) • a by rw [add_smul, one_smul]; abel] at h1
    have hxw0 : g.bracket x w ≠ 0 := fun h0 =>
      hw0 (P.eq_zero_of_bracket_eq_zero hH h (hlam t) hw h0 hyw)
    have hc0 : b + (t + 1) • a ≠ 0 := fun h0 => hlam (t + 1) (by
      rw [h0, weightForm, LinearMap.zero_apply])
    obtain ⟨s, hs⟩ := hone _ hc0 _ hxw hxw0 _ hv
    refine hv0 (P.eq_zero_of_bracket_eq_zero hH h (hlam (t + 1)) hv ?_ hyv)
    rw [hs, map_smul, hX2, smul_zero]
  wlog hkl : k ≤ l generalizing k l
  · rcases this hl hk (by omega) with h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  by_contra hcon
  have hkl2 : k + 2 ≤ l := by omega
  rcases hT k hk with h1 | h1 <;> rcases hT l hl with h2 | h2
  · obtain ⟨m, hm1, hm2, hm3⟩ := hdom k h1
    obtain ⟨m', hm1', hm2', hm3'⟩ := hdom l h2
    have := hm m m' (hm3 ▸ hm3')
    omega
  · obtain ⟨m, hm1, hm2, hm3⟩ := hdom k h1
    obtain ⟨m', hm1', hm2', hm3'⟩ := hdom (l - 1) h2
    have := hm m m' (hm3 ▸ hm3')
    obtain rfl : l = k + 2 := by omega
    exact hover k h1 (by rwa [show k + 2 - 1 = k + 1 by ring] at h2)
  · obtain ⟨m, hm1, hm2, hm3⟩ := hdom (k - 1) h1
    obtain ⟨m', hm1', hm2', hm3'⟩ := hdom l h2
    have := hm m m' (hm3 ▸ hm3')
    omega
  · obtain ⟨m, hm1, hm2, hm3⟩ := hdom (k - 1) h1
    obtain ⟨m', hm1', hm2', hm3'⟩ := hdom (l - 1) h2
    have := hm m m' (hm3 ▸ hm3')
    omega

/-- Along an isotropic root `a`, the forms `b + a` and `b - a` are not both roots when
`(a, b) ≠ 0` and the root spaces are lines. -/
theorem weightSpace_add_eq_bot_or_sub_eq_bot_of_isotropic (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    {a b : Module.Dual K H} (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (hne : g.weightSpace H a ≠ ⊥) (hab : weightForm B H a b ≠ 0) :
    g.weightSpace H (b + a) = ⊥ ∨ g.weightSpace H (b - a) = ⊥ := by
  by_contra hcon
  push Not at hcon
  have h1 := hH.eq_or_eq_add_one_of_isotropic h hz hone ha haa hne hab (k := 1) (l := -1)
    (by rw [one_smul]; exact hcon.1) (by rw [neg_smul, one_smul, ← sub_eq_add_neg]; exact hcon.2)
  omega

/-- **The string rule of an isotropic root.**  Let the root spaces be lines, `a` an isotropic root
and `b` a root of degree `j` with `(a, b) ≠ 0`.  Then exactly one of `b + a`, `b - a` is a root,
and it has degree `j + 1`. -/
theorem weightSpace_add_or_sub_of_isotropic (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    {a b : Module.Dual K H} (ha : a ≠ 0) (haa : weightForm B H a a = 0)
    (hne : g.weightSpace H a ≠ ⊥) (hab : weightForm B H a b ≠ 0) {j : ZMod 2}
    (hb : g.weightSpace H b ⊓ g.part j ≠ ⊥) :
    (g.weightSpace H (b + a) ⊓ g.part (j + 1) ≠ ⊥ ∧ g.weightSpace H (b - a) = ⊥) ∨
      (g.weightSpace H (b - a) ⊓ g.part (j + 1) ≠ ⊥ ∧ g.weightSpace H (b + a) = ⊥) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx
    (hH.weightSpace_le_part_one_of_weightForm_self_eq_zero h hz ha haa hx) hx0
  rcases P.weightSpace_add_or_sub_inf_part_ne_bot hH h hab hb with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    exact (hH.weightSpace_add_eq_bot_or_sub_eq_bot_of_isotropic h hz hone ha haa hne
      hab).resolve_left fun h2 => h1 (by rw [h2, bot_inf_eq])
  · refine Or.inr ⟨h1, ?_⟩
    exact (hH.weightSpace_add_eq_bot_or_sub_eq_bot_of_isotropic h hz hone ha haa hne
      hab).resolve_right fun h2 => h1 (by rw [h2, bot_inf_eq])

end IsCartanSubspace

end LieSuperalgebraB
