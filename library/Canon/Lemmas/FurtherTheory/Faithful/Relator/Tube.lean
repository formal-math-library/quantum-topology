import Canon.Lemmas.FurtherTheory.Faithful.Relator.Diagonal

/-!
# Squares of tuples near a central value of the relator

Every neighbourhood of the tuples in `SU(n)` with a given central value of the relator, for a
surface of genus at least two, contains a smaller one such that every square of tuples can be moved
into the large neighbourhood without moving its points in the small one.

## Main definitions

* `FurtherTheory.Faithful.Relator.IsGeneric`: generic eigenvalues.

## Main results

* `FurtherTheory.Faithful.Relator.exists_push_of_lt_height`: above its minimum, the height for
  generic eigenvalues has pushes.
* `FurtherTheory.Faithful.Relator.exists_lowered`: moving squares.
-/

open Matrix FlatConnection Set Filter Topology
open scoped unitInterval

noncomputable section

namespace FurtherTheory.Faithful.Relator

variable {g n : ℕ}

/-- The eigenvalues of a special unitary matrix are generic when no two are equal or opposite and no
product of some but not all of them is `1` or `-1`. -/
structure IsGeneric (t : Fin n → ℂ) : Prop where
  norm : ∀ j, ‖t j‖ = 1
  prod : ∏ j, t j = 1
  eq_of_sq_eq : ∀ i j, t i ^ 2 = t j ^ 2 → i = j
  prod_sq_ne : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → (∏ j ∈ S, t j) ^ 2 ≠ 1

variable {d : Fin n → ℝ} {t : Fin n → ℂ}

/-- **Above its minimum, the height for generic eigenvalues has pushes.** -/
theorem exists_push_of_lt_height (hd : ∀ j, 0 < d j) (hdi : Function.Injective d)
    (hdm : ∃ m, ∑ j ∈ Finset.univ.erase m, d m / d j < 1) (ht : IsGeneric t)
    {K : Set (Tuple (g + 2) n)} (hK : IsClosed K) {a : Tuple (g + 2) n} (haK : a ∉ K)
    (ha : -∑ j, d j < height (weightMatrix d t) a) :
    ∃ P : Push (height (weightMatrix d t)) K, 0 < P.drop a := by
  by_cases hX : ∃ X, slope (weightMatrix d t) a X ≠ 0
  · obtain ⟨X, hX⟩ := hX
    exact exists_push_of_slope_ne_zero hK haK hX
  push Not at hX
  set y := FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2))) with hy
  obtain ⟨Z, hZ, hZ0⟩ := exists_suForm_eq (y.1 * weightMatrix d t)
  have hB : ∀ D : suAlgebra n, heightForm (weightMatrix d t) (D.1 * y.1) = suForm n D Z :=
    fun D => by
    rw [← hZ, ← mul_assoc]
    rfl
  have hZa := suAd_eq_of_slope_eq_zero hB hX
  by_cases h0 : Z = 0
  · obtain ⟨c, hc⟩ := hZ0 h0
    obtain ⟨s, hs, hsp, hys⟩ := exists_signs hd hdi hdm ht.norm ht.prod y hc
    have hss : ∀ j, s j ^ 2 = 1 := fun j => by rcases hs j with h | h <;> simp [h]
    have hss' : ∀ j, (s j : ℂ) ^ 2 = 1 := fun j => by exact_mod_cast hss j
    have hM : y.1 * weightMatrix d t = diagonal fun j => ((s j * d j : ℝ) : ℂ) := by
      rw [hys, weightMatrix, diagonal_mul_diagonal]
      congr 1
      funext j
      have h1 : t j * star (t j) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht.norm]
        simp
      push_cast
      linear_combination (s j * d j : ℂ) * h1
    obtain ⟨j, hj⟩ : ∃ j, s j = -1 := by
      by_contra! h
      have h1 : height (weightMatrix d t) a = -(Matrix.trace (y.1 * weightMatrix d t)).re := rfl
      have h2 : ∀ j, s j = 1 := fun j => (hs j).resolve_right (h j)
      rw [h1, hM, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re] at ha
      simp [h2] at ha
    obtain ⟨k, hjk, hk⟩ : ∃ k, j ≠ k ∧ s k = -1 := by
      by_contra! h
      rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j), hj,
        Finset.prod_eq_one fun k hk => (hs k).resolve_right (h k
          (Finset.ne_of_mem_erase hk).symm)] at hsp
      norm_num at hsp
    have hsurj : Function.Surjective (relatorMap a) := by
      refine surjective_relatorMap fun X hX => eq_zero_of_relator_eq_diagonal hys
        (fun i j hij => ht.eq_of_sq_eq i j ?_) (fun S hS hS' h => ht.prod_sq_ne S hS hS' ?_) hX
      · have h1 : (s i * t i) ^ 2 = (s j * t j) ^ 2 := congrArg (· ^ 2) hij
        rwa [mul_pow, mul_pow, hss', hss', one_mul, one_mul] at h1
      · have h1 : (∏ j ∈ S, (s j * t j)) ^ 2 = 1 := by rw [h, one_pow]
        rwa [Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow S 2 fun j => (s j : ℂ),
          Finset.prod_eq_one fun j _ => hss' j, one_mul] at h1
    obtain ⟨ι, hι⟩ := exists_curvature_neg_of_surjective hM hsurj hjk (by
      rw [hj, hk]
      linarith [hd j, hd k])
    exact exists_push_of_curvature_neg hK haK ι hι
  · obtain ⟨ι, hι⟩ := exists_curvature_neg h0 hZa hB
    exact exists_push_of_curvature_neg hK haK ι hι

/-- Real numbers with sum zero, all different, such that no sum of some but not all of them is
zero. -/
theorem exists_exponents (n : ℕ) : ∃ y : Fin n → ℝ, ∑ j, y j = 0 ∧ Function.Injective y ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ j ∈ S, y j ≠ 0 := by
  cases n with
  | zero => exact ⟨fun _ => 0, by simp, fun i => i.elim0, fun S hS => absurd hS (by simp
    [Subsingleton.elim S ∅])⟩
  | succ n =>
    let y : Fin (n + 1) → ℝ := Fin.cons (-∑ j : Fin n, ((j : ℝ) + 1)) fun j => (j : ℝ) + 1
    have h0 : ∑ j, y j = 0 := by simp [y, Fin.sum_univ_succ]
    have hpos : ∀ j, j ≠ 0 → 0 < y j := fun j hj => by
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
      simp only [y, Fin.cons_succ]
      positivity
    have hS : ∀ S : Finset (Fin (n + 1)), S.Nonempty → 0 ∉ S → 0 < ∑ j ∈ S, y j := fun S hS h =>
      Finset.sum_pos (fun j hj => hpos j fun h' => h (h' ▸ hj)) hS
    refine ⟨y, h0, ?_, fun S hSn hSu => ?_⟩
    · refine Fin.cons_injective_iff.2 ⟨?_, fun i j hij => Fin.ext (by simpa using hij)⟩
      rintro ⟨j, hj⟩
      have h1 : 0 ≤ ∑ j : Fin n, ((j : ℝ) + 1) := Finset.sum_nonneg fun j _ => by positivity
      have h2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      linarith
    · by_cases h : 0 ∈ S
      · have h1 := Finset.sum_add_sum_compl S y
        have h2 := hS Sᶜ ((Finset.compl_ne_univ_iff_nonempty _).1 (by simpa using hSu))
          (by simpa using h)
        rw [h0] at h1
        linarith
      · exact (hS S hSn h).ne'

/-- Generic eigenvalues near a central value. -/
theorem exists_isGeneric {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζn : ζ ^ n = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Fin n → ℂ, IsGeneric t ∧ ∀ j, ‖t j - ζ‖ < ε := by
  obtain ⟨y, hy, hyi, hyS⟩ := exists_exponents n
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  let t : ℝ → Fin n → ℂ := fun s j => ζ * Complex.exp ((s * y j : ℝ) * Complex.I)
  have key : ∀ (c : ℂ) (r : ℝ), c ≠ 0 → r ≠ 0 →
      ∀ᶠ s : ℝ in 𝓝[≠] 0, c * Complex.exp ((s * r : ℝ) * Complex.I) ≠ 1 := fun c r hc hr => by
    have h1 : HasDerivAt (fun s : ℝ => ((s * r : ℝ) : ℂ) * Complex.I) (r * Complex.I) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).ofReal_comp).mul_const Complex.I
    exact (h1.cexp.const_mul c).eventually_ne (mul_ne_zero hc (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hr) Complex.I_ne_zero)))
  have hprod : ∀ (s : ℝ) (S : Finset (Fin n)), ∏ j ∈ S, t s j =
      ζ ^ S.card * Complex.exp ((s * ∑ j ∈ S, y j : ℝ) * Complex.I) := fun s S => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
  have hsq : ∀ r s : ℝ, Complex.exp ((s * r : ℝ) * Complex.I) ^ 2 =
      Complex.exp ((s * (2 * r) : ℝ) * Complex.I) := fun r s => by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ j, ‖t s j - ζ‖ < ε := eventually_all.2 fun j => by
    have h2 : Continuous fun s : ℝ => ‖t s j - ζ‖ := by fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      ((h2.tendsto' 0 0 (by simp [t])).eventually_lt_const hε)
  have h2 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ i j, i ≠ j → t s i ^ 2 ≠ t s j ^ 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      filter_upwards [key 1 (2 * y i - 2 * y j) one_ne_zero (by
        rw [← mul_sub]
        exact mul_ne_zero two_ne_zero (sub_ne_zero.2 (hyi.ne hij)))] with s hs _ h
      refine hs ?_
      rw [mul_pow, mul_pow, hsq, hsq] at h
      rw [one_mul, mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
        mul_left_cancel₀ (pow_ne_zero 2 hζ0) h, div_self (Complex.exp_ne_zero _)]
  have h3 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      (∏ j ∈ S, t s j) ^ 2 ≠ 1 := eventually_all.2 fun S => by
    by_cases hS : S.Nonempty ∧ S ≠ Finset.univ
    · filter_upwards [key ((ζ ^ S.card) ^ 2) (2 * ∑ j ∈ S, y j) (pow_ne_zero _ (pow_ne_zero _ hζ0))
        (mul_ne_zero two_ne_zero (hyS S hS.1 hS.2))] with s hs _ _
      rwa [hprod, mul_pow, hsq]
    · exact Eventually.of_forall fun _ h h' => absurd ⟨h, h'⟩ hS
  obtain ⟨s, hs1, hs2, hs3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨t s, ⟨fun j => ?_, ?_, fun i j h => by_contra fun hij => hs2 i j hij h, hs3⟩, hs1⟩
  · rw [norm_mul, hζ, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [hprod, hy, Finset.card_univ, Fintype.card_fin, hζn]
    simp

/-- Weights for which the height has no other critical tuples with a scalar derivative. -/
theorem exists_weights (hn : 0 < n) : ∃ d : Fin n → ℝ, (∀ j, 0 < d j) ∧ Function.Injective d ∧
    ∃ m, ∑ j ∈ Finset.univ.erase m, d m / d j < 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let d : Fin (n + 1) → ℝ := Fin.cons 1 fun j => (n : ℝ) + 2 + j
  have h1 : ∀ j, j ≠ 0 → (n : ℝ) + 2 ≤ d j := fun j hj => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp [d]
  refine ⟨d, fun j => ?_, ?_, 0, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      exact one_pos
    · exact lt_of_lt_of_le (by positivity) (h1 j hj)
  · refine Fin.cons_injective_iff.2 ⟨?_, fun i j hij => Fin.ext (by simpa using hij)⟩
    rintro ⟨j, hj⟩
    have h2 : (0 : ℝ) ≤ (n : ℝ) + j := by positivity
    linarith
  · have h2 : ∀ j ∈ Finset.univ.erase (0 : Fin (n + 1)), d 0 / d j ≤ 1 / ((n : ℝ) + 2) :=
      fun j hj => div_le_div_of_nonneg_left zero_le_one (by positivity)
        (h1 j (Finset.ne_of_mem_erase hj))
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans_lt ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)]
    simp

/-- The height in terms of the diagonal entries of the relator. -/
theorem height_weightMatrix (d : Fin n → ℝ) (t : Fin n → ℂ) (a : Tuple g n) :
    height (weightMatrix d t) a = -∑ j, d j *
      ((FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 j j * star (t j)).re := by
  show -(Matrix.trace (_ * weightMatrix d t)).re = _
  rw [weightMatrix, Matrix.trace, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_diagonal, mul_left_comm, Complex.re_ofReal_mul]

/-- A special unitary matrix whose diagonal entries have real part one relative to a central matrix
is this matrix. -/
theorem eq_smul_one_of_re_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {y : specialUnitaryGroup (Fin n) ℂ}
    (h : ∀ j, (y.1 j j * star ζ).re = 1) : y.1 = ζ • 1 := by
  have hζζ : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ]
    simp
  have hjj : ∀ j, y.1 j j = ζ := fun j => by
    have h1 : ‖y.1 j j * star ζ‖ ≤ 1 := by
      rw [norm_mul, norm_star, hζ, mul_one]
      exact entry_norm_bound_of_unitary y.2.1 j j
    have h2 : Complex.normSq (y.1 j j * star ζ) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) h1
    rw [Complex.normSq_apply, h j] at h2
    have h3 : y.1 j j * star ζ = 1 := Complex.ext (h j) (by
      rw [Complex.one_im]
      nlinarith)
    rw [← mul_one (y.1 j j), ← hζζ, ← mul_assoc, h3, one_mul]
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp [hjj]
  · have h1 := congrArg Complex.re (congrFun (congrFun (su_mul_star y) j) j)
    have h2 : ((y.1 * star y.1) j j).re = ∑ k, Complex.normSq (y.1 j k) := by
      simp [Matrix.mul_apply, star_apply, Complex.mul_conj]
    rw [h2, one_apply_eq, Complex.one_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hjj,
      Complex.normSq_eq_norm_sq, hζ, one_pow, add_eq_left] at h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 h1 k
      (Finset.mem_erase.2 ⟨Ne.symm hjk, Finset.mem_univ k⟩)
    simp [Complex.normSq_eq_zero.1 h3, hjk]

attribute [local instance] compactSpace_su

/-- **Moving squares of tuples towards a central value of the relator.** -/
theorem exists_lowered (hg : 2 ≤ g) (hn : 0 < n) {c : specialUnitaryGroup (Fin n) ℂ} {ζ : ℂ}
    (hc : c.1 = ζ • 1) {O : Set (Tuple g n)} (hO : IsOpen O)
    (hcO : {a : Tuple g n | FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = c} ⊆ O) :
    ∃ O' : Set (Tuple g n), IsOpen O' ∧
      {a : Tuple g n | FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = c} ⊆ O' ∧ O' ⊆ O ∧
      ∀ H : C(I × I, Tuple g n), ∃ H' : C(I × I, Tuple g n),
        (∀ p, H' p ∈ O) ∧ ∀ p, H p ∈ O' → H' p = H p := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have hζ : ‖ζ‖ = 1 := by
    have h1 := congrFun (congrFun (su_mul_star c) ⟨0, hn⟩) ⟨0, hn⟩
    rw [hc, star_smul, star_one, smul_mul_smul_comm, mul_one, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one, Complex.star_def, Complex.mul_conj'] at h1
    have h2 : ‖ζ‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hζn : ζ ^ n = 1 := by
    have h := (mem_specialUnitaryGroup_iff.1 c.2).2
    rwa [hc, det_smul, det_one, mul_one, Fintype.card_fin] at h
  obtain ⟨d, hd, hdi, hdm⟩ := exists_weights hn
  set f₀ : Tuple (g + 2) n → ℝ := height (weightMatrix d fun _ => ζ) with hf₀
  have hf₀c : Continuous f₀ := (continuous_height continuous_id (continuous_const (y := 0))).1
  have hyj : ∀ (a : Tuple (g + 2) n) j,
      ‖(FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2)))).1 j j‖ ≤ 1 := fun a j =>
    entry_norm_bound_of_unitary (FreeGroup.lift a _).2.1 j j
  -- the minimum of the height for the central value
  have hmin : ∀ a, f₀ a ≤ -∑ j, d j →
      FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2))) = c := fun a ha => by
    rw [hf₀, height_weightMatrix, neg_le_neg_iff] at ha
    have h1 : ∀ j, 0 ≤ d j * (1 - ((FreeGroup.lift a (FreeGroup.mk
        (surfaceWord (g + 2)))).1 j j * star ζ).re) := fun j => by
      refine mul_nonneg (hd j).le (sub_nonneg.2 ((Complex.re_le_norm _).trans ?_))
      rw [norm_mul, norm_star, hζ, mul_one]
      exact hyj a j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 j).1 (le_antisymm (by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith) (Finset.sum_nonneg fun j _ => h1 j))
    exact Subtype.ext ((eq_smul_one_of_re_eq hζ fun j => (sub_eq_zero.1
      ((mul_eq_zero.1 (h2 j (Finset.mem_univ j))).resolve_left (hd j).ne')).symm).trans hc.symm)
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ a, f₀ a < -∑ j, d j + 3 * δ → a ∈ O := by
    rcases Oᶜ.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun a _ => by_contra fun ha => by
        have h1 : a ∈ Oᶜ := ha
        rw [h] at h1
        exact h1⟩
    · obtain ⟨b, hb, hbm⟩ := hO.isClosed_compl.isCompact.exists_isMinOn h hf₀c.continuousOn
      have h1 : -∑ j, d j < f₀ b := by
        by_contra! h1
        exact hb (hcO (hmin b h1))
      refine ⟨(f₀ b + ∑ j, d j) / 3, by linarith, fun a ha => by_contra fun h2 => ?_⟩
      have h3 : f₀ b ≤ f₀ a := hbm h2
      linarith
  obtain ⟨t, ht, htζ⟩ := exists_isGeneric hζ hζn (ε := δ / (∑ j, d j + 1)) (by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hd j).le
    positivity)
  set f : Tuple (g + 2) n → ℝ := height (weightMatrix d t) with hf
  have hfc : Continuous f := (continuous_height continuous_id (continuous_const (y := 0))).1
  have hff : ∀ a, |f a - f₀ a| < δ := fun a => by
    have hd0 : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => (hd j).le
    rw [hf, hf₀, height_weightMatrix, height_weightMatrix, neg_sub_neg, ← Finset.sum_sub_distrib]
    have h1 : ∀ j ∈ Finset.univ, |d j * ((FreeGroup.lift a (FreeGroup.mk
        (surfaceWord (g + 2)))).1 j j * star ζ).re - d j * ((FreeGroup.lift a (FreeGroup.mk
          (surfaceWord (g + 2)))).1 j j * star (t j)).re| ≤ d j * (δ / (∑ j, d j + 1)) :=
      fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_pos (hd j), ← Complex.sub_re, ← mul_sub, ← star_sub]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (hd j).le
        rw [norm_mul, norm_star, norm_sub_rev]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hyj a j)).trans (htζ j).le
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)).trans_lt ?_
    rw [← Finset.sum_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨{a | f a < -∑ j, d j + δ}, isOpen_lt hfc continuous_const, fun a ha => ?_, fun a ha => ?_,
    fun H => ?_⟩
  · have h1 : f₀ a = -∑ j, d j := by
      have h2 : (ζ * star ζ).re = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hζ]
        simp
      have h3 : FreeGroup.lift a (FreeGroup.mk (surfaceWord (g + 2))) = c := ha
      rw [hf₀, height_weightMatrix, h3, hc]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
      rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, h2, mul_one]
    have h2 := abs_lt.1 (hff a)
    show f a < _
    linarith
  · refine hδO a ?_
    have h1 := abs_lt.1 (hff a)
    have h2 : f a < -∑ j, d j + δ := ha
    linarith
  · obtain ⟨H', h1, h2⟩ := exists_lowered_square (K := {a | f a ≤ -∑ j, d j + δ}) hfc
      (c₀ := -∑ j, d j + 3 / 2 * δ) (c₁ := -∑ j, d j + 2 * δ) (by linarith) (fun a ha =>
        exists_push_of_lt_height hd hdi hdm ht (isClosed_le hfc continuous_const)
          (fun h => by
            have h' : f a ≤ -∑ j, d j + δ := h
            linarith) (by linarith)) H
    refine ⟨H', fun p => hδO _ ?_, fun p hp =>
      h2 p (show f (H p) ≤ _ from le_of_lt hp)⟩
    have h3 := abs_lt.1 (hff (H' p))
    have h4 := h1 p
    linarith

end FurtherTheory.Faithful.Relator
