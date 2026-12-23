/-
The strict bound for the translation numbers of homeomorphisms with product one.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CoherentSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.ProductTranslation

/-!
# The strict bound at filled tori

Three homeomorphisms of the line that commute with the translation by one and have product one give
the elements of a pair of pants times the circle.  A torus is filled along a slope when some power
of its element is a translation by an integer.  Then the bound for the translation numbers is
strict.

## Main results

* `hasUnitBound_of_units`: the bound, strict at the filled tori if these are not all three.
-/

open Filter Set Topology

namespace FurtherProofs.GraphManifold

open CircleDeg1Lift

/-- The translation number is lower semicontinuous. -/
theorem eventually_lt_translationNumber {F : ℝ → CircleDeg1Lift}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) {r : ℝ} (hr : r < translationNumber (F 0)) :
    ∀ᶠ ε in 𝓝 0, r < translationNumber (F ε) := by
  obtain ⟨s, hrs, hs⟩ := exists_rat_btwn hr
  have hd : (0 : ℝ) < s.den := Nat.cast_pos.2 s.den_pos
  have hs' : (s.den : ℝ) * s = s.num := by
    rw [mul_comm]
    exact_mod_cast s.mul_den_eq_num
  have h1 : (0 : ℝ) + s.num < (F 0 ^ s.den) 0 := by
    refine lt_map_of_int_lt_translationNumber _ ?_ 0
    rw [translationNumber_pow, ← hs']
    exact mul_lt_mul_of_pos_left hs hd
  have h2 : ∀ n : ℕ, Continuous fun ε => (F ε ^ n) 0 := fun n => by
    induction n with
    | zero => simpa using continuous_const
    | succ n ih =>
      simp only [pow_succ', mul_apply]
      exact hF.comp (continuous_id.prodMk ih)
  filter_upwards [(h2 s.den).continuousAt.eventually (lt_mem_nhds h1)] with ε hε
  refine hrs.trans_le (le_of_mul_le_mul_left ?_ hd)
  rw [hs', ← translationNumber_pow]
  exact le_translationNumber_of_add_int_le _ hε.le

/-- The translation number grows when an element of finite order is followed by a translation. -/
theorem translationNumber_lt_translate_mul {f : CircleDeg1Lift} {q : ℕ} (hq : 0 < q) {p : ℤ}
    (hf : f ^ q = translate (.ofAdd (p : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    translationNumber f < translationNumber (translate (.ofAdd ε) * f) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  refine lt_of_mul_lt_mul_left ?_ hq0.le
  rw [← translationNumber_pow, ← translationNumber_pow, hf, translationNumber_translate]
  refine (lt_add_of_pos_right _ hε).trans_le (le_translationNumber_of_add_le _ fun x => ?_)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have h1 : f ≤ translate (.ofAdd ε) * f := fun x => by
    rw [mul_apply, translate_apply]
    linarith
  have h2 : (f ^ (q + 1)) x + ε ≤ ((translate (.ofAdd ε) * f) ^ (q + 1)) x := by
    rw [pow_succ', pow_succ', mul_apply, mul_apply, mul_apply, translate_apply, add_comm]
    exact add_le_add_right (f.monotone (pow_mono h1 q x)) _
  rw [hf, translate_apply] at h2
  linarith

/-- The bound for the product of two units in terms of the numbers of the factors, rounded up. -/
theorem exists_translationNumber_add_ceil_le {f g h : CircleDeg1Liftˣ} (hfgh : f * g * h = 1)
    (hs : 0 < translationNumber f + translationNumber g + translationNumber h) :
    ∃ n : ℕ, 0 < n ∧
      ⌈n * translationNumber f⌉ + ⌈n * translationNumber g⌉ + n * translationNumber h ≤ 1 := by
  have h1 : h = g⁻¹ * f⁻¹ := by rw [← mul_inv_rev, eq_inv_of_mul_eq_one_right hfgh]
  obtain ⟨n, hn, h2⟩ := exists_mul_translationNumber_mul_le (g⁻¹ : CircleDeg1Liftˣ)
    (f⁻¹ : CircleDeg1Liftˣ) (by
      rw [← Units.val_mul, ← h1, translationNumber_units_inv, translationNumber_units_inv]
      linarith)
  refine ⟨n, hn, ?_⟩
  rw [← Units.val_mul, ← h1, translationNumber_units_inv, translationNumber_units_inv, mul_neg,
    mul_neg, Int.floor_neg, Int.floor_neg] at h2
  push_cast at h2
  linarith

/-- The strict bound at the first two places. -/
theorem hasUnitBound_of_units_of_notMem {f : Fin 3 → CircleDeg1Liftˣ} (hf : f 0 * f 1 * f 2 = 1)
    {F : Set (Fin 3)} (h2 : 2 ∉ F)
    (hF : ∀ j ∈ F, ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, f j ^ q = translate (.ofAdd (p : ℝ)))
    (hs : 0 < ∑ j, translationNumber (f j)) : HasUnitBound F fun j => translationNumber (f j) := by
  classical
  rw [Fin.sum_univ_three] at hs
  set S := translationNumber (f 0) + translationNumber (f 1) + translationNumber (f 2) with hS
  -- the bounds for the first two places
  set a : Fin 3 → ℕ → ℤ := fun j n =>
    if j ∈ F then ⌊n * translationNumber (f j)⌋ + 1 else ⌈n * translationNumber (f j)⌉ with ha
  have ha1 : ∀ j (n : ℕ), n * translationNumber (f j) ≤ a j n := fun j n => by
    simp only [ha]
    split_ifs
    · push_cast
      exact (Int.lt_floor_add_one _).le
    · exact Int.le_ceil _
  have ha2 : ∀ j ∈ F, ∀ n : ℕ, n * translationNumber (f j) < a j n := fun j hj n => by
    simp only [ha, if_pos hj]
    push_cast
    exact Int.lt_floor_add_one _
  obtain ⟨n, hn, h3⟩ : ∃ n : ℕ, 0 < n ∧ a 0 n + a 1 n + n * translationNumber (f 2) ≤ 1 := by
    by_contra! hcon
    set N := ⌊2 / S⌋₊ with hN
    -- the third translation number can be made a bit smaller
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ : ∃ r : ℝ, (translationNumber (f 2) - S / 2 < r ∧
        ∀ n ∈ Finset.Icc 1 N, (1 - a 0 n - a 1 n) / n < r) ∧ r < translationNumber (f 2) := by
      refine Eventually.exists (f := 𝓝[<] translationNumber (f 2))
        (.and (.filter_mono nhdsWithin_le_nhds (.and (lt_mem_nhds (by linarith))
          ((Finset.Icc 1 N).eventually_all.2 fun n hn => lt_mem_nhds ?_))) self_mem_nhdsWithin)
      have hn0 := (Finset.mem_Icc.1 hn).1
      rw [div_lt_iff₀ (Nat.cast_pos.2 hn0)]
      linarith [hcon n hn0]
    set g : Fin 3 → ℝ → CircleDeg1Liftˣ := fun j ε => translate (.ofAdd ε) * f j with hg
    obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧
        r < translationNumber ((g 0 ε * g 1 ε)⁻¹ : CircleDeg1Liftˣ) := by
      have h3 : (fun p : ℝ × ℝ => ((g 0 p.1 * g 1 p.1)⁻¹ : CircleDeg1Liftˣ) p.2) = fun p =>
          (f 1)⁻¹ (-p.1 + (f 0)⁻¹ (-p.1 + p.2)) := funext fun p => by
        simp [hg, mul_inv_rev, mul_assoc]
      have h4 : ∀ f : CircleDeg1Liftˣ, Continuous f := fun f => (toOrderIso f).continuous
      have h5 := eventually_lt_translationNumber
        (F := fun ε => ((g 0 ε * g 1 ε)⁻¹ : CircleDeg1Liftˣ)) (r := r) (by
          rw [h3]
          exact (h4 _).comp (continuous_fst.neg.add
            ((h4 _).comp (continuous_fst.neg.add continuous_snd)))) (by
          have h6 : (g 0 0 * g 1 0)⁻¹ = f 2 := by
            rw [eq_inv_of_mul_eq_one_right hf]
            simp [hg]
          rwa [h6])
      obtain ⟨ε, h6, h7⟩ :=
        ((h5.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
      exact ⟨ε, h7, h6⟩
    have h3 : ∀ j, translationNumber (f j) ≤ translationNumber (g j ε) := fun j =>
      translationNumber_mono fun x => by
        simp only [hg, Units.val_mul, mul_apply, translate_apply]
        linarith
    obtain ⟨n, hn, h4⟩ := exists_translationNumber_add_ceil_le (f := g 0 ε) (g := g 1 ε)
      (mul_inv_cancel _) (by linarith [h3 0, h3 1])
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h5 : ∀ j, a j n ≤ ⌈n * translationNumber (g j ε)⌉ := fun j => by
      simp only [ha]
      split_ifs with hj
      · obtain ⟨q, hq, p, hp⟩ := hF j hj
        refine Int.add_one_le_iff.2 (Int.floor_lt_ceil_of_lt (mul_lt_mul_of_pos_left ?_ hn0))
        exact translationNumber_lt_translate_mul hq
          (by rw [← Units.val_pow_eq_pow_val, hp]) hε0
      · exact Int.ceil_mono (mul_le_mul_of_nonneg_left (h3 j) hn0.le)
    have h6 : (a 0 n : ℝ) + a 1 n + n * r < 1 := by
      have h7 : ((a 0 n : ℤ) : ℝ) ≤ ⌈n * translationNumber (g 0 ε)⌉ := Int.cast_le.2 (h5 0)
      have h8 : ((a 1 n : ℤ) : ℝ) ≤ ⌈n * translationNumber (g 1 ε)⌉ := Int.cast_le.2 (h5 1)
      linarith [mul_lt_mul_of_pos_left hε hn0]
    have h7 : n ∈ Finset.Icc 1 N := by
      refine Finset.mem_Icc.2 ⟨hn, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hs]
      nlinarith [ha1 0 n, ha1 1 n]
    have h8 := hr2 n h7
    rw [div_lt_iff₀ hn0] at h8
    linarith
  refine hasUnitBound_of_sum_le hn (a := ![a 0 n, a 1 n, ⌈n * translationNumber (f 2)⌉]) ?_
    fun j => ?_
  · have h4 : n * translationNumber (f 2) ≤ (1 - a 0 n - a 1 n : ℤ) := by
      push_cast
      linarith
    have h5 := Int.ceil_le.2 h4
    simp [Fin.sum_univ_three]
    linarith
  · fin_cases j
    · exact ⟨ha1 0 n, fun h => ha2 0 h n⟩
    · exact ⟨ha1 1 n, fun h => ha2 1 h n⟩
    · exact ⟨Int.le_ceil _, fun h => (h2 h).elim⟩

/-- **The strict bound for units with product one.**  If the translation numbers of three units with
product one have positive sum, then a multiple of them is bounded by integers with sum one, strictly
at those units that have finite order up to translations, if these are not all three. -/
theorem hasUnitBound_of_units {f : Fin 3 → CircleDeg1Liftˣ} (hf : f 0 * f 1 * f 2 = 1)
    {F : Set (Fin 3)} (hFu : F ≠ univ)
    (hF : ∀ j ∈ F, ∃ q : ℕ, 0 < q ∧ ∃ p : ℤ, f j ^ q = translate (.ofAdd (p : ℝ)))
    (hs : 0 < ∑ j, translationNumber (f j)) : HasUnitBound F fun j => translationNumber (f j) := by
  have key : ∀ e : Equiv.Perm (Fin 3), f (e 0) * f (e 1) * f (e 2) = 1 → e 2 ∉ F →
      HasUnitBound F fun j => translationNumber (f j) := fun e h1 h2 => by
    have h3 := (hasUnitBound_of_units_of_notMem (f := fun j => f (e j)) (F := e ⁻¹' F) h1 h2
      (fun j hj => hF _ hj)
      (hs.trans_eq (Equiv.sum_comp e fun j => translationNumber (f j)).symm)).comp_perm e.symm
    simpa only [← preimage_comp, Equiv.self_comp_symm, preimage_id', Function.comp_def,
      Equiv.apply_symm_apply] using h3
  have h2 := eq_inv_of_mul_eq_one_right hf
  obtain ⟨k, hk⟩ := (ne_univ_iff_exists_notMem F).1 hFu
  fin_cases k
  · exact key (finRotate 3) (show f 1 * f 2 * f 0 = 1 by simp [h2]) hk
  · exact key (finRotate 3).symm (show f 2 * f 0 * f 1 = 1 by simp [h2]) hk
  · exact key 1 hf hk

end FurtherProofs.GraphManifold
