import Canon.Lemmas.Hecke.Index.CosetSum
import Mathlib.Algebra.Star.Module

/-!
# The idempotent that computes the index of the shifted subalgebra

Let `u 0, u 1, …` be a sequence with the Hecke relations in a complex `*`-algebra with a faithful
trace that takes `u a * y` to `z * tr y` for `y` in the algebra of the indices above `a`, where
`z = q ^ k (q - 1) / (q ^ k - 1)`. The antisymmetrising idempotent `P` on `k` strands satisfies
`x * P ∈ gens (≥ 1) * P` for every `x`, and its trace against the algebra of the positive indices
is `[k]⁻²` times that of the antisymmetriser on the strands `1, …, k - 1`.

The reason is that the antisymmetriser on `k + 1` strands has trace zero, so it vanishes by
faithfulness; this expresses `u 0 ⋯ u (k - 1) * P` through the positive indices.

## Main results

* `HeckeAlgebraB.SignStep.exists_signIdem`: the antisymmetrisers of intervals and their traces.
* `HeckeAlgebraB.SignStep.exists_index_idem`: the idempotent.
-/

namespace HeckeAlgebraB

namespace SignStep

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] {q : ℂ} {u : ℕ → A} {k : ℕ}

/-- The Markov parameter `q ^ k (q - 1) / (q ^ k - 1)`. -/
noncomputable abbrev zParam (q : ℂ) (k : ℕ) : ℂ := q ^ k * (q - 1) / (q ^ k - 1)

/-- The factor by which the trace of an antisymmetriser falls with one more strand. -/
noncomputable abbrev stepFactor (q : ℂ) (k m : ℕ) : ℂ :=
  (∑ p ∈ range (m + 1), q⁻¹ ^ p)⁻¹ * ((q ^ k / q ^ m - 1) / (q ^ k - 1))

variable (hq0 : q ≠ 0) (hpow : ∀ m, 1 ≤ m → m ≤ k → q ^ m ≠ 1)

include hq0 hpow

omit hq0 in
/-- The partial geometric sums of `q⁻¹` that occur do not vanish. -/
theorem geomSum_ne_zero {m : ℕ} (hm : m < k) : ∑ p ∈ range (m + 1), q⁻¹ ^ p ≠ 0 := by
  intro h
  have := geom_sum_mul q⁻¹ (m + 1)
  rw [h, zero_mul, eq_comm, sub_eq_zero, inv_pow, inv_eq_one] at this
  exact hpow (m + 1) (by omega) (by omega) this

/-- The sum of the weights of the descending words. -/
theorem one_add_sum (hk : 1 ≤ k) (m : ℕ) :
    1 + zParam q k * ∑ p ∈ range m, -q⁻¹ ^ (p + 1) = (q ^ k / q ^ m - 1) / (q ^ k - 1) := by
  have hk' : q ^ k - 1 ≠ 0 := sub_ne_zero.2 (hpow k hk le_rfl)
  induction m with
  | zero => simp [hk']
  | succ m ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih, zParam, inv_pow]
    have := pow_ne_zero m hq0
    field_simp
    ring

omit hq0 hpow

variable (hq : ∀ i, u i * u i = (q - 1) • u i + q • 1)
  (hb : ∀ i, u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1))
  (hc : ∀ i j, i + 2 ≤ j → u i * u j = u j * u i)
  (tr : A →ₗ[ℂ] ℂ) (htr1 : tr 1 = 1) (htr : ∀ x y, tr (x * y) = tr (y * x))
  (hleft : ∀ a, ∀ y ∈ Algebra.adjoin ℂ (u '' Set.Ici (a + 1)),
    tr (u a * y) = zParam q k * tr y)

include hq0 hpow hq hb hc htr1 htr hleft

omit hq hb hc htr1 in
/-- **The trace of a coset sum.** Against the indices above `a` the coset sum of an element
multiplied by `-1` by the letters above `a` has the trace of that element, times the sum of the
weights. -/
theorem tr_mul_cosetSum (hk : 1 ≤ k) (a m : ℕ) {Y y : A}
    (hY : Y ∈ Algebra.adjoin ℂ (u '' Set.Ico (a + 1) (a + m)))
    (hYs : ∀ i, a + 1 ≤ i → i < a + m → u i * Y = -Y)
    (hy : y ∈ Algebra.adjoin ℂ (u '' Set.Ici (a + 1))) :
    tr (y * cosetSum q (fun i => u (a + i)) m Y) =
      (q ^ k / q ^ m - 1) / (q ^ k - 1) * tr (y * Y) := by
  set N := Algebra.adjoin ℂ (u '' Set.Ici (a + 1))
  have hIco : Algebra.adjoin ℂ (u '' Set.Ico (a + 1) (a + m)) ≤ N :=
    Algebra.adjoin_mono (Set.image_mono Set.Ico_subset_Ici_self)
  -- a descending word is a word of the upper indices followed by `u a`
  have hword : ∀ p, p < m → ∃ w ∈ N, downWord (fun i => u (a + i)) (p + 1) = w * u a ∧
      w * Y = (-1 : ℂ) ^ p • Y := by
    intro p hp
    induction p with
    | zero => exact ⟨1, one_mem N, by simp [downWord], by simp⟩
    | succ p ih =>
      obtain ⟨w, hw, e1, e2⟩ := ih (by omega)
      refine ⟨u (a + (p + 1)) * w, mul_mem (Algebra.subset_adjoin
        ⟨_, Set.mem_Ici.2 (by omega), rfl⟩) hw, ?_, ?_⟩
      · rw [downWord, e1, ← mul_assoc]
      · rw [mul_assoc, e2, mul_smul_comm, hYs _ (by omega) (by omega), pow_succ, mul_smul,
          neg_one_smul]
  have hterm : ∀ p ∈ range m,
      (-q⁻¹) ^ (p + 1) * tr (y * (downWord (fun i => u (a + i)) (p + 1) * Y)) =
        zParam q k * (-q⁻¹ ^ (p + 1)) * tr (y * Y) := by
    intro p hp
    obtain ⟨w, hw, e1, e2⟩ := hword p (mem_range.1 hp)
    rw [e1, show y * (w * u a * Y) = y * w * (u a * Y) by simp only [mul_assoc], htr,
      mul_assoc (u a), hleft a _ (mul_mem (hIco hY) (mul_mem hy hw)), htr Y, mul_assoc y, e2,
      mul_smul_comm, map_smul, smul_eq_mul,
      show (-q⁻¹) ^ (p + 1) = (-1) ^ (p + 1) * q⁻¹ ^ (p + 1) from neg_pow _ _]
    have h2 : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    rw [pow_succ (-1 : ℂ)]
    linear_combination (-(q⁻¹ ^ (p + 1)) * zParam q k * tr (y * Y)) * h2
  have h0 : tr (y * ((-q⁻¹) ^ 0 • (downWord (fun i => u (a + i)) 0 * Y))) = tr (y * Y) := by
    simp [downWord]
  rw [cosetSum, mul_sum, map_sum, sum_range_succ', h0]
  simp only [mul_smul_comm, map_smul, smul_eq_mul]
  rw [sum_congr rfl hterm]
  rw [← one_add_sum hq0 hpow hk m, mul_sum, add_mul, one_mul, sum_mul, add_comm]

/-- **The antisymmetrisers of intervals.** On every interval of fewer than `k` indices there is
an idempotent multiplied by `-1` by its letters that fixes every element with this property; its
trace is not zero, and against the indices above the first one its trace is that of the
idempotent of the shorter interval, times the step factor. -/
theorem exists_signIdem : ∀ (m a : ℕ), m < k →
    ∃ P ∈ Algebra.adjoin ℂ (u '' Set.Ico a (a + m)),
      (∀ i, a ≤ i → i < a + m → u i * P = -P) ∧
      (∀ Y : A, (∀ i, a ≤ i → i < a + m → u i * Y = -Y) → P * Y = Y) ∧
      tr P ≠ 0 ∧
      (1 ≤ m → ∃ P' ∈ Algebra.adjoin ℂ (u '' Set.Ici (a + 1)), P' * P = P ∧
        ∀ y ∈ Algebra.adjoin ℂ (u '' Set.Ici (a + 1)),
          tr (y * P) = stepFactor q k m * tr (y * P'))
  | 0, a, _ => ⟨1, one_mem _, fun i h h' => absurd h' (by omega), fun Y _ => one_mul Y,
      by rw [htr1]; exact one_ne_zero, fun h => absurd h (by omega)⟩
  | m + 1, a, hm => by
    obtain ⟨P', hP', hsign, hfix, htr0, -⟩ := exists_signIdem m (a + 1) (by omega)
    have hsign' : ∀ i, a + 1 ≤ i → i < a + (m + 1) → u i * P' = -P' := fun i h h' =>
      hsign i h (by omega)
    have hP'' : P' ∈ Algebra.adjoin ℂ (u '' Set.Ico (a + 1) (a + (m + 1))) := by
      rwa [show a + (m + 1) = a + 1 + m by omega]
    set c := (∑ p ∈ range (m + 1 + 1), q⁻¹ ^ p) with hc'
    have hc0 : c ≠ 0 := geomSum_ne_zero hpow hm
    set P := c⁻¹ • cosetSum q (fun i => u (a + i)) (m + 1) P' with hP
    have hPs : ∀ i, a ≤ i → i < a + (m + 1) → u i * P = -P := by
      intro i h h'
      obtain ⟨j, rfl⟩ : ∃ j, i = a + j := ⟨i - a, by omega⟩
      have hs := mul_cosetSum (v := fun i => u (a + i)) (m := m + 1) hq0
        (fun i _ => hq (a + i)) (fun i _ => hb (a + i))
        (fun i j h _ => hc (a + i) (a + j) (by omega)) (Y := P')
        (fun j h1 h2 => hsign' (a + j) (by omega) (by omega)) (i := j) (by omega)
      rw [hP, mul_smul_comm, hs, smul_neg]
    have htrP : ∀ y ∈ Algebra.adjoin ℂ (u '' Set.Ici (a + 1)),
        tr (y * P) = stepFactor q k (m + 1) * tr (y * P') := fun y hy => by
      rw [hP, mul_smul_comm, map_smul, smul_eq_mul,
        tr_mul_cosetSum hq0 hpow tr htr hleft (by omega) a (m + 1) hP'' hsign' hy,
        ← mul_assoc]
    refine ⟨P, Subalgebra.smul_mem _ (cosetSum_mem (fun i hi => Algebra.subset_adjoin
      (Set.mem_image_of_mem u (Set.mem_Ico.2 ⟨by omega, by omega⟩))) (Algebra.adjoin_mono
        (Set.image_mono (Set.Ico_subset_Ico_left (by omega))) hP'')) _, hPs, fun Y hY => ?_, ?_,
      fun _ => ?_⟩
    · have hY' := hfix Y fun i h h' => hY i (by omega) (by omega)
      rw [hP, smul_mul_assoc, cosetSum, sum_mul]
      simp only [smul_mul_assoc, mul_assoc, hY']
      rw [← cosetSum, cosetSum_of_sign fun i hi => hY (a + i) (by omega) (by omega), smul_smul,
        inv_mul_cancel₀ hc0, one_smul]
    · have h := htrP 1 (one_mem _)
      rw [one_mul, one_mul] at h
      rw [h]
      refine mul_ne_zero (mul_ne_zero (inv_ne_zero hc0) (div_ne_zero ?_ ?_)) htr0
      · rw [sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ hq0)]
        intro e
        refine hpow (k - (m + 1)) (by omega) (Nat.sub_le _ _) ?_
        rw [← Nat.sub_add_cancel hm.le, pow_add] at e
        exact mul_right_cancel₀ (pow_ne_zero _ hq0) (e.trans (one_mul _).symm)
      · exact sub_ne_zero.2 (hpow k (by omega) le_rfl)
    · exact ⟨P', Algebra.adjoin_mono (Set.image_mono Set.Ico_subset_Ici_self) hP'',
        hfix P fun i h h' => hPs i (by omega) (by omega), htrP⟩

variable [StarRing A] [StarModule ℂ A]
  (hstar : ∀ i, star (u i) = q⁻¹ • (u i - (q - 1) • 1))
  (hfaith : ∀ x : A, tr (star x * x) = 0 → x = 0)

include hstar hfaith

omit hq0 hpow hq hb hc htr1 htr hleft in
/-- **An element multiplied by `-1` by all the letters that generate it, with trace zero,
vanishes.** -/
theorem eq_zero_of_sign {k' : ℕ} {Z : A} (hZ : Z ∈ Algebra.adjoin ℂ (u '' Set.Iio k'))
    (hs : ∀ i, i < k' → u i * Z = -Z) (h0 : tr Z = 0) : Z = 0 := by
  have hstarmem : ∀ x ∈ Algebra.adjoin ℂ (u '' Set.Iio k'),
      star x ∈ Algebra.adjoin ℂ (u '' Set.Iio k') := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem b hb' =>
      obtain ⟨i, hi, rfl⟩ := hb'
      rw [hstar]
      exact Subalgebra.smul_mem _ (sub_mem (Algebra.subset_adjoin (Set.mem_image_of_mem u hi))
        (Subalgebra.smul_mem _ (one_mem _) _)) _
    | algebraMap c => rw [← algebraMap_star_comm]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [star_mul]; exact mul_mem hy hx
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, star Z * Z = c • Z := by
    have h := hstarmem Z hZ
    generalize star Z = x at h ⊢
    induction h using Algebra.adjoin_induction with
    | mem b hb' => obtain ⟨i, hi, rfl⟩ := hb'; exact ⟨-1, by rw [hs i hi, neg_one_smul]⟩
    | algebraMap c => exact ⟨c, (Algebra.smul_def c Z).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hx⟩ := hx
      obtain ⟨d, hy⟩ := hy
      exact ⟨c + d, by rw [add_mul, hx, hy, add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hx⟩ := hx
      obtain ⟨d, hy⟩ := hy
      exact ⟨d * c, by rw [mul_assoc, hy, mul_smul_comm, hx, smul_smul]⟩
  refine hfaith Z ?_
  rw [hc', map_smul, h0, smul_zero]

/-- **The idempotent.** Left multiplication by the algebra of all indices reduces on `P` to that
of the positive indices, and the expectation of `P` is `[k]⁻² P'` with `P' P = P`. -/
theorem exists_index_idem (hk : 2 ≤ k)
    (hright : ∀ n, ∀ w ∈ Algebra.adjoin ℂ (u '' Set.Iio n),
      tr (w * u n) = zParam q k * tr w) :
    ∃ P ∈ Algebra.adjoin ℂ (Set.range u), P * P = P ∧ tr P ≠ 0 ∧
      (∀ x ∈ Algebra.adjoin ℂ (Set.range u),
        ∃ p ∈ Algebra.adjoin ℂ (u '' Set.Ici 1), x * P = p * P) ∧
      ∃ P' ∈ Algebra.adjoin ℂ (u '' Set.Ici 1), P' * P = P ∧
        ∀ y ∈ Algebra.adjoin ℂ (u '' Set.Ici 1),
          tr (y * P) = q ^ (k - 1) * (q - 1) ^ 2 / (q ^ k - 1) ^ 2 * tr (y * P') := by
  obtain ⟨P, hP, hsign, hfix, htr0, hstep⟩ :=
    exists_signIdem hq0 hpow hq hb hc tr htr1 htr hleft (k - 1) 0 (by omega)
  obtain ⟨P', hP', hPP, htrP⟩ := hstep (by omega)
  rw [zero_add] at hP hP' htrP hsign
  set N := Algebra.adjoin ℂ (u '' Set.Ici 1)
  have hPP0 : P * P = P := hfix P fun i _ h => hsign i (Nat.zero_le i) (by omega)
  have hPI : P ∈ Algebra.adjoin ℂ (u '' Set.Iio (k - 1)) :=
    Algebra.adjoin_mono (Set.image_mono fun i hi => hi.2) hP
  -- the antisymmetriser on one strand more vanishes
  set v : ℕ → A := fun i => u (k - 1 - i) with hv
  have hZ : cosetSum q v k P = 0 := by
    refine eq_zero_of_sign tr hstar hfaith (k' := k) ?_ ?_ ?_
    · exact cosetSum_mem (fun i _ => Algebra.subset_adjoin
        ⟨k - 1 - i, Set.mem_Iio.2 (by omega), rfl⟩)
        (Algebra.adjoin_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.sub_le k 1))) hPI)
    · intro i hi
      have h := mul_cosetSum (v := v) (m := k) hq0 (fun j _ => hq _) (fun j hj => ?_)
        (fun j j' h h' => (hc _ _ (by omega)).symm) (Y := P)
        (fun j h1 h2 => hsign _ (Nat.zero_le _) (by omega)) (i := k - 1 - i) (by omega)
      · simpa only [hv, show k - 1 - (k - 1 - i) = i by omega] using h
      · have e := hb (k - 1 - (j + 1))
        rw [show k - 1 - (j + 1) + 1 = k - 1 - j by omega] at e
        exact e.symm
    · have hterm : ∀ p ∈ range k, (-q⁻¹) ^ (p + 1) * tr (downWord v (p + 1) * P) =
          zParam q k * (-q⁻¹ ^ (p + 1)) * tr P := by
        intro p hp
        have hword : ∀ p, p < k → ∃ w ∈ Algebra.adjoin ℂ (u '' Set.Iio (k - 1)),
            downWord v (p + 1) = w * u (k - 1) ∧ w * P = (-1 : ℂ) ^ p • P := by
          intro p hp
          induction p with
          | zero => exact ⟨1, one_mem _, by simp [downWord, hv], by simp⟩
          | succ p ih =>
            obtain ⟨w, hw, e1, e2⟩ := ih (by omega)
            refine ⟨u (k - 1 - (p + 1)) * w, mul_mem (Algebra.subset_adjoin
              ⟨_, Set.mem_Iio.2 (by omega), rfl⟩) hw, ?_, ?_⟩
            · rw [downWord, e1, ← mul_assoc]
            · rw [mul_assoc, e2, mul_smul_comm, hsign _ (Nat.zero_le _) (by omega), pow_succ,
                mul_smul, neg_one_smul]
        obtain ⟨w, hw, e1, e2⟩ := hword p (mem_range.1 hp)
        rw [e1, htr, ← mul_assoc, hright _ _ (mul_mem hPI hw), htr, e2, map_smul, smul_eq_mul,
          show (-q⁻¹) ^ (p + 1) = (-1) ^ (p + 1) * q⁻¹ ^ (p + 1) from neg_pow _ _]
        have h2 : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
        rw [pow_succ (-1 : ℂ)]
        linear_combination (-(q⁻¹ ^ (p + 1)) * zParam q k * tr P) * h2
      have h0 : tr ((-q⁻¹) ^ 0 • (downWord v 0 * P)) = tr P := by simp [downWord]
      rw [cosetSum, map_sum, sum_range_succ', h0]
      simp only [map_smul, smul_eq_mul]
      rw [sum_congr rfl hterm]
      rw [← sum_mul, ← mul_sum, add_comm]
      have h1 := one_add_sum hq0 hpow (by omega : 1 ≤ k) k
      rw [div_self (pow_ne_zero k hq0), sub_self, zero_div] at h1
      linear_combination tr P * h1
  -- the words `u 0 ⋯ u (j - 1)` times the upper indices, times `P`
  let L : ℕ → A := fun j => downWord (fun i => u (j - 1 - i)) j
  have hL : ∀ j, L (j + 1) = L j * u j := by
    intro j
    have e : ∀ p, downWord (fun i => u (j + 1 - 1 - i)) (p + 1) =
        downWord (fun i => u (j - 1 - i)) p * u j := by
      intro p
      induction p with
      | zero => simp [downWord]
      | succ p ih =>
        rw [downWord, ih, downWord, ← mul_assoc]
        simp only [show j + 1 - 1 - (p + 1) = j - 1 - p by omega]
    exact e j
  have hLmem : ∀ j, L j ∈ Algebra.adjoin ℂ (u '' Set.Iio j) := fun j =>
    downWord_mem fun i hi => Algebra.subset_adjoin ⟨_, Set.mem_Iio.2 (by omega), rfl⟩
  let V : ℕ → Submodule ℂ A := fun j =>
    ((N.toSubmodule).map (LinearMap.mulRight ℂ P)).comap
      ((LinearMap.mulLeft ℂ (L j)).comp (LinearMap.mulRight ℂ P))
  have hVmem : ∀ {j y}, y ∈ V j ↔ ∃ p ∈ N, p * P = L j * (y * P) := Iff.rfl
  have hfar : ∀ {S T : Set ℕ}, (∀ i ∈ S, ∀ j ∈ T, i + 2 ≤ j ∨ j + 2 ≤ i) →
      ∀ {x y}, x ∈ Algebra.adjoin ℂ (u '' S) → y ∈ Algebra.adjoin ℂ (u '' T) →
        x * y = y * x := by
    intro S T h x y hx hy
    induction hx using Algebra.adjoin_induction with
    | mem b hb' =>
      obtain ⟨i, hi, rfl⟩ := hb'
      induction hy using Algebra.adjoin_induction with
      | mem b' hb'' =>
        obtain ⟨j, hj, rfl⟩ := hb''
        rcases h i hi j hj with h | h
        exacts [hc i j h, (hc j i h).symm]
      | algebraMap c => exact (Algebra.commutes c _).symm
      | add x y _ _ hx hy => rw [mul_add, hx, hy, add_mul]
      | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    | algebraMap c => exact Algebra.commutes c _
    | add x y _ _ hx hy => rw [add_mul, hx, hy, mul_add]
    | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hV : ∀ (d j n : ℕ), j + d = k → 1 ≤ j →
      ∀ y ∈ Algebra.adjoin ℂ (u '' Set.Ico j (j + n)), y ∈ V j := by
    intro d
    induction d with
    | zero =>
      intro j n hjk _ y hy
      obtain rfl : j = k := by omega
      -- the vanishing gives `L k * P`
      obtain ⟨p, hp, hpe⟩ : ∃ p ∈ N, p * P = L j * P := by
        have hterm : ∀ r, r < j → downWord v r ∈ N := fun r hr => downWord_mem fun i hi =>
          Algebra.subset_adjoin ⟨_, Set.mem_Ici.2 (by omega), rfl⟩
        refine ⟨(-(((-q⁻¹) ^ j)⁻¹)) • ∑ r ∈ range j, (-q⁻¹) ^ r • downWord v r,
          Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun r hr => Subalgebra.smul_mem _
            (hterm r (mem_range.1 hr)) _) _, ?_⟩
        rw [cosetSum, sum_range_succ] at hZ
        have hne : ((-q⁻¹) ^ j) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hq0))
        simp only [smul_mul_assoc, sum_mul, eq_neg_of_add_eq_zero_left hZ, smul_neg, smul_smul,
          neg_mul, inv_mul_cancel₀ hne, neg_smul, one_smul, neg_neg]
        rfl
      have hyN : y ∈ N :=
        Algebra.adjoin_mono (Set.image_mono fun i hi => le_trans (by omega : 1 ≤ j) hi.1) hy
      refine hVmem.2 ⟨p * y, mul_mem hp hyN, ?_⟩
      rw [mul_assoc, ← hfar (S := Set.Iio (j - 1)) (T := Set.Ico j (j + n))
        (fun a ha b hb' => Or.inl (by simp at ha hb'; omega)) hPI hy, ← mul_assoc, hpe, mul_assoc]
    | succ d ih =>
      intro j n hjk hj y hy
      refine mem_of_interval hq hb hc n j (V := V j) (fun s hs t ht => ?_) y
        (Algebra.adjoin_mono (Set.image_mono (Set.Ico_subset_Ico_right (by omega))) hy)
      have hsN : s ∈ N :=
        Algebra.adjoin_mono (Set.image_mono fun i hi => le_trans (by omega : 1 ≤ j + 1) hi.1) hs
      have htN : t ∈ N :=
        Algebra.adjoin_mono (Set.image_mono fun i hi => le_trans (by omega : 1 ≤ j + 1) hi.1) ht
      have hcs : L j * s = s * L j :=
        hfar (fun a ha b hb' => Or.inl (by simp at ha hb'; omega)) (hLmem j) hs
      have hct : L j * t = t * L j :=
        hfar (fun a ha b hb' => Or.inl (by simp at ha hb'; omega)) (hLmem j) ht
      constructor
      · -- no occurrence of `u j`: the word `L j` reaches `P` and acts by a sign
        have hLP : ∃ c : ℂ, L j * P = c • P := by
          have : ∀ i, i ≤ j → ∃ c : ℂ, downWord (fun r => u (j - 1 - r)) i * P = c • P := by
            intro i hi
            induction i with
            | zero => exact ⟨1, by simp [downWord]⟩
            | succ i ihi =>
              obtain ⟨c, hc'⟩ := ihi (by omega)
              exact ⟨-c, by rw [downWord, mul_assoc, hc', mul_smul_comm,
                hsign _ (Nat.zero_le _) (by omega), smul_neg, neg_smul]⟩
          exact this j le_rfl
        obtain ⟨c, hcP⟩ := hLP
        refine hVmem.2 ⟨c • (s * t), Subalgebra.smul_mem _ (mul_mem hsN htN) _, ?_⟩
        rw [mul_assoc s t P, ← mul_assoc (L j) s, hcs, mul_assoc s, ← mul_assoc (L j) t, hct,
          mul_assoc t, hcP, mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_assoc]
      · -- one occurrence: the word grows
        obtain ⟨p, hp, hpe⟩ := hVmem.1 (ih (j + 1) n (by omega) (by omega) t ht)
        refine hVmem.2 ⟨s * p, mul_mem hsN hp, ?_⟩
        rw [mul_assoc s p P, hpe, hL]
        simp only [← mul_assoc]
        rw [hcs]
  have hN : ∀ x ∈ Algebra.adjoin ℂ (Set.range u), ∀ y ∈ N,
      ∃ p ∈ N, x * (y * P) = p * P := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem b hb' =>
      obtain ⟨i, rfl⟩ := hb'
      intro y hy
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · obtain ⟨n, hn⟩ : ∃ n, y ∈ Algebra.adjoin ℂ (u '' Set.Ico 1 (1 + n)) := by
          induction hy using Algebra.adjoin_induction with
          | mem b hb'' =>
            obtain ⟨i, hi, rfl⟩ := hb''
            simp only [Set.mem_Ici] at hi
            exact ⟨i, Algebra.subset_adjoin ⟨i, ⟨hi, by omega⟩, rfl⟩⟩
          | algebraMap c => exact ⟨0, Subalgebra.algebraMap_mem _ c⟩
          | add x y _ _ hx hy =>
            obtain ⟨n, hn⟩ := hx
            obtain ⟨n', hn'⟩ := hy
            exact ⟨n + n', add_mem
              (Algebra.adjoin_mono (Set.image_mono (Set.Ico_subset_Ico_right (by omega))) hn)
              (Algebra.adjoin_mono (Set.image_mono (Set.Ico_subset_Ico_right (by omega))) hn')⟩
          | mul x y _ _ hx hy =>
            obtain ⟨n, hn⟩ := hx
            obtain ⟨n', hn'⟩ := hy
            exact ⟨n + n', mul_mem
              (Algebra.adjoin_mono (Set.image_mono (Set.Ico_subset_Ico_right (by omega))) hn)
              (Algebra.adjoin_mono (Set.image_mono (Set.Ico_subset_Ico_right (by omega))) hn')⟩
        obtain ⟨p, hp, hpe⟩ := hVmem.1 (hV (k - 1) 1 n (by omega) le_rfl y hn)
        refine ⟨p, hp, ?_⟩
        rw [hpe, hL 0]
        simp [L, downWord]
      · exact ⟨u i * y, mul_mem (Algebra.subset_adjoin ⟨i, Set.mem_Ici.2 hi, rfl⟩) hy,
          (mul_assoc _ _ _).symm⟩
    | algebraMap c =>
      exact fun y hy => ⟨c • y, Subalgebra.smul_mem _ hy c, by
        rw [← Algebra.smul_def, smul_mul_assoc]⟩
    | add x y _ _ hx hy =>
      intro w hw
      obtain ⟨p, hp, e⟩ := hx w hw
      obtain ⟨p', hp', e'⟩ := hy w hw
      exact ⟨p + p', add_mem hp hp', by rw [add_mul, add_mul, e, e']⟩
    | mul x y _ _ hx hy =>
      intro w hw
      obtain ⟨p, hp, e⟩ := hy w hw
      obtain ⟨p', hp', e'⟩ := hx p hp
      exact ⟨p', hp', by rw [mul_assoc, e, e']⟩
  refine ⟨P, Algebra.adjoin_mono (Set.image_subset_range _ _) hP, hPP0, htr0, fun x hx => ?_,
    P', hP', hPP, fun y hy => ?_⟩
  · simpa using hN x hx 1 (one_mem _)
  rw [htrP y hy]
  congr 1
  have hk1 : q ^ k - 1 ≠ 0 := sub_ne_zero.2 (hpow k (by omega) le_rfl)
  have hg : (∑ p ∈ range (k - 1 + 1), q⁻¹ ^ p) * (q ^ (k - 1) * (q - 1)) = q ^ k - 1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
    have h := geom_sum_mul q⁻¹ k
    have hk' : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
    generalize ∑ p ∈ range k, q⁻¹ ^ p = s at h ⊢
    rw [inv_pow, hk'] at h
    rw [hk']
    field_simp at h
    linear_combination -h
  have hs : ∑ p ∈ range (k - 1 + 1), q⁻¹ ^ p ≠ 0 := geomSum_ne_zero hpow (by omega)
  have hqk : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  simp only [stepFactor]
  rw [hqk, mul_div_cancel_left₀ q (pow_ne_zero (k - 1) hq0)]
  rw [hqk] at hg hk1
  generalize ∑ p ∈ range (k - 1 + 1), q⁻¹ ^ p = s at hg hs ⊢
  generalize q ^ (k - 1) = x at hg hk1 ⊢
  generalize x * q - 1 = w at hg hk1 ⊢
  field_simp
  linear_combination (1 - q) * hg

end SignStep

end HeckeAlgebraB
