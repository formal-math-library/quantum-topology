/-
A choice of coefficients that makes a given function plus a sum of terms transverse.
-/
import Canon.Lemmas.ContactOpenBook.Choice

/-!
# Transversality from any seed

A function with bounds at the scale `1 / √k` becomes transverse when a sum of terms with small
coefficients is added.  The coefficients run over a grid of mesh `η`, and the local lemma finds a
choice without unwanted events.

## Main results

* `FurtherProofs.ContactClass.exists_seeded_choice`: the choice.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Metric Filter Finset ContactOpenBook ContactOpenBook.Ambient ContactOpenBook.Ambient.Bounds

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {A : Ambient N} {C δ : ℝ}

/-- At a point `z` near the centre `q` at most the proportion `(K η) ^ 4` of the coefficients make
the sum and the linear part of its differential small. -/
theorem exists_card_isSmallAt_le (hB : A.Bounds C δ) :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ η : ℝ, 1 ≤ k → 2 ≤ ℓ → 4 * ℓ / √k ≤ δ → 3 * C ^ 7 * (1 / √k) ≤ 3 / 4 →
      0 < η → ∀ m : ℕ, 1 ≤ (m : ℝ) * η → ∀ (P : Finset (Space N)) (T : Space N → ℂ),
      Differentiable ℝ T → ∀ q ∈ P, q ∈ A.carrier → ∀ z ∈ A.carrier, ‖z - q‖ ≤ 1 / √k →
        (Nat.card {w : {p // p ∈ P} → Fin 4 → Fin m //
          A.IsSmallAt k (fun x => A.sumTerms k ℓ P (gridCoeff w) x + T x) η z} : ℝ) ≤
            (K * η) ^ 4 * Fintype.card ({p // p ∈ P} → Fin 4 → Fin m) := by
  classical
  obtain ⟨K₄, hK₄, hcoeff⟩ := hB.exists_norm_coeff_le
  refine ⟨4 * K₄ + 1, by linarith, ?_⟩
  intro k ℓ η hk hℓ hsmall h7 hη m hmη P T hT q hq hqX z hzX hzq
  have hm : (0 : ℝ) < m := by
    rcases (Nat.cast_nonneg (α := ℝ) m).lt_or_eq with h | h
    · exact h
    · rw [← h] at hmη; linarith
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S : ({p // p ∈ P} → Fin 4 → Fin m) → Space N → ℂ := fun w x =>
    A.sumTerms k ℓ P (gridCoeff w) x + T x
  have hS : ∀ w, Differentiable ℝ (S w) := fun w =>
    ((A.contDiff_sumTerms k ℓ P _).differentiable (by simp)).add hT
  set bad : Finset ({p // p ∈ P} → Fin 4 → Fin m) := {w | A.IsSmallAt k (S w) η z} with hbad
  set i₀ : {p // p ∈ P} := ⟨q, hq⟩ with hi₀
  set D : ℝ := K₄ * η * m with hD
  have hD0 : 0 ≤ D := by positivity
  have hfib : ∀ w ∈ bad, #{w' ∈ bad | ∀ j ≠ i₀, w' j = w j} ≤ ⌊(2 * D + 1) ^ 4⌋₊ := by
    intro w hw
    rw [hbad, Finset.mem_filter] at hw
    let box : Finset (Fin 4 → Fin m) := Fintype.piFinset fun i =>
      {j : Fin m | |((j : ℕ) : ℝ) - (w i₀ i : ℕ)| ≤ D}
    have hsub : ∀ w' ∈ {w' ∈ bad | ∀ j ≠ i₀, w' j = w j}, w' i₀ ∈ box := by
      intro w' hw'
      rw [Finset.mem_filter, hbad, Finset.mem_filter] at hw'
      obtain ⟨⟨-, hb'⟩, hagree⟩ := hw'
      set c := gridValue (w' i₀) - gridValue (w i₀) with hc
      have h4 : ‖c‖ ≤ K₄ * η := by
        have hSd : (fun x => S w' x - S w x) = A.term k ℓ q c := funext fun x => by
          simp only [S, add_sub_add_right_eq_sub, sumTerms, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single_of_mem q hq fun p hp hpq => ?_]
          · simp only [gridCoeff, dif_pos hq, term, hc, ← hi₀, Prod.fst_sub, Prod.snd_sub]
            ring
          · simp only [gridCoeff, dif_pos hp]
            rw [hagree ⟨p, hp⟩ (by simp [hi₀, hpq]), sub_self]
        refine hcoeff k ℓ η hk hℓ hsmall h7 q hqX z hzX hzq c ?_ ?_
        · rw [← hSd]
          exact (norm_sub_le _ _).trans (by linarith [hb'.1, hw.2.1])
        · have hl : ∀ l l' : Space N →L[ℝ] ℂ, A.holo z (l - l') = A.holo z l - A.holo z l' :=
            fun l l' => by simp only [holo, sub_apply]; ring
          rw [← hSd, fderiv_fun_sub (hS w' z) (hS w z), hl]
          exact (norm_sub_le _ _).trans (by linarith [hb'.2, hw.2.2])
      have h1 := (norm_fst_le c).trans h4
      have h2 := (norm_snd_le c).trans h4
      have ha := (Complex.abs_re_le_norm c.1).trans h1
      have hb := (Complex.abs_im_le_norm c.1).trans h1
      have hc' := (Complex.abs_re_le_norm c.2).trans h2
      have hd := (Complex.abs_im_le_norm c.2).trans h2
      simp only [hc, gridValue, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]
        at ha hb hc' hd
      have key : ∀ u v : ℝ, |u / m - v / m| ≤ K₄ * η → |u - v| ≤ K₄ * η * m := fun u v h => by
        rwa [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hm] at h
      refine Fintype.mem_piFinset.2 fun i => ?_
      rw [Finset.mem_filter, hD]
      refine ⟨Finset.mem_univ _, ?_⟩
      fin_cases i
      exacts [key _ _ ha, key _ _ hb, key _ _ hc', key _ _ hd]
    refine le_trans (card_le_card_of_injOn (t := box) (fun w' => w' i₀) hsub ?_) ?_
    · intro w₁ h₁ w₂ h₂ he
      simp only [coe_filter, mem_ofPred_eq] at h₁ h₂
      funext j
      by_cases hj : j = i₀
      · subst hj; exact he
      · rw [h₁.2 j hj, h₂.2 j hj]
    · refine Nat.le_floor ?_
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine (Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _)
        fun i _ => card_close_le (w i₀ i) hD0).trans (le_of_eq ?_)
      simp
  have h4 := card_mul_card_le_of_fibre i₀ bad _ hfib
  set V := Fintype.card ({p // p ∈ P} → Fin 4 → Fin m)
  have h5 : (#(bad) : ℝ) * (m : ℝ) ^ 4 ≤ (2 * D + 1) ^ 4 * V := by
    have h6 : ((#(bad) * Fintype.card (Fin 4 → Fin m) : ℕ) : ℝ) ≤
        ((⌊(2 * D + 1) ^ 4⌋₊ * V : ℕ) : ℝ) := by exact_mod_cast h4
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))
  refine le_of_mul_le_mul_right (h5.trans ?_) (pow_pos hm 4)
  rw [mul_right_comm, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4) (Nat.cast_nonneg _)
  rw [hD]
  linarith [show 0 ≤ K₄ * (η * m) by positivity]

/-- The sum of a function with bounds at the scale and of terms with coefficients of norm at most
two has bounds at the scale. -/
theorem exists_isScaledBound_add (hB : A.Bounds C δ) :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ X : ℝ, 1 ≤ k → 2 ≤ ℓ → 12 * ℓ / √k ≤ δ → ℓ ^ 8 ≤ X → ∀ P : Finset (Space N),
      ↑P ⊆ A.carrier → (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) → ∀ c : Space N → ℂ × ℂ,
      (∀ p, ‖c p‖ ≤ 2) → ∀ T : Space N → ℂ, ∀ q ∈ A.carrier,
      IsScaledBound k X (ball q (2 / √k)) (A.gauge k q T) →
        IsScaledBound k (K * X) (ball q (2 / √k))
          (A.gauge k q fun x => A.sumTerms k ℓ P c x + T x) := by
  obtain ⟨K, hK, h⟩ := hB.exists_isScaledBound_sumTerms
  refine ⟨2 * K + 1, by linarith, fun k ℓ X hk hℓ hsmall hX P hP hsep c hc T q hq hT => ?_⟩
  refine (((h k ℓ hk hℓ hsmall P hP hsep c 2 (fun p _ => hc p) zero_le_two q hq).add isOpen_ball
    hT).congr isOpen_ball fun y _ => ?_).mono ?_
  · simp only [gauge, mul_add]
  · linarith [mul_le_mul_of_nonneg_left hX (show 0 ≤ 2 * K by linarith)]

/-- **The choice.**  Some coefficients of norm at most two make the sum of terms and of a given
function with the bound `X` transverse with margin `η`, once `K X ^ 3 ℓ ^ 3 η ≤ 1` and `k` is
large. -/
theorem exists_seeded_choice (hB : A.Bounds C δ) :
    ∃ K, 1 ≤ K ∧ ∀ ℓ X η : ℝ, 2 ≤ ℓ → ℓ ^ 8 ≤ X → 0 < η → K * X ^ 3 * ℓ ^ 3 * η ≤ 1 →
      ∀ᶠ k in atTop, ∀ P : Finset (Space N), ↑P ⊆ A.carrier →
      (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) →
      (∀ y ∈ A.carrier, ∃ p ∈ P, ‖y - p‖ < 1 / √k) → ∀ T : Space N → ℂ, ContDiff ℝ ∞ T →
      (∀ q ∈ A.carrier, IsScaledBound k X (ball q (2 / √k)) (A.gauge k q T)) →
      ∃ c : Space N → ℂ × ℂ, (∀ p, ‖c p‖ ≤ 2) ∧ ∀ y ∈ A.carrier,
        η ≤ ‖A.sumTerms k ℓ P c y + T y‖ ∨
          η ^ 2 * k ≤ ‖A.holo y (fderiv ℝ (fun x => A.sumTerms k ℓ P c x + T x) y)‖ ^ 2 := by
  classical
  obtain ⟨KB, hKB, hbound⟩ := exists_isScaledBound_add hB
  obtain ⟨Kp, hKp, hprob⟩ := exists_card_isSmallAt_le hB
  obtain ⟨Ka, hKa, hnearS⟩ := hB.exists_isSmallAt_of_near
  have hC := hB.one_le
  have hC0 : (0 : ℝ) ≤ C := by linarith
  set KP := (51 * C ^ 4 * (Ka * KB)) ^ 3 * Kp ^ 4 with hKP
  have hC4 : (1 : ℝ) ≤ C ^ 4 := one_le_pow₀ hC
  have hKP1 : 1 ≤ KP := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_mul_of_one_le_of_one_le hKa hKB))) (one_le_pow₀ hKp)
  have hK1 : 1 ≤ 4 * KP * (882 * C ^ 4) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  refine ⟨4 * KP * (882 * C ^ 4) ^ 3, hK1, fun ℓ X η hℓ hℓX hη hsmallη => ?_⟩
  have hX1 : 1 ≤ X := (one_le_pow₀ (by linarith)).trans hℓX
  have hB1 : 1 ≤ KB * X := one_le_mul_of_one_le_of_one_le hKB hX1
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hX1)) (one_le_pow₀ (by linarith)))) hsmallη
  set a := η / (Ka * (KB * X)) with hadef
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).2
    (hη1.trans (one_le_mul_of_one_le_of_one_le hKa hB1))
  have hKBa : Ka * (KB * X) * a ≤ η := by
    rw [hadef, mul_div_cancel₀ _ (ne_of_gt (by positivity))]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_sqrt_atTop.eventually_ge_atTop (12 * ℓ / δ + 4 * C ^ 7 +
      C * a * (Ka * (KB * X)) ^ 2 / η ^ 2))] with k hk hk'
  intro P hP hsep hcov T hT hTX
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hδ := hB.pos
  have p1 : 0 ≤ 12 * ℓ / δ := by positivity
  have p2 : 0 ≤ C * a * (Ka * (KB * X)) ^ 2 / η ^ 2 := by positivity
  have p3 : 0 ≤ C ^ 7 := by positivity
  have hsmall : 12 * ℓ / √k ≤ δ := by
    rw [div_le_iff₀ hs, ← div_le_iff₀' hδ]; linarith
  have hsmall4 : 4 * ℓ / √k ≤ δ :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hsmall
  have h7 : 3 * C ^ 7 * (1 / √k) ≤ 3 / 4 := by
    rw [mul_one_div, div_le_iff₀ hs]; linarith
  have hcell : C * a * (Ka * (KB * X)) ^ 2 ≤ η ^ 2 * √k := by
    rw [← div_le_iff₀' (by positivity)]; linarith
  set m := ⌈1 / η⌉₊ with hm
  have hmη : 1 ≤ (m : ℝ) * η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have : Nonempty (Fin m) := ⟨⟨0, Nat.ceil_pos.2 (by positivity)⟩⟩
  have hR : 1 / √k ≤ δ / 2 := by
    have h : 2 * (1 / √k) ≤ 12 * ℓ / √k := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hs.le
    linarith
  have hcells : ∀ q ∈ P, ∃ s : Finset (Space N), (∀ z ∈ s, z ∈ A.carrier ∧ ‖z - q‖ ≤ 1 / √k) ∧
      (#(s) : ℝ) ≤ (48 * C ^ 4 * (1 / √k) / (a / √k) + 3) ^ 3 ∧
      ∀ y ∈ A.carrier, ‖y - q‖ ≤ 1 / √k → ∃ z ∈ s, ‖y - z‖ ≤ a / √k := fun q hq =>
    hB.exists_cover (hP hq) (by positivity) (by positivity) hR
  choose! cells hcells₁ hcells₂ hcells₃ using hcells
  let sec : ({p // p ∈ P} → Fin 4 → Fin m) → Space N → ℂ := fun w x =>
    A.sumTerms k ℓ P (gridCoeff w) x + T x
  let Γ : Space N → Finset {p // p ∈ P} := fun q => {i | ‖(i : Space N) - q‖ ≤ 3 * ℓ / √k}
  let Ev : Space N → Finset ({p // p ∈ P} → Fin 4 → Fin m) := fun q =>
    {w | q ∈ P ∧ ∃ z ∈ cells q, A.IsSmallAt k (sec w) η z}
  have hnear : ∀ q z : Space N, ‖z - q‖ ≤ 1 / √k → z ∈ ball q (2 / √k) := fun q z h => by
    rw [mem_ball, dist_eq_norm]
    exact h.trans_lt (div_lt_div_of_pos_right one_lt_two hs)
  have hdep : ∀ q w w', (∀ i ∈ Γ q, w i = w' i) → w ∈ Ev q → w' ∈ Ev q := by
    intro q w w' heq hw
    simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨hq, z, hz, hb⟩ := hw
    refine ⟨hq, z, hz, ?_⟩
    have hzb := hnear q z (hcells₁ q hq z hz).2
    refine hb.congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) fun x hx => ?_)
    simp only [sec]
    rw [A.sumTerms_eqOn hk0 hℓ P _ q hx, A.sumTerms_eqOn hk0 hℓ P (gridCoeff w') q hx]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpP, hpq⟩ := Finset.mem_filter.1 hp
    simp only [gridCoeff, dif_pos hpP]
    rw [heq ⟨p, hpP⟩ (by simp [Γ, hpq])]
  have hbad : ∀ q ∈ P, (#(Ev q) : ℝ) ≤
      KP * X ^ 3 * η * Fintype.card ({p // p ∈ P} → Fin 4 → Fin m) := by
    intro q hq
    set V := Fintype.card ({p // p ∈ P} → Fin 4 → Fin m) with hV
    have hsub : Ev q ⊆ (cells q).biUnion fun z => {w | A.IsSmallAt k (sec w) η z} := fun w hw => by
      simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨-, z, hz, hb⟩ := hw
      exact Finset.mem_biUnion.2 ⟨z, hz, by simp [hb]⟩
    have hone : ∀ z ∈ cells q, (#{w | A.IsSmallAt k (sec w) η z} : ℝ) ≤ (Kp * η) ^ 4 * V :=
      fun z hz => by
        have := hprob k ℓ η hk hℓ hsmall4 h7 hη m hmη P T (hT.differentiable (by simp)) q hq (hP hq)
          z (hcells₁ q hq z hz).1 (hcells₁ q hq z hz).2
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    have hcnt : (#(cells q) : ℝ) ≤ (51 * C ^ 4 / a) ^ 3 := by
      refine (hcells₂ q hq).trans (pow_le_pow_left₀ (by positivity) ?_ 3)
      rw [show 48 * C ^ 4 * (1 / √k) / (a / √k) = 48 * C ^ 4 / a by field_simp]
      have : 3 ≤ 3 * C ^ 4 / a := by
        rw [le_div_iff₀ ha]
        linarith
      have : 51 * C ^ 4 / a = 48 * C ^ 4 / a + 3 * C ^ 4 / a := by ring
      linarith
    calc (#(Ev q) : ℝ) ≤ ∑ z ∈ cells q, (#{w | A.IsSmallAt k (sec w) η z} : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ z ∈ cells q, (Kp * η) ^ 4 * (V : ℝ) := Finset.sum_le_sum hone
      _ = #(cells q) * ((Kp * η) ^ 4 * V) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (51 * C ^ 4 / a) ^ 3 * ((Kp * η) ^ 4 * V) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = _ := by
          rw [hKP, hadef]
          field_simp
  have hdeg : ∀ q ∈ P, #{r ∈ P | ¬Disjoint (Γ q) (Γ r)} ≤ ⌊(882 * C ^ 4 * ℓ) ^ 3⌋₊ := by
    intro q hq
    refine Nat.le_floor ?_
    have h1 : {r ∈ P | ¬Disjoint (Γ q) (Γ r)} ⊆ {r ∈ P | ‖r - q‖ ≤ 6 * ℓ / √k} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.not_disjoint_iff, Γ, Finset.mem_univ, true_and] at hr ⊢
      obtain ⟨hrP, i, hiq, hir⟩ := hr
      refine ⟨hrP, ?_⟩
      calc ‖r - q‖ = ‖((i : Space N) - q) - ((i : Space N) - r)‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ 3 * ℓ / √k + 3 * ℓ / √k := (norm_sub_le _ _).trans (add_le_add hiq hir)
        _ = 6 * ℓ / √k := by ring
    refine (Nat.cast_le.2 (Finset.card_le_card h1)).trans ((hB.card_filter_le (m := 6)
        hk0 (by linarith) (by norm_num) ?_ hP hsep (hP hq)).trans (le_of_eq (by ring)))
    have : 12 * ℓ / √k = 2 * (6 * ℓ / √k) := by ring
    linarith
  have h4 : 4 * (KP * X ^ 3 * η) * (882 * C ^ 4 * ℓ) ^ 3 ≤ 1 :=
    le_trans (le_of_eq (by ring)) hsmallη
  have hD1 : (1 : ℝ) ≤ (882 * C ^ 4 * ℓ) ^ 3 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  obtain ⟨w, hw⟩ := exists_forall_notMem Γ Ev hdep P hbad hdeg
    (le_trans (le_mul_of_one_le_right (by positivity) hD1) h4)
    (le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)) h4)
  refine ⟨gridCoeff w, norm_gridCoeff_le w, fun y hy => ?_⟩
  by_contra! hsm
  obtain ⟨q, hq, hyq⟩ := hcov y hy
  obtain ⟨z, hz, hyz⟩ := hcells₃ q hq y hy hyq.le
  obtain ⟨hzX, hzq⟩ := hcells₁ q hq z hz
  apply hw q hq
  simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hq, z, hz, hnearS k (KB * X) η a hk ?_ ha.le hKBa hcell q (hP hq) _
    (((A.contDiff_sumTerms k ℓ P _).add hT).differentiable (by simp))
    (hbound k ℓ X hk hℓ hsmall hℓX P hP hsep _ (norm_gridCoeff_le w) T q (hP hq) (hTX q (hP hq)))
    y hy (hnear q y hyq.le) z hzX (hnear q z hzq) hyz hsm.1 hsm.2⟩
  exact le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hsmall

end FurtherProofs.ContactClass
