/-
Coefficients that avoid small values of finitely many linear tests.
-/
import Canon.Lemmas.ContactOpenBook.Choice

/-!
# A choice of coefficients

The coefficients run over a grid.  Few points of the grid give a test a small value, and a test
shares coefficients with few others, so the local lemma finds a point that avoids all small values.

## Main results

* `FurtherProofs.ContactClass.exists_coefficients`: the choice.
-/

open Finset

namespace FurtherProofs.ContactClass

/-- The coefficients given by a choice of grid points with `M` steps. -/
noncomputable def gridCoefficient {Q : Type*} {M : ℕ} (w : Q → Fin 3 → Fin 2 → Fin M) (q : Q)
    (i : Fin 3) : ℂ :=
  ⟨((w q i 0 : ℕ) : ℝ) / M, ((w q i 1 : ℕ) : ℝ) / M⟩

/-- Such coefficients have norm at most two. -/
theorem norm_gridCoefficient_le {Q : Type*} {M : ℕ} (w : Q → Fin 3 → Fin 2 → Fin M) (q : Q) :
    ‖gridCoefficient w q‖ ≤ 2 := by
  have h : ∀ j : Fin M, |((j : ℕ) : ℝ) / M| ≤ 1 := fun j => by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) (Nat.cast_nonneg _)
  refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (h (w q i 0)) (h (w q i 1))).trans (by norm_num)

/-- **One test.**  If a linear map of the coefficients is injective on two of the three coordinates
of the coefficient of `q`, then few grid points give it a small value. -/
theorem card_norm_gridCoefficient_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : (Q → Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (q : Q) (m : Fin 3) {K η : ℝ} (hK : 1 ≤ K)
    (hη : 0 < η) (hA : ∀ d : Fin 3 → ℂ, d m = 0 → ‖d‖ ≤ K * ‖A (Pi.single q d)‖) {M : ℕ}
    (hM : 1 ≤ M * η) :
    (#{w : Q → Fin 3 → Fin 2 → Fin M | ‖A (gridCoefficient w)‖ ≤ η} : ℝ) ≤
      (16 * K * η) ^ 4 * Fintype.card (Q → Fin 3 → Fin 2 → Fin M) := by
  have hM0 : (0 : ℝ) < M := by
    by_contra! h
    nlinarith
  set s : Finset (Q → Fin 3 → Fin 2 → Fin M) := {w | ‖A (gridCoefficient w)‖ ≤ η} with hs
  set D : ℝ := 2 * K * η * M with hD
  have hD0 : 0 ≤ D := by positivity
  have hfib : ∀ w ∈ s, #{w' ∈ s | ∀ j ≠ q, w' j = w j} ≤ ⌊(2 * D + 1) ^ 4⌋₊ * M ^ 2 := by
    intro w _
    have himage : #({w' ∈ s | ∀ j ≠ q, w' j = w j}.image fun w' => w' q m) ≤ M ^ 2 :=
      (card_le_univ _).trans (by simp)
    refine (card_le_mul_card_image _ ⌊(2 * D + 1) ^ 4⌋₊ fun b hb => ?_).trans
      (Nat.mul_le_mul_left _ himage)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    obtain ⟨hvs, hvw⟩ := mem_filter.1 hv
    let box : Finset (Fin 2 → Fin 2 → Fin M) := Fintype.piFinset fun i => Fintype.piFinset fun a =>
      {j : Fin M | |((j : ℕ) : ℝ) - (v q (m.succAbove i) a : ℕ)| ≤ D}
    refine (card_le_card_of_injOn (t := box) (fun w' i => w' q (m.succAbove i)) ?_ ?_).trans ?_
    · intro u hu
      simp only [mem_coe, mem_filter] at hu
      obtain ⟨⟨hus, huw⟩, hum⟩ := hu
      set d := gridCoefficient u q - gridCoefficient v q with hd
      have hsingle : Pi.single q d = gridCoefficient u - gridCoefficient v := by
        funext j
        by_cases hj : j = q
        · subst hj; simp [hd]
        · have : u j = v j := (huw j hj).trans (hvw j hj).symm
          funext i
          simp [hj, gridCoefficient, this]
      have hsmall : ‖d‖ ≤ K * (2 * η) := by
        refine (hA d (by simp [hd, gridCoefficient, hum])).trans
          (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [hsingle, map_sub]
        refine (norm_sub_le _ _).trans ?_
        linarith [(mem_filter.1 hus).2, (mem_filter.1 hvs).2]
      have key : ∀ x y : ℝ, |x / M - y / M| ≤ ‖d‖ → |x - y| ≤ D := fun x y h => by
        rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ hM0] at h
        exact h.trans ((mul_le_mul_of_nonneg_right hsmall hM0.le).trans (le_of_eq (by ring)))
      refine Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun a =>
        mem_filter.2 ⟨mem_univ _, key _ _ (le_trans ?_ (norm_le_pi_norm d (m.succAbove i)))⟩
      fin_cases a
      exacts [Complex.abs_re_le_norm (d _), Complex.abs_im_le_norm (d _)]
    · intro u hu u' hu' he
      simp only [mem_coe, mem_filter] at hu hu'
      funext j
      by_cases hj : j = q
      · subst hj
        exact funext ((Fin.forall_iff_succAbove m).2 ⟨hu.2.trans hu'.2.symm, congrFun he⟩)
      · rw [hu.1.2 j hj, hu'.1.2 j hj]
    · refine Nat.le_floor ?_
      simp only [box, Fintype.card_piFinset, Nat.cast_prod]
      refine (prod_le_prod (fun i _ => prod_nonneg fun a _ => Nat.cast_nonneg _) fun i _ =>
        prod_le_prod (fun a _ => Nat.cast_nonneg _) fun a _ =>
          ContactOpenBook.card_close_le (v q (m.succAbove i) a) hD0).trans (le_of_eq ?_)
      simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have hcard := ContactOpenBook.card_mul_card_le_of_fibre q s _ hfib
  set V := Fintype.card (Q → Fin 3 → Fin 2 → Fin M)
  have h : (s.card : ℝ) * (M : ℝ) ^ 6 ≤ (2 * D + 1) ^ 4 * M ^ 2 * V := by
    have h' : ((s.card * Fintype.card (Fin 3 → Fin 2 → Fin M) : ℕ) : ℝ) ≤
        ((⌊(2 * D + 1) ^ 4⌋₊ * M ^ 2 * V : ℕ) : ℝ) := by exact_mod_cast hcard
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← pow_mul] at h'
    refine h'.trans ?_
    gcongr
    exact Nat.floor_le (by positivity)
  refine le_of_mul_le_mul_right (h.trans ?_) (pow_pos hM0 6)
  have hbox : 2 * D + 1 ≤ 16 * K * η * M := by
    have : 1 ≤ K * (M * η) := one_le_mul_of_one_le_of_one_le hK hM
    rw [hD]
    linarith
  calc (2 * D + 1) ^ 4 * (M : ℝ) ^ 2 * V ≤ (16 * K * η * M) ^ 4 * (M : ℝ) ^ 2 * V := by gcongr
    _ = (16 * K * η) ^ 4 * V * (M : ℝ) ^ 6 := by ring

/-- **A choice of coefficients.**  Each test `z` is a linear map of the coefficients to a plane that
depends on the coefficients near its cell only and is injective on two of the three coordinates of
the coefficient of the cell.  If small values are improbable enough, some coefficients of norm at
most two avoid them for all tests. -/
theorem exists_coefficients {Q Z : Type*} [Fintype Q] [DecidableEq Q] [Fintype Z]
    (cell : Z → Q) (A : Z → (Q → Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (η : Z → ℝ) (hη : ∀ z, 0 < η z)
    {K : ℝ} (hK : 1 ≤ K) (Γ : Q → Finset Q)
    (hΓ : ∀ z c c', (∀ q ∈ Γ (cell z), c q = c' q) → A z c = A z c')
    (hA : ∀ z, ∃ m : Fin 3, ∀ d : Fin 3 → ℂ, d m = 0 →
      ‖d‖ ≤ K * ‖A z (Pi.single (cell z) d)‖)
    {D : ℕ} (hD : ∀ q, #{r | ¬Disjoint (Γ q) (Γ r)} ≤ D) {P : ℝ}
    (hP : ∀ q, ∑ z with cell z = q, (16 * K * η z) ^ 4 ≤ P) (hP1 : 4 * P ≤ 1)
    (hPD : 4 * P * D ≤ 1) :
    ∃ c : Q → Fin 3 → ℂ, (∀ q, ‖c q‖ ≤ 2) ∧ ∀ z, η z < ‖A z c‖ := by
  classical
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, 0 < M ∧ ∀ z, 1 ≤ M * η z := by
    refine ⟨∑ z, ⌈1 / η z⌉₊ + 1, Nat.succ_pos _, fun z => (div_le_iff₀ (hη z)).1 ?_⟩
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans ?_ (Nat.le_succ _)))
    exact single_le_sum (f := fun z => ⌈1 / η z⌉₊) (fun _ _ => Nat.zero_le _) (mem_univ z)
  have : NeZero M := ⟨hM0.ne'⟩
  let E : Q → Finset (Q → Fin 3 → Fin 2 → Fin M) := fun q =>
    {w | ∃ z, cell z = q ∧ ‖A z (gridCoefficient w)‖ ≤ η z}
  have hdep : ∀ q w w', (∀ i ∈ Γ q, w i = w' i) → w ∈ E q → w' ∈ E q := by
    intro q w w' heq hw
    obtain ⟨z, rfl, hz⟩ := (mem_filter.1 hw).2
    refine mem_filter.2 ⟨mem_univ _, z, rfl, ?_⟩
    rwa [← hΓ z (gridCoefficient w) _ fun i hi => funext fun j => by
      simp only [gridCoefficient, heq i hi]]
  have hprob : ∀ q ∈ univ, (#(E q) : ℝ) ≤ P * Fintype.card (Q → Fin 3 → Fin 2 → Fin M) := by
    intro q _
    have hsub : E q ⊆ ({z | cell z = q} : Finset Z).biUnion fun z =>
        {w | ‖A z (gridCoefficient w)‖ ≤ η z} := fun w hw => by
      obtain ⟨z, hz, hw⟩ := (mem_filter.1 hw).2
      exact mem_biUnion.2 ⟨z, by simp [hz], by simp [hw]⟩
    calc (#(E q) : ℝ) ≤ ∑ z with cell z = q,
          (#{w : Q → Fin 3 → Fin 2 → Fin M | ‖A z (gridCoefficient w)‖ ≤ η z} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ z with cell z = q, (16 * K * η z) ^ 4 *
          (Fintype.card (Q → Fin 3 → Fin 2 → Fin M) : ℝ) := by
          refine sum_le_sum fun z hz => ?_
          obtain ⟨m, hm⟩ := hA z
          exact card_norm_gridCoefficient_le (A z) (cell z) m hK (hη z) hm (hM z)
      _ ≤ P * Fintype.card (Q → Fin 3 → Fin 2 → Fin M) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hP q) (Nat.cast_nonneg _)
  obtain ⟨w, hw⟩ := ContactOpenBook.exists_forall_notMem Γ E hdep univ hprob
    (fun q _ => hD q) hP1 hPD
  refine ⟨gridCoefficient w, norm_gridCoefficient_le w, fun z => ?_⟩
  by_contra! hz
  exact hw (cell z) (mem_univ _) (mem_filter.2 ⟨mem_univ _, z, rfl, hz⟩)

end FurtherProofs.ContactClass
