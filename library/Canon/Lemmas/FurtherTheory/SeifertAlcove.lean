/-
The sum over the regular weights of a period as a sum over the chamber, and its summand as Weyl
sums.
-/
import Canon.Lemmas.FurtherTheory.SeifertSummand
import Canon.Lemmas.FurtherTheory.SeifertWalls
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Chamber
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# The regular weights and the chamber

The period without the walls consists of the images under the Weyl group of the chamber and of its
translates `a + l t`, `0 ≤ t_i < P`.  So the sum of the summand over the period is `N!` times the
sum over those translates, and the summand there is the product of the Weyl sums of the fibres.

## Main results

* `FurtherTheory.sum_summand_eq_sum_chamber`
* `FurtherTheory.seifertSurgerySummand_eq_weylSums`
-/

noncomputable section

open Finset
open scoped Real

namespace FurtherTheory

open ChernSimons

variable {n N : ℕ}

/-- The squared length of `ρ`. -/
theorem sum_rootHalfSum_sq (N : ℕ) :
    ∑ i, rootHalfSum N i ^ 2 = (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12 := by
  have h : ∀ (M : ℕ) (c : ℂ), ∑ i : Fin M, (c - ((i : ℕ) : ℂ)) ^ 2 =
      (M : ℂ) * c ^ 2 - c * (M : ℂ) * ((M : ℂ) - 1) +
        ((M : ℂ) - 1) * (M : ℂ) * (2 * (M : ℂ) - 1) / 6 := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      intro c
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, ih, Fin.val_last]
      push_cast
      ring
  rw [show (∑ i, rootHalfSum N i ^ 2) = ∑ i : Fin N, (((N : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)) ^ 2
    from rfl, h]
  ring

/-- With the fibres' colours at `n_m = 0` the product of their Weyl sums of Gaussians over the
powers of the sines is the phase times the summand. -/
theorem seifertSurgerySummand_eq_weylSums (k : ℕ) (p : Fin n → ℕ) (q r : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (β : Fin N → ℂ) :
    Complex.exp (π * Complex.I / ((k + N : ℕ) : ℂ) * ((N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12) *
        ∑ m, (r m : ℂ) / (p m : ℂ)) * seifertSurgerySummand k p q β =
      (∏ m, ∑ w : Equiv.Perm (Fin N), ((Equiv.Perm.sign w : ℤ) : ℂ) *
        Complex.exp (π * Complex.I / (((k + N : ℕ) : ℂ) * (p m : ℂ)) *
          (-(q m : ℂ) * ∑ i, β i ^ 2 - 2 * ∑ i, β i * rootHalfSum N (w i) +
            (r m : ℂ) * ∑ i, rootHalfSum N (w i) ^ 2))) /
        ∏ i, ∏ j ∈ Ioi i,
          Complex.sin (π * (β i - β j) / ((k + N : ℕ) : ℂ)) ^ ((n : ℤ) - 2) := by
  set l : ℂ := ((k + N : ℕ) : ℂ)
  set E : ℂ := (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12
  have hsplit : ∀ (m : Fin n) (w : Equiv.Perm (Fin N)),
      Complex.exp (π * Complex.I / (l * (p m : ℂ)) *
          (-(q m : ℂ) * ∑ i, β i ^ 2 - 2 * ∑ i, β i * rootHalfSum N (w i) +
            (r m : ℂ) * ∑ i, rootHalfSum N (w i) ^ 2)) =
        Complex.exp (π * Complex.I / (l * (p m : ℂ)) *
            (-(q m : ℂ) * ∑ i, β i ^ 2 + (r m : ℂ) * E)) *
          Complex.exp (-(2 * π * Complex.I * ∑ i, β i * rootHalfSum N (w i)) /
            (l * (p m : ℂ))) := fun m w => by
    rw [Equiv.sum_comp w fun i => rootHalfSum N i ^ 2, sum_rootHalfSum_sq, ← Complex.exp_add]
    congr 1
    ring
  have hsum : ∀ m, ∑ w : Equiv.Perm (Fin N), ((Equiv.Perm.sign w : ℤ) : ℂ) *
      Complex.exp (π * Complex.I / (l * (p m : ℂ)) *
        (-(q m : ℂ) * ∑ i, β i ^ 2 - 2 * ∑ i, β i * rootHalfSum N (w i) +
          (r m : ℂ) * ∑ i, rootHalfSum N (w i) ^ 2)) =
      Complex.exp (π * Complex.I / (l * (p m : ℂ)) *
          (-(q m : ℂ) * ∑ i, β i ^ 2 + (r m : ℂ) * E)) *
        ∏ i, ∏ j ∈ Ioi i, -2 * Complex.I * Complex.sin (π * (β i - β j) / (l * (p m : ℂ))) :=
    fun m => by
      rw [← weylSum_eq_prod_sin]
      refine (sum_congr rfl fun w _ => ?_).trans (mul_sum _ _ _).symm
      rw [hsplit]
      ring
  rw [prod_congr rfl fun m _ => hsum m, prod_mul_distrib, ← Complex.exp_sum,
    seifertSurgerySummand, ← mul_assoc, ← Complex.exp_add]
  simp only [prod_div_distrib]
  rw [← mul_div_assoc]
  congr 1
  congr 1
  · congr 1
    have hH : (seifertH p q : ℂ) / ((∏ m, p m : ℕ) : ℂ) = ∑ m, (q m : ℂ) / (p m : ℂ) := by
      rw [seifertH, Int.cast_sum, sum_div]
      refine sum_congr rfl fun m _ => ?_
      rw [Int.cast_mul, Int.cast_natCast,
        Nat.cast_div (dvd_prod_of_mem p (mem_univ m)) (Nat.cast_ne_zero.2 (hp m))]
      have : ((∏ i, p i : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => hp i)
      field_simp
    rw [show -(π * Complex.I * (seifertH p q : ℂ) * ∑ i, β i ^ 2) /
        (l * ((∏ m, p m : ℕ) : ℂ)) = -(π * Complex.I * (∑ i, β i ^ 2) / l) *
          ((seifertH p q : ℂ) / ((∏ m, p m : ℕ) : ℂ)) by ring, hH, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    ring
  · exact (prod_congr rfl fun i _ => Finset.prod_comm).trans Finset.prod_comm

/-- The chamber at the translate of the surgery sum is the set of increasing residues, translated
by its shift. -/
theorem unitaryChamber_eq_image (N k : ℕ) (c : ℤ) :
    unitaryChamber N k (((k : ℤ) + 1) * c) =
      (fun m : Fin N → Fin (k + N) => fun i => ((m i : ℕ) : ℝ) + (weightShift N k c : ℝ) / 2) ''
        {m | StrictMono m} := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ, weightShift N k c = (N : ℤ) - 1 + ((k : ℤ) + 1) * c + 2 * w :=
    ⟨-(((N : ℤ) - 1 + ((k : ℤ) + 1) * c) / 2), by rw [weightShift, Int.emod_def]; ring⟩
  have hd : weightShift N k c = 0 ∨ weightShift N k c = 1 := Int.emod_two_eq _
  have hdc : (weightShift N k c : ℝ) =
      (N : ℝ) - 1 + ((((k : ℤ) + 1) * c : ℤ) : ℝ) + 2 * (w : ℝ) := by
    rw [hw]; push_cast; ring
  have hd' : 0 ≤ (weightShift N k c : ℝ) / 2 ∧ (weightShift N k c : ℝ) / 2 < 1 := by
    rcases hd with h | h <;> rw [h] <;> norm_num
  ext a
  simp only [unitaryChamber, weylVector, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨ha, hrange⟩
    choose h0 hl z hz using hrange
    set v : Fin N → ℤ := fun i =>
      ((i : ℕ) : ℤ) - ((N : ℤ) - 1) - w + z i with hv
    have hav : ∀ i, a i = (v i : ℝ) + (weightShift N k c : ℝ) / 2 := fun i => by
      simp only [hv]
      push_cast
      linear_combination hz i - hdc / 2
    have hb : ∀ i, 0 ≤ v i ∧ v i < ((k + N : ℕ) : ℤ) := fun i => by
      constructor
      · have : ((-1 : ℤ) : ℝ) < (v i : ℝ) := by push_cast; linarith [h0 i, hav i, hd'.2]
        have := Int.cast_lt.1 this
        omega
      · have : (v i : ℝ) < (((k + N : ℕ) : ℤ) : ℝ) := by
          push_cast at hl ⊢; linarith [hl i, hav i, hd'.1]
        exact Int.cast_lt.1 this
    have hcast : ∀ i, (((v i).toNat : ℕ) : ℝ) = (v i : ℝ) := fun i => by
      exact_mod_cast Int.toNat_of_nonneg (hb i).1
    refine ⟨fun i => ⟨(v i).toNat, by have := hb i; omega⟩, fun i j hij => ?_,
      funext fun i => by rw [hcast, ← hav]⟩
    have h := ha hij
    rw [hav, hav, add_lt_add_iff_right, Int.cast_lt] at h
    simp only [Fin.mk_lt_mk]
    have := hb i
    omega
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i j hij => by simpa using hm hij, fun i => ⟨add_nonneg (Nat.cast_nonneg _) hd'.1,
      ?_, ((m i : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((N : ℤ) - 1) + w, ?_⟩⟩
    · have : ((m i : ℕ) : ℝ) + 1 ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (m i).isLt
      push_cast at this ⊢
      linarith [hd'.2]
    · push_cast at hdc ⊢
      linear_combination hdc / 2

open Classical in
/-- **The sum over the chamber.**  The sum of the summand over the weights of a period off the walls
is `N!` times the sum over the translates `a + l t`, `0 ≤ t_i < P`, of the weights `a` of the
chamber. -/
theorem sum_summand_eq_sum_chamber (k : ℕ) (hl : 0 < k + N) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (c : ℤ) :
    (∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
        (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N),
      seifertSurgerySummand k p q fun i => ((m i : ℕ) : ℂ) + (weightShift N k c : ℂ) / 2) =
      (N.factorial : ℂ) * ∑ᶠ a ∈ unitaryChamber N k (((k : ℤ) + 1) * c),
        ∑ t : Fin N → Fin (∏ j, p j), seifertSurgerySummand k p q fun i =>
          (a i : ℂ) + ((k + N : ℕ) : ℂ) * ((t i : ℕ) : ℂ) := by
  set l := k + N
  set P := ∏ j, p j
  set d := weightShift N k c with hd
  set F : (Fin N → Fin l) → ℂ := fun m => ∑ t : Fin N → Fin P, seifertSurgerySummand k p q
    fun i => ((m i : ℕ) : ℂ) + (d : ℂ) / 2 + (l : ℂ) * ((t i : ℕ) : ℂ) with hF
  have hinj : Function.Injective fun m : Fin N → Fin l => fun i =>
      ((m i : ℕ) : ℝ) + (d : ℝ) / 2 := fun a b h => funext fun i => Fin.ext <| by
    exact_mod_cast add_right_cancel (congrFun h i)
  have hchamber : (∑ᶠ a ∈ unitaryChamber N k (((k : ℤ) + 1) * c),
      ∑ t : Fin N → Fin P, seifertSurgerySummand k p q fun i =>
        (a i : ℂ) + (l : ℂ) * ((t i : ℕ) : ℂ)) =
      ∑ m ∈ univ.filter fun m : Fin N → Fin l => StrictMono m, F m := by
    rw [unitaryChamber_eq_image, ← hd, finsum_mem_image hinj.injOn,
      show {m : Fin N → Fin (k + N) | StrictMono m} =
        ((univ.filter fun m : Fin N → Fin l => StrictMono m : Finset _) : Set _) by simp [l],
      finsum_mem_coe_finset]
    exact sum_congr rfl fun m _ => sum_congr rfl fun t _ => congrArg _ (funext fun i => by
      push_cast; rfl)
  have hperm : ∀ (σ : Equiv.Perm (Fin N)) m, F (m ∘ σ) = F m := fun σ m => by
    simp only [hF]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun t => ?_
    conv_rhs => rw [← seifertSurgerySummand_comp_perm k p q σ]
    exact congrArg _ (funext fun i => by simp [Equiv.arrowCongr])
  have hregular : ∑ m ∈ univ.filter (fun m : Fin N → Fin l => Function.Injective m), F m =
      (N.factorial : ℂ) * ∑ m ∈ univ.filter (fun m : Fin N → Fin l => StrictMono m), F m := by
    have h : ∑ m ∈ univ.filter (fun m : Fin N → Fin l => Function.Injective m), F m =
        ∑ x ∈ (univ : Finset (Equiv.Perm (Fin N))) ×ˢ
          univ.filter (fun m : Fin N → Fin l => StrictMono m), F (x.2 ∘ x.1) := by
      refine (sum_bij (fun x _ => x.2 ∘ x.1) ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro x hx
        simp only [mem_product, mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.injective.comp x.1.injective
      · intro x hx y hy e
        simp only [mem_product, mem_filter, mem_univ, true_and] at hx hy
        have hrange : Set.range x.2 = Set.range y.2 := by
          rw [← x.1.surjective.range_comp x.2, e, y.1.surjective.range_comp]
        have h2 : x.2 = y.2 := (StrictMono.range_inj hx hy).1 hrange
        refine Prod.ext (Equiv.ext fun i => hx.injective ?_) h2
        rw [show x.2 (x.1 i) = y.2 (y.1 i) from congrFun e i, h2]
      · intro m hm
        simp only [mem_filter, mem_univ, true_and] at hm
        refine ⟨((Tuple.sort m).symm, m ∘ Tuple.sort m), ?_, by ext; simp⟩
        simp only [mem_product, mem_filter, mem_univ, true_and]
        exact (Tuple.monotone_sort m).strictMono_of_injective
          (hm.comp (Tuple.sort m).injective)
    rw [h, sum_product, sum_congr rfl fun σ _ => sum_congr rfl fun m _ => hperm σ m, sum_const,
      card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hperiod : (∑ m ∈ univ.filter (fun m : Fin N → Fin (l * P) =>
        (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N l),
      seifertSurgerySummand k p q fun i => ((m i : ℕ) : ℂ) + (d : ℂ) / 2) =
      ∑ m ∈ univ.filter (fun m : Fin N → Fin l => Function.Injective m), F m := by
    simp only [hF, sum_sigma']
    have hlt : ∀ (a : Fin l) (b : Fin P), (a : ℕ) + l * (b : ℕ) < l * P := fun a b => by
      calc (a : ℕ) + l * (b : ℕ) < l * ((b : ℕ) + 1) := by
            have := a.isLt; rw [mul_add]; omega
        _ ≤ l * P := Nat.mul_le_mul_left _ b.isLt
    refine (sum_bij (fun x _ => fun i => ⟨(x.1 i : ℕ) + l * (x.2 i : ℕ), hlt (x.1 i) (x.2 i)⟩)
      ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp only [mem_sigma, mem_filter, mem_univ, true_and, and_true] at hx ⊢
      intro hw
      obtain ⟨i, j, hij, hdvd⟩ := (translate_mem_seifertWalls_iff hl
        (fun i => (((x.1 i : ℕ) + l * (x.2 i : ℕ) : ℕ) : ℤ)) 0).1 (by simpa using hw)
      refine hij (hx (Fin.ext ?_))
      have h := (Nat.modEq_iff_dvd.2 hdvd).symm
      rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (x.1 i).isLt, Nat.mod_eq_of_lt (x.1 j).isLt] at h
      exact h
    · intro x _ y _ e
      have he : ∀ i, (x.1 i : ℕ) + l * (x.2 i : ℕ) = (y.1 i : ℕ) + l * (y.2 i : ℕ) := fun i =>
        congrArg Fin.val (congrFun e i)
      refine Sigma.ext (funext fun i => Fin.ext ?_) (heq_of_eq (funext fun i => Fin.ext ?_))
      · simpa [Nat.mod_eq_of_lt (x.1 i).isLt, Nat.mod_eq_of_lt (y.1 i).isLt] using
          congrArg (· % l) (he i)
      · simpa [Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt (x.1 i).isLt,
          Nat.div_eq_of_lt (y.1 i).isLt] using congrArg (· / l) (he i)
    · intro m hm
      simp only [mem_filter, mem_univ, true_and] at hm
      refine ⟨⟨fun i => ⟨(m i : ℕ) % l, Nat.mod_lt _ hl⟩,
        fun i => ⟨(m i : ℕ) / l, Nat.div_lt_of_lt_mul (m i).isLt⟩⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_filter, mem_univ, true_and, and_true]
        intro i j h
        by_contra hij
        have hw := (translate_mem_seifertWalls_iff hl (fun i => ((m i : ℕ) : ℤ)) 0).2
          ⟨j, i, Ne.symm hij, Nat.modEq_iff_dvd.1 (congrArg Fin.val h)⟩
        exact hm (by simpa only [Int.cast_natCast, add_zero] using hw)
      · exact funext fun i => Fin.ext (Nat.mod_add_div _ _)
    · intro x _
      exact congrArg _ (funext fun i => by push_cast; ring)
  rw [hchamber, ← hregular]
  exact hperiod

end FurtherTheory

end
