/-
Iterated integrals of words over a finite family of integrable functions.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.SplitFeet

/-!
# Iterated integrals of words

For a finite family of integrable functions of one variable, the letters, a word has an iterated
integral over the strictly decreasing sequences. The integrals of the words that are shuffled from
two words add up to the product of their integrals. So the generating series of the words of
letters with values in a commutative algebra is an exponential series.

## Main results

* `Kontsevich.PushOff.letterIntegral`: the iterated integral of a word.
* `Kontsevich.PushOff.sum_letterIntegral_shuffles`: the product of two iterated integrals.
* `Kontsevich.PushOff.sum_letterIntegral_smul_prod`: the exponential of the letters.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich.PushOff

open FurtherTheory.StringLinkIntegral Invariance

variable {X : Type*} {a b d : ℕ}

/-- The iterated integral of a word, over the strictly decreasing sequences. -/
def letterIntegral (φ : X → ℝ → ℂ) (w : Fin d → X) : ℂ :=
  ∫ τ in {τ : Fin d → ℝ | StrictAnti τ}, ∏ j, φ (w j) (τ j)

theorem integrable_prod_letters {φ : X → ℝ → ℂ} (hφ : ∀ x, Integrable (φ x)) (w : Fin d → X) :
    Integrable fun τ : Fin d → ℝ => ∏ j, φ (w j) (τ j) :=
  Integrable.fintype_prod (f := fun j => φ (w j)) (μ := fun _ => (volume : Measure ℝ))
    fun j => hφ (w j)

/-- **Shuffled words.** The iterated integrals of the words shuffled from two words add up to the
product of their iterated integrals. -/
theorem sum_letterIntegral_shuffles {φ : X → ℝ → ℂ} (hφ : ∀ x, Integrable (φ x)) (hd : a + b = d)
    (u : Fin a → X) (v : Fin b → X) :
    ∑ e ∈ shuffles a b d, letterIntegral φ (shuffleWord e (u, v)) =
      letterIntegral φ u * letterIntegral φ v := by
  have hG : IntegrableOn (fun p : (Fin a → ℝ) × (Fin b → ℝ) =>
      (∏ i, φ (u i) (p.1 i)) * ∏ j, φ (v j) (p.2 j))
      ({σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ}) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod (integrable_prod_letters hφ u).integrableOn
      (integrable_prod_letters hφ v).integrableOn
  have h := sum_setIntegral_shuffles hd hG
  rw [Measure.volume_eq_prod] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h.trans (setIntegral_prod_mul
    (fun σ : Fin a → ℝ => ∏ i, φ (u i) (σ i)) (fun ρ : Fin b → ℝ => ∏ j, φ (v j) (ρ j))
    {σ | StrictAnti σ} {ρ | StrictAnti ρ}))
  refine setIntegral_congr_fun (measurableSet_strictAnti d) fun τ _ => ?_
  simp only [prod_eq_mul_places e, shuffleWord_leftPlaces, shuffleWord_rightPlaces]
  rfl

/-- There are `a + 1` shuffles of one place and `a` places. -/
theorem card_shuffles_one (a : ℕ) : (shuffles 1 a (a + 1)).card = a + 1 := by
  have h := sum_finset_eq_sum_shuffles (d := a + 1) fun J => if J.card = 1 then 1 else 0
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_single (1, a) (fun p hp hne => if_neg fun h1 => hne (Prod.ext h1 ?_))
    (fun h1 => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_comm 1 a)) h1), if_pos rfl,
    ← Finset.powerset_univ, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right, smul_eq_mul,
    mul_one] at h
  · exact h.symm
  · have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only at h1 ⊢
    omega

/-- The generating series of the words of letters, multiplied. -/
theorem sum_letterIntegral_mul_sum [Fintype X] {C : Type*} [CommRing C] [Algebra ℂ C]
    {φ : X → ℝ → ℂ} (hφ : ∀ x, Integrable (φ x)) (c : X → C) (hd : a + b = d) :
    (∑ u : Fin a → X, letterIntegral φ u • ∏ j, c (u j)) *
        ∑ v : Fin b → X, letterIntegral φ v • ∏ j, c (v j) =
      (shuffles a b d).card • ∑ w : Fin d → X, letterIntegral φ w • ∏ j, c (w j) := by
  classical
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_const]
  have h : ∀ e : Fin a ⊕ Fin b ≃ Fin d,
      ∑ w : Fin d → X, letterIntegral φ w • ∏ j, c (w j) =
        ∑ q : (Fin a → X) × (Fin b → X),
          letterIntegral φ (shuffleWord e q) • ((∏ i, c (q.1 i)) * ∏ j, c (q.2 j)) := fun e => by
    rw [← (shuffleWord e).sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [prod_eq_mul_places e fun j => c (shuffleWord e q j), shuffleWord_leftPlaces,
      shuffleWord_rightPlaces]
  rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul, sum_letterIntegral_shuffles hφ hd, smul_mul_smul_comm]

/-- The iterated integral of a letter is its integral. -/
theorem letterIntegral_one (φ : X → ℝ → ℂ) (u : Fin 1 → X) :
    letterIntegral φ u = ∫ t, φ (u 0) t := by
  have h : {τ : Fin 1 → ℝ | StrictAnti τ} = univ :=
    eq_univ_of_forall fun τ i j hij => absurd hij (by simp [Subsingleton.elim i j])
  rw [letterIntegral, h, setIntegral_univ]
  refine Eq.trans ?_ ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (f := MeasurableEquiv.funUnique (Fin 1) ℝ) (φ (u 0)))
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ => Fin.prod_univ_one _)

/-- **The exponential of the letters.** The sum over the words of `a` letters of the iterated
integral times the product of the values of the letters in a commutative algebra is the `a`-th
term of an exponential series. -/
theorem sum_letterIntegral_smul_prod [Fintype X] {C : Type*} [CommRing C] [Algebra ℂ C]
    {φ : X → ℝ → ℂ} (hφ : ∀ x, Integrable (φ x)) (c : X → C) (a : ℕ) :
    ∑ u : Fin a → X, letterIntegral φ u • ∏ j, c (u j) =
      ((a.factorial : ℂ)⁻¹) • (∑ x, (∫ t, φ x t) • c x) ^ a := by
  induction a with
  | zero =>
    have h : {τ : Fin 0 → ℝ | StrictAnti τ} = univ :=
      eq_univ_of_forall fun τ i => i.elim0
    simp [letterIntegral, h, Measure.real, volume_pi]
  | succ a ih =>
    have h1 : ∑ u : Fin 1 → X, letterIntegral φ u • ∏ j, c (u j) = ∑ x, (∫ t, φ x t) • c x := by
      rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [letterIntegral_one, Fin.prod_univ_one]
      rfl
    have h := sum_letterIntegral_mul_sum hφ c (add_comm 1 a)
    rw [h1, ih, card_shuffles_one, mul_smul_comm, ← pow_succ', ← Nat.cast_smul_eq_nsmul ℂ] at h
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, h,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 a.succ_ne_zero)]

end Kontsevich.PushOff

end
