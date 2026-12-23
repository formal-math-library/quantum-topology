/-
The exchange of two rungs of a drawn sl2 ladder.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LocalSteps
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.PathVectors

/-!
# The exchange of two rungs

Two rungs are exchanged by two membranes. The first moves the lower rung up, so that both rungs are
side by side, and the second moves the other rung down. On coloured ladders this is a sum over the
pigments that the two membranes move.

* `FoamCat.Sl2.exchange_bricks`: where the two membranes are.
* `FoamCat.Sl2.exchangeSum`: the sum over the moved pigments.
* `FoamCat.Sl2.exists_localStep_of_exchangeSum`: the two membranes act like an operator if this sum
  does.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ} {S : FoamBetween (web H) (web H')}
  {S' : FoamBetween (web H') (web H'')} {a b : Step m}

/-- The bricks of the two membranes of an exchange. -/
theorem exchange_bricks (hab : a.2 ≠ b.2)
    (hH : Shows ℓ (w ++ [some (.single a), some (.single b)] ++ w') H)
    (hmid : ∀ i : ℕ, i ≤ m → H' (i, (w.length : ℤ) + 1) = H' (i, (w.length : ℤ) + 2))
    (hH'' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'') {p p' : ℤ × ℤ} {d d' : ℤ}
    (hd : H' = H + single p d) (hd' : H'' = H' + single p' d') :
    (p = (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ∧ d = -b.1) ∧
      p' = (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) ∧ d' = a.1 := by
  have ha : (a.1 : ℤ) ≠ 0 := a.1.ne_zero
  have hb : (b.1 : ℤ) ≠ 0 := b.1.ne_zero
  have hma : (a.2 : ℕ) + 1 ≤ m := by omega
  have hmb : (b.2 : ℕ) + 1 ≤ m := by omega
  have hne : ¬ (a.2 : ℕ) + 1 = b.2 + 1 := fun h => hab (Fin.ext (Nat.succ_injective h))
  have hi : (b.2 : ℕ) + 1 ≠ (a.2 : ℤ) + 1 := fun h => hne (by exact_mod_cast h.symm)
  have h₁ := fun (i : ℕ) hi => Shows.sub_row (w := w) (o := some (.single a))
    (w' := some (.single b) :: w') (i := i) (by simpa using hH) hi
  have h₂ := fun (i : ℕ) hi => Shows.sub_row (w := w ++ [some (.single a)]) (o := some (.single b))
    (w' := w') (i := i) (by simpa using hH) hi
  have h₃ := fun (i : ℕ) hi => Shows.sub_row (w := w) (o := some (.single b))
    (w' := some (.single a) :: w') (i := i) (by simpa using hH'') hi
  have h₄ := fun (i : ℕ) hi => Shows.sub_row (w := w ++ [some (.single b)]) (o := some (.single a))
    (w' := w') (i := i) (by simpa using hH'') hi
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two, Option.elim_some, Rung.step, Rung.label, mul_one] at h₁ h₂ h₃ h₄
  have k₀ : ∀ q, H' q = H q + if p = q then d else 0 := fun q => by
    rw [hd, Finsupp.add_apply, Finsupp.single_apply]
  have k₁ : ∀ q, H'' q = H q + (if p = q then d else 0) + if p' = q then d' else 0 := fun q => by
    rw [hd', Finsupp.add_apply, Finsupp.single_apply, k₀]
  have e₁ := hmid (b.2 + 1) hmb
  have e₂ := h₂ (b.2 + 1) hmb
  have e₃ := h₃ (b.2 + 1) hmb
  have e₄ := h₁ (b.2 + 1) hmb
  have f₁ := hmid (a.2 + 1) hma
  have f₂ := h₄ (a.2 + 1) hma
  have f₃ := h₃ (a.2 + 1) hma
  have f₄ := h₁ (a.2 + 1) hma
  rw [if_pos rfl] at e₂ e₃ f₂ f₄
  rw [if_neg (Ne.symm hne)] at e₄
  rw [if_neg hne] at f₃
  push_cast at e₁ e₂ e₃ e₄ f₁ f₂ f₃ f₄
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  simp only [k₀, k₁, Prod.mk.injEq] at e₁ e₃ f₁ f₂ f₃ ⊢
  have hp : i = (b.2 : ℕ) + 1 := by
    by_contra h
    simp only [h, false_and, if_false, add_zero] at e₁
    exact hb (by linarith)
  have hp' : i' = (a.2 : ℕ) + 1 := by
    by_contra h
    simp only [h, false_and, if_false, add_zero] at f₂
    exact ha (by linarith)
  subst hp
  subst hp'
  simp only [hi, hi.symm, false_and, if_false, add_zero, true_and] at e₁ e₃ f₁ f₂ f₃ ⊢
  have n₁ : (w.length : ℤ) + 1 ≠ w.length := by simp
  have n₂ : (w.length : ℤ) + 1 ≠ w.length + 2 := by simp
  refine ⟨?_, ?_⟩
  · by_cases h : j = (w.length : ℤ) + 1
    · subst h
      rw [if_pos rfl, if_neg n₂] at e₁
      exact ⟨rfl, by linarith⟩
    · rw [if_neg h] at e₁ e₃
      by_cases h' : j = (w.length : ℤ)
      · rw [if_neg (by rw [h']; simp)] at e₁
        exact absurd (by linarith) hb
      · rw [if_neg h'] at e₃
        exact absurd (by linarith) hb
  · by_cases h : j' = (w.length : ℤ) + 1
    · subst h
      rw [if_pos rfl, if_neg n₂] at f₂
      exact ⟨rfl, by linarith⟩
    · rw [if_neg h] at f₂ f₃
      by_cases h' : j' = (w.length : ℤ)
      · rw [if_neg (by rw [h']; simp)] at f₂
        exact absurd (by linarith) ha
      · rw [if_neg h'] at f₃
        exact absurd (by linarith) ha

open Classical in
/-- The sum over the families that a membrane reaches is a sum over the moved pigments. -/
theorem sum_moved {M : Type*} [AddCommMonoid M] {j : ℤ} {f : Fin 2 → ℤ × ℤ →₀ ℤ}
    (hH : H' = H + single (((a.2 : ℕ) : ℤ) + 1, j) (a.1 : ℤ)) (hf : IsHeightFamily H f)
    (F : (Fin 2 → ℤ × ℤ →₀ ℤ) → M) : (∑ c : HeightFamily H' 2,
      if ∀ x, c.1 x = f x + single (((a.2 : ℕ) : ℤ) + 1, j)
        (if c.1 x (((a.2 : ℕ) : ℤ) + 1, j) ≠ f x (((a.2 : ℕ) : ℤ) + 1, j) then (a.1 : ℤ) else 0)
          then F c.1 else 0) =
      ∑ q, if IsHeightFamily H' (moved f a j q) then F (moved f a j q) else 0 := by
  subst hH
  rw [sum_raise_single hf (by rcases Int.units_eq_one_or a.1 with h | h <;> simp [h]),
    ← finTwoEquiv.symm.sum_comp]
  rfl

/-- The families that an exchange reaches: the pigment `q` moves back along the step `b` and the
pigment `r` along the step `a`. -/
def exchanged (f : Fin 2 → ℤ × ℤ →₀ ℤ) (a b : Step m) (j : ℤ) (q r : Bool) : Fin 2 → ℤ × ℤ →₀ ℤ :=
  moved (moved f b.reverse j q) a j r

open Classical in
/-- The sum over the families that an exchange above the level `L` reaches, with the values of the
weights of its two membranes and the factor of the new rungs. -/
def exchangeSum (φ : MvPolynomial (Fin 2) ℤ →+* K) (H' H'' : ℤ × ℤ →₀ ℤ)
    (c : Fin 2 → ℤ × ℤ →₀ ℤ) (a b : Step m) (L : ℤ) : List (Colouring m) →₀ K :=
  ∑ q : Bool, ∑ r : Bool, if IsHeightFamily H' (moved c b.reverse (L + 1) q) ∧
      IsHeightFamily H'' (exchanged c a b (L + 1) q r) then
    single (rowPath (exchanged c a b (L + 1) q r) [some (.single b), some (.single a)] L)
      (specialValue φ (stepWeight (((b.2 : ℕ) : ℤ) + 1, L + 1) c (moved c b.reverse (L + 1) q)) *
        specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1, L + 1) (moved c b.reverse (L + 1) q)
          (exchanged c a b (L + 1) q r)) *
        rowGauge (φ (X 0) - φ (X 1)) (exchanged c a b (L + 1) q r)
          [some (.single b), some (.single a)] L)
  else 0

open Classical in
/-- The two membranes of an exchange act like an operator if the sum over the moved pigments
does. -/
theorem exists_localStep_of_exchangeSum (hφ : φ (X 0) ≠ φ (X 1)) (hab : a.2 ≠ b.2)
    {f : List (Colouring m) → (List (Colouring m) →₀ K)} (hS : IsMembrane S) (hS' : IsMembrane S')
    (hH : Shows ℓ (w ++ [some (.single a), some (.single b)] ++ w') H)
    (hmid : ∀ i : ℕ, i ≤ m → H' (i, (w.length : ℤ) + 1) = H' (i, (w.length : ℤ) + 2))
    (hH'' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'')
    (h : H' = H + single (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (b.reverse.1 : ℤ) →
      H'' = H' + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ) →
      ∀ c : HeightFamily H 2, exchangeSum φ H' H'' c.1 a b w.length =
        rowGauge (φ (X 0) - φ (X 1)) c.1 [some (.single a), some (.single b)] w.length •
          f (rowPath c.1 [some (.single a), some (.single b)] w.length)) :
    ∃ W W', HasWeights S W ∧ HasWeights S' W' ∧
      IsLocalStep φ w [some (.single a), some (.single b)] [some (.single b), some (.single a)] f
        (W * W') := by
  obtain ⟨p, e, k, W, he, hk, hd, hW, hW'⟩ := hS.exists_matrix
  obtain ⟨p', e', k', W', he', hk', hd', hW₁, hW₁'⟩ := hS'.exists_matrix
  obtain ⟨⟨rfl, h₁⟩, rfl, h₂⟩ := exchange_bricks hab hH hmid hH'' hd hd'
  have unit : ∀ {e : ℤ} {k : ℕ} {s : ℤˣ}, e = 1 ∨ e = -1 → 0 < k → e * k = s → e = s ∧ e * k = s :=
    fun {e k s} he hk h => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> rcases he with rfl | rfl <;>
        simp at h ⊢ <;> omega
  obtain ⟨rfl, h₁⟩ := unit (s := b.reverse.1) he hk (by simp [h₁, Step.reverse])
  obtain ⟨rfl, h₂⟩ := unit (s := a.1) he' hk' h₂
  rw [h₁] at hd
  rw [h₂] at hd'
  have hs : ∀ c g, W c g ∈ specialisable φ := fun c g => by
    rw [hW']
    split_ifs
    exacts [(isSpecialUnit_signedPower (injective_of_ne hφ) _ _).1, zero_mem _]
  have hs' : ∀ g c, W' g c ∈ specialisable φ := fun g c => by
    rw [hW₁']
    split_ifs
    exacts [(isSpecialUnit_signedPower (injective_of_ne hφ) _ _).1, zero_mem _]
  refine ⟨W, W', hW, hW₁, ⟨fun c d => ?_, fun c d hcd x i j hij => ?_, fun c => ?_⟩⟩
  · rw [Matrix.mul_apply]
    exact sum_mem fun g _ => mul_mem (hs c g) (hs' g d)
  · rw [Matrix.mul_apply] at hcd
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcd
    have hg₁ := left_ne_zero_of_mul hg
    have hg₂ := right_ne_zero_of_mul hg
    rw [hW'] at hg₁
    rw [hW₁'] at hg₂
    rw [(ite_ne_right_iff.1 hg₂).1 x, (ite_ne_right_iff.1 hg₁).1 x, Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne, add_zero, add_zero]
    · rintro ⟨⟩
      exact hij ⟨by omega, by omega, rfl⟩
    · rintro ⟨⟩
      exact hij ⟨by omega, by omega, rfl⟩
  rw [← h hd hd' c]
  let F : (Fin 2 → ℤ × ℤ →₀ ℤ) → (Fin 2 → ℤ × ℤ →₀ ℤ) → (List (Colouring m) →₀ K) := fun g d =>
    single (rowPath d [some (.single b), some (.single a)] w.length)
      (specialValue φ (stepWeight (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) c.1 g) *
        specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) g d) *
          rowGauge (φ (X 0) - φ (X 1)) d [some (.single b), some (.single a)] w.length)
  have zero : specialValue φ (0 : RatFunInt 2) = 0 := by simpa using specialValue_algebraMap φ 0
  trans ∑ g, ∑ d, single (rowPath d.1 [some (.single b), some (.single a)] w.length)
    (specialValue φ (W c g) * specialValue φ (W' g d) *
      rowGauge (φ (X 0) - φ (X 1)) d.1 [some (.single b), some (.single a)] w.length)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_apply, specialValue_sum fun g _ => mul_mem (hs c g) (hs' g d), Finset.sum_mul,
      Finsupp.single_finsetSum]
    exact Finset.sum_congr rfl fun g _ => by rw [specialValue_mul (hs c g) (hs' g d)]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) ((sum_moved (a := b.reverse) hd c.2 fun g =>
    ∑ r, if IsHeightFamily H'' (moved g a ((w.length : ℤ) + 1) r) then
      F g (moved g a ((w.length : ℤ) + 1) r) else 0).trans ?_)
  · rcases ite_eq_iff.1 (hW' c g).symm with ⟨hg, e⟩ | ⟨hg, e⟩
    · refine Eq.trans ?_ (if_pos hg).symm
      rw [← e]
      refine (Finset.sum_congr rfl fun d _ => ?_).trans (sum_moved hd' g.2 (F g.1))
      rcases ite_eq_iff.1 (hW₁' g d).symm with ⟨hg', e'⟩ | ⟨hg', e'⟩
      · rw [if_pos hg', ← e']
      · rw [if_neg hg', ← e', zero, mul_zero, zero_mul, Finsupp.single_zero]
    · refine Eq.trans ?_ (if_neg hg).symm
      rw [← e]
      simp only [zero, zero_mul, Finsupp.single_zero, Finset.sum_const_zero]
  · refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · exact Finset.sum_congr rfl fun r _ => if_congr (by simp [hq, exchanged]) rfl rfl
    · simp [hq]

end FoamCat.Sl2
