/-
The fourth moment identity of a list of positive roots and the quartic trace identity of a Lie
algebra with non-degenerate Killing form.
-/
import Canon.Lemmas.LieAlgebra.Classification.QuarticForm
import Canon.Lemmas.LieAlgebra.Classification.RootCoordinates

/-!
# Fourth moments of the roots and the quartic trace identity

For a list `R` of integer vectors (the positive roots of a root system in simple root
coordinates) the identity of moment tensors
`3 q ∑ c_i c_j c_k c_l = 2 p (M_ij M_kl + M_ik M_jl + M_il M_jk)`, `M_ij = ∑ c_i c_j`, is decidable
and, being symmetric, only has to be checked for `i ≤ j ≤ k ≤ l`.  It gives the fourth moment
identity of the linear forms with these coefficients, and so, for a Lie algebra with
non-degenerate Killing form `κ` whose root system has a base with the given Cartan matrix, the
identity `tr ((ad x) ^ 4) = (p / q) * κ (x, x) ^ 2`.

## Main results

* `CartanMatrix.HasFourthMoment`: the identity of moment tensors at four indices.
* `CartanMatrix.sum_map_coordForm_eq`: the identity for the linear forms.
* `LieAlgebra.IsKilling.trace_ad_pow_four_eq_of_isPositiveRootList`: the quartic trace identity.
-/

open Function

namespace CartanMatrix

variable {n : ℕ}

/-- The second moment of a list of integer vectors. -/
def secondMoment (R : List (Fin n → ℤ)) (i j : Fin n) : ℤ :=
  (R.map fun c => c i * c j).sum

/-- The fourth moment of a list of integer vectors. -/
def fourthMoment (R : List (Fin n → ℤ)) (i j k l : Fin n) : ℤ :=
  (R.map fun c => c i * c j * c k * c l).sum

/-- The fourth moment identity of a list of positive roots: the fourth moment of the roots is
`p / (3 q)` times the sum of the three products of second moments of the roots (the roots being
the elements of the list and their negatives). -/
def HasFourthMoment (R : List (Fin n → ℤ)) (p q : ℤ) (i j k l : Fin n) : Prop :=
  3 * q * fourthMoment R i j k l = 2 * p * (secondMoment R i j * secondMoment R k l +
    secondMoment R i k * secondMoment R j l + secondMoment R i l * secondMoment R j k)

instance (R : List (Fin n → ℤ)) (p q : ℤ) (i j k l : Fin n) :
    Decidable (HasFourthMoment R p q i j k l) :=
  inferInstanceAs (Decidable (_ = _))

/-- The second moment is symmetric. -/
theorem secondMoment_comm (R : List (Fin n → ℤ)) (i j : Fin n) :
    secondMoment R i j = secondMoment R j i := by
  simp only [secondMoment, mul_comm]

/-- The fourth moment is symmetric in its first two indices. -/
theorem fourthMoment_swap₀₁ (R : List (Fin n → ℤ)) (i j k l : Fin n) :
    fourthMoment R i j k l = fourthMoment R j i k l := by
  unfold fourthMoment
  congr 2
  funext c
  ring

/-- The fourth moment is symmetric in its middle indices. -/
theorem fourthMoment_swap₁₂ (R : List (Fin n → ℤ)) (i j k l : Fin n) :
    fourthMoment R i j k l = fourthMoment R i k j l := by
  unfold fourthMoment
  congr 2
  funext c
  ring

/-- The fourth moment is symmetric in its last two indices. -/
theorem fourthMoment_swap₂₃ (R : List (Fin n → ℤ)) (i j k l : Fin n) :
    fourthMoment R i j k l = fourthMoment R i j l k := by
  unfold fourthMoment
  congr 2
  funext c
  ring

/-- A relation in four indices that is symmetric under the exchange of adjacent indices holds
as soon as it holds for increasing indices. -/
theorem forall_of_forall_le {α : Type*} [LinearOrder α] {P : α → α → α → α → Prop}
    (h₀₁ : ∀ i j k l, P i j k l → P j i k l) (h₁₂ : ∀ i j k l, P i j k l → P i k j l)
    (h₂₃ : ∀ i j k l, P i j k l → P i j l k)
    (h : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → P i j k l) (i j k l : α) : P i j k l := by
  have step1 : ∀ i j k l, j ≤ k → k ≤ l → P i j k l := by
    intro i j k l hjk hkl
    rcases le_total i j with hij | hij
    · exact h i j k l hij hjk hkl
    rcases le_total i k with hik | hik
    · exact h₀₁ _ _ _ _ (h j i k l hij hik hkl)
    rcases le_total i l with hil | hil
    · exact h₀₁ _ _ _ _ (h₁₂ _ _ _ _ (h j k i l hjk hik hil))
    · exact h₀₁ _ _ _ _ (h₁₂ _ _ _ _ (h₂₃ _ _ _ _ (h j k l i hjk hkl hil)))
  have step2 : ∀ i j k l, k ≤ l → P i j k l := by
    intro i j k l hkl
    rcases le_total j k with hjk | hjk
    · exact step1 i j k l hjk hkl
    rcases le_total j l with hjl | hjl
    · exact h₁₂ _ _ _ _ (step1 i k j l hjk hjl)
    · exact h₁₂ _ _ _ _ (h₂₃ _ _ _ _ (step1 i k l j hkl hjl))
  rcases le_total k l with hkl | hkl
  · exact step2 i j k l hkl
  · exact h₂₃ _ _ _ _ (step2 i j l k hkl)

/-- The fourth moment identity holds for all indices as soon as it holds for increasing ones. -/
theorem hasFourthMoment_of_forall_le {R : List (Fin n → ℤ)} {p q : ℤ}
    (h : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → HasFourthMoment R p q i j k l) (i j k l : Fin n) :
    HasFourthMoment R p q i j k l := by
  refine forall_of_forall_le ?_ ?_ ?_ h i j k l
  · intro i j k l hP
    unfold HasFourthMoment at hP ⊢
    rw [← fourthMoment_swap₀₁, secondMoment_comm R j i]
    linear_combination hP
  · intro i j k l hP
    unfold HasFourthMoment at hP ⊢
    rw [← fourthMoment_swap₁₂, secondMoment_comm R k j]
    linear_combination hP
  · intro i j k l hP
    unfold HasFourthMoment at hP ⊢
    rw [← fourthMoment_swap₂₃, secondMoment_comm R l k]
    linear_combination hP

section algebra

variable {K : Type*} [CommRing K]

/-- The linear form on `Fin n → K` with integer coefficients `c`. -/
def coordForm (c : Fin n → ℤ) (s : Fin n → K) : K :=
  ∑ j, (c j : K) * s j

/-- A product of two double sums as a fourfold sum. -/
theorem sum_sum_mul_sum_sum (f g : Fin n → Fin n → K) :
    (∑ i, ∑ j, f i j) * (∑ k, ∑ l, g k l) = ∑ i, ∑ j, ∑ k, ∑ l, f i j * g k l := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- The sum over a list of products of two linear forms, through the second moments. -/
theorem sum_map_coordForm_mul (R : List (Fin n → ℤ)) (s s' : Fin n → K) :
    (R.map fun c => coordForm c s * coordForm c s').sum =
      ∑ i, ∑ j, (secondMoment R i j : K) * (s i * s' j) := by
  induction R with
  | nil => simp [secondMoment]
  | cons c R ih =>
    have hc : coordForm c s * coordForm c s' =
        ∑ i, ∑ j, ((c i * c j : ℤ) : K) * (s i * s' j) := by
      rw [coordForm, coordForm, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        push_cast
        ring
    simp only [List.map_cons, List.sum_cons, secondMoment, Int.cast_add, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih, hc]

/-- The sum over a list of products of four linear forms, through the fourth moments. -/
theorem sum_map_coordForm_mul₄ (R : List (Fin n → ℤ)) (t₀ t₁ t₂ t₃ : Fin n → K) :
    (R.map fun c => coordForm c t₀ * coordForm c t₁ * (coordForm c t₂ * coordForm c t₃)).sum =
      ∑ i, ∑ j, ∑ k, ∑ l, (fourthMoment R i j k l : K) * (t₀ i * t₁ j * (t₂ k * t₃ l)) := by
  induction R with
  | nil => simp [fourthMoment]
  | cons c R ih =>
    have hc : coordForm c t₀ * coordForm c t₁ * (coordForm c t₂ * coordForm c t₃) =
        ∑ i, ∑ j, ∑ k, ∑ l,
          ((c i * c j * c k * c l : ℤ) : K) * (t₀ i * t₁ j * (t₂ k * t₃ l)) := by
      rw [coordForm, coordForm, coordForm, coordForm, Finset.sum_mul_sum, Finset.sum_mul_sum,
        sum_sum_mul_sum_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          push_cast
          ring
    simp only [List.map_cons, List.sum_cons, fourthMoment, Int.cast_add, add_mul,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih, hc]

/-- The fourth moment identity for the linear forms of a list of integer vectors, from the
identity of the moment tensors. -/
theorem sum_map_coordForm_eq {R : List (Fin n → ℤ)} {p q : ℤ}
    (h : ∀ i j k l, HasFourthMoment R p q i j k l) (t₀ t₁ t₂ t₃ : Fin n → K) :
    3 * (q : K) *
        (R.map fun c => coordForm c t₀ * coordForm c t₁ * (coordForm c t₂ * coordForm c t₃)).sum =
      2 * (p : K) *
        ((R.map fun c => coordForm c t₀ * coordForm c t₁).sum *
            (R.map fun c => coordForm c t₂ * coordForm c t₃).sum +
          (R.map fun c => coordForm c t₀ * coordForm c t₂).sum *
            (R.map fun c => coordForm c t₁ * coordForm c t₃).sum +
          (R.map fun c => coordForm c t₀ * coordForm c t₃).sum *
            (R.map fun c => coordForm c t₂ * coordForm c t₁).sum) := by
  simp only [sum_map_coordForm_mul₄, sum_map_coordForm_mul, sum_sum_mul_sum_sum]
  have e2 : ∑ i, ∑ k, ∑ j, ∑ l, (secondMoment R i k : K) * (t₀ i * t₂ k) *
      ((secondMoment R j l : K) * (t₁ j * t₃ l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (secondMoment R i k : K) * (t₀ i * t₂ k) *
      ((secondMoment R j l : K) * (t₁ j * t₃ l)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have e3 : ∑ i, ∑ l, ∑ k, ∑ j, (secondMoment R i l : K) * (t₀ i * t₃ l) *
      ((secondMoment R k j : K) * (t₂ k * t₁ j)) =
      ∑ i, ∑ j, ∑ k, ∑ l, (secondMoment R i l : K) * (t₀ i * t₃ l) *
      ((secondMoment R k j : K) * (t₂ k * t₁ j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  rw [e2, e3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hP := congrArg (Int.cast : ℤ → K) (h i j k l)
  rw [secondMoment_comm R j k] at hP
  push_cast at hP
  linear_combination (t₀ i * t₁ j * (t₂ k * t₃ l)) * hP

end algebra

end CartanMatrix

namespace LieAlgebra.IsKilling

open CartanMatrix LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The quartic trace identity `tr ((ad x) ^ 4) = (p / q) * κ (x, x) ^ 2` of a Lie algebra with
non-degenerate Killing form `κ`, from a list of positive roots for the Cartan matrix of a base of
its root system and the fourth moment identity of the list. -/
theorem trace_ad_pow_four_eq_of_isPositiveRootList {n : ℕ} (b : (rootSystem H).Base)
    (e : b.support ≃ Fin n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.reindex e e = A) {R : List (Fin n → ℤ)}
    (hR : IsPositiveRootList A R) {p q : ℤ} (hq : q ≠ 0)
    (hmom : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → HasFourthMoment R p q i j k l) (x : L) :
    LinearMap.trace K L (ad K L x ^ 4) = (p / q : K) * killingForm K L x x ^ 2 := by
  refine trace_ad_pow_four_eq_of_sum_root (H := H) _ (fun h => ?_) x
  -- the values of the simple roots on the four elements of the Cartan subalgebra
  let t : Fin 4 → Fin n → K := fun a j => (rootSystem H).root (e.symm j) (h a)
  have hsum : ∀ g : Module.Dual K H → K, ∑ α ∈ H.root, g (α : Weight K H L).toLinear =
      (R.map fun c => g (b.rootCombination e c) + g (-b.rootCombination e c)).sum := by
    intro g
    rw [← b.sum_root_eq_sum_map e hA hR g, ← Finset.sum_coe_sort]
    rfl
  have hval : ∀ (c : Fin n → ℤ) (a : Fin 4),
      b.rootCombination e c (h a) = coordForm c (t a) := by
    intro c a
    simp only [RootPairing.Base.rootCombination, LinearMap.sum_apply, LinearMap.smul_apply,
      zsmul_eq_mul, coordForm, t]
  have h4 : ∑ α ∈ H.root, ∏ i, α (h i) = 2 * (R.map fun c =>
      coordForm c (t 0) * coordForm c (t 1) * (coordForm c (t 2) * coordForm c (t 3))).sum := by
    refine (hsum fun φ => ∏ i, φ (h i)).trans ?_
    rw [← List.sum_map_mul_left]
    congr 2
    funext c
    simp only [Fin.prod_univ_four, LinearMap.neg_apply, hval]
    ring
  have h2 : ∀ a a' : Fin 4, ∑ α ∈ H.root, α (h a) * α (h a') =
      2 * (R.map fun c => coordForm c (t a) * coordForm c (t a')).sum := by
    intro a a'
    refine (hsum fun φ => φ (h a) * φ (h a')).trans ?_
    rw [← List.sum_map_mul_left]
    congr 2
    funext c
    simp only [LinearMap.neg_apply, hval]
    ring
  have hq' : (q : K) ≠ 0 := Int.cast_ne_zero.mpr hq
  have key := sum_map_coordForm_eq (K := K) (hasFourthMoment_of_forall_le hmom)
    (t 0) (t 1) (t 2) (t 3)
  rw [h4, h2, h2, h2, h2, h2, h2, div_div, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hq' three_ne_zero)]
  linear_combination 2 * key

end LieAlgebra.IsKilling
