/-
The strong Kirby levels of `sl₂` among the twelfth roots of unity.
-/
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.Colour
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.ColourExpansion
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.CycleParity
import Canon.Lemmas.FurtherTheory.Sl2LevelThree.GaussSum
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Lemmas.QuantumInvariant.LevelOne
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Knot.LinkingInertia
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Twelfth roots of unity as levels of `sl₂`

Let `ζ ^ 12 = 1` and `ζ ^ 4 ≠ 1`.  The invariant at `ζ` of a closed braid with linking matrix
`B`, coloured by the Kirby colour of `sl₂`, is `4 ^ m` times the Gauss sum of `(ζ ^ 3) ^ (x B x)`
over the vectors `x` modulo `2` (`FurtherTheory.Sl2LevelThree.kirbyValue_eq`).  A handle slide is
a congruence of linking matrices, so `ζ` is a strong Kirby level when moreover `ζ ^ 3 ≠ -1`
(`FurtherTheory.Sl2LevelThree.isStrongKirbyLevel_sl2_of_pow_twelve`).
-/

noncomputable section

open scoped Manifold Matrix
open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue
open ReshetikhinTuraev WRT WRT.Lie

namespace FurtherTheory.Sl2LevelThree

variable {t : ℂˣ} (h12 : (t : ℂ) ^ 12 = 1) (h4 : (t : ℂ) ^ 4 ≠ 1)

include h12 h4 in
/-- The geometric sum in `t ^ 4` has period three. -/
theorem sum_pow_four (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((t : ℂ) ^ 4) ^ j =
      if k % 3 = 0 then 1 else if k % 3 = 1 then 1 + (t : ℂ) ^ 4 else 0 := by
  have h8 := pow_eight_add_pow_four_add_one h12 h4
  have h3 : ((t : ℂ) ^ 4) ^ 3 = 1 := by rw [← pow_mul, h12]
  induction k with
  | zero => simp
  | succ k ih =>
    have hper : ((t : ℂ) ^ 4) ^ (k + 1) = ((t : ℂ) ^ 4) ^ ((k + 1) % 3) := by
      conv_lhs => rw [← Nat.mod_add_div (k + 1) 3, pow_add, pow_mul, h3, one_pow, mul_one]
    rw [Finset.sum_range_succ, ih, hper]
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
    · rw [if_pos h, if_neg (by omega), if_pos (show (k + 1) % 3 = 1 by omega),
        show (k + 1) % 3 = 1 by omega, pow_one]
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega),
        show (k + 1) % 3 = 2 by omega]
      linear_combination h8
    · rw [if_neg (by omega), if_neg (by omega), if_pos (show (k + 1) % 3 = 0 by omega),
        show (k + 1) % 3 = 0 by omega, pow_zero, zero_add]

include h12 h4 in
/-- The square of the quantum dimension `[k + 1]` at `t`. -/
theorem qdim_mul_self (k : ℕ) : qdim t k * qdim t k = if k % 3 = 2 then 0 else 1 := by
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  have hq : qdim t k =
      ((t : ℂ) ^ (2 * k))⁻¹ * ∑ j ∈ Finset.range (k + 1), ((t : ℂ) ^ 4) ^ j := by
    rw [qdim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← zpow_natCast (t : ℂ) (2 * k), ← zpow_natCast (t : ℂ) (4 * j), ← zpow_neg,
      ← zpow_add₀ ht]
    congr 1
    push_cast
    ring
  have h3 : ((t : ℂ) ^ 4) ^ 3 = 1 := by rw [← pow_mul, h12]
  have hden : (t : ℂ) ^ (2 * k) * (t : ℂ) ^ (2 * k) = ((t : ℂ) ^ 4) ^ (k % 3) := by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by ring, pow_mul]
    conv_lhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, h3, one_pow, mul_one]
  rw [hq, sum_pow_four h12 h4, mul_mul_mul_comm, ← mul_inv, hden]
  have h8 := pow_eight_add_pow_four_add_one h12 h4
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;>
    simp only [h] <;> norm_num
  field_simp
  linear_combination h8

include h12 h4 in
/-- Over the box `0, …, 11` the squares of the quantum dimensions of either parity add up to
four. -/
theorem sum_qdim_mul_self (p : ZMod 2) :
    (∑ k ∈ Finset.range 12, if ((k : ℕ) : ZMod 2) = p then qdim t k * qdim t k else 0) = 4 := by
  simp only [qdim_mul_self h12 h4]
  have hp : ∀ q : ZMod 2, ((Finset.range 12).filter fun k : ℕ =>
      (k : ZMod 2) = q ∧ k % 3 ≠ 2).card = 4 := by decide
  rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, ← hp p, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k : ZMod 2) = p <;> by_cases h' : k % 3 = 2 <;> simp [h, h']

include h12 h4 in
/-- The box of the Kirby colour is `0, …, 11`. -/
theorem mem_box_iff (μ : Fin 1 → ℤ) :
    μ ∈ IsStrongKirbyLevel.box (typeA 1) (t : ℂ) ↔ 0 ≤ μ 0 ∧ μ 0 < 12 := by
  have hord : orderOf ((t : ℂ) ^ 4) = 3 :=
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    orderOf_eq_prime (by rw [← pow_mul, h12]) h4
  have h2 : 2 * (typeA 1).index = 4 := by rw [QuantumInvariant.index_typeA_one]; rfl
  simp only [IsStrongKirbyLevel.box, Set.mem_ofPred_eq, Fin.forall_fin_one]
  rw [h2, zpow_ofNat, hord, QuantumInvariant.index_typeA_one]
  norm_num

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The weights of a sum of highest weight modules are natural numbers. -/
theorem exists_natCast_eq (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col) {μ : Fin 1 → ℤ}
    (hμ : μ ∈ Set.range col) : μ = fun _ => (((μ 0).toNat : ℕ) : ℤ) := by
  obtain ⟨b, rfl⟩ := hμ
  funext i
  rw [Subsingleton.elim i 0, Int.toNat_of_nonneg (hρ.nonneg (fun k hk =>
    pow_index_pow_ne_one (typeA 1) ratParam (isFiniteType_typeA 1) not_isOfFinOrder_varUnit k hk)
    b 0)]

include h12 h4 in
/-- **The invariant at `t` by parities.**  With colours whose coefficients at the weights of the
module have values at `t`, the invariant of a closed braid is the sum, over the parities `x` of
the components, of `(t ^ 3) ^ (x B x)` times the products of the colours' sums of that parity. -/
theorem hasValue_braidValue_sum (hρ : IsHighestWeightSum (typeA 1) ratParam ρ col)
    (hw₀ : (typeA 1).IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ω : Component w → (Fin 1 → ℤ) → RatFunc ℂ) (a : Component w → (Fin 1 → ℤ) → ℂ)
    (hω : ∀ k, ∀ μ ∈ Set.range col, HasValue t (ω k μ) (a k μ)) :
    HasValue t (braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w ω)
      (∑ x : Component w → ZMod 2,
        ((t : ℂ) ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
            (linkingMatrix w).mulVec fun c => ((x c).val : ℤ)) *
          ∏ k, ∑ μ ∈ Finset.univ.image col,
            if (((μ 0).toNat : ℕ) : ZMod 2) = x k then a k μ * qdim t (μ 0).toNat else 0) := by
  classical
  set B := Finset.univ.image col with hB
  have hBcol : ∀ μ ∈ B, μ ∈ Set.range col := fun μ hμ => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hμ
    exact ⟨b, rfl⟩
  rw [braidValue_eq_sum_colours ρ B fun b => Finset.mem_image_of_mem col (Finset.mem_univ b)]
  have hrhs : (∑ x : Component w → ZMod 2,
        ((t : ℂ) ^ 3) ^ ((fun c => ((x c).val : ℤ)) ⬝ᵥ
            (linkingMatrix w).mulVec fun c => ((x c).val : ℤ)) *
          ∏ k, ∑ μ ∈ B,
            if (((μ 0).toNat : ℕ) : ZMod 2) = x k then a k μ * qdim t (μ 0).toNat else 0) =
      ∑ μ : Component w → B, (∏ k, a k (μ k)) *
        ((∏ k, qdim t ((μ k : Fin 1 → ℤ) 0).toNat) * ((t : ℂ) ^ 3) ^ linkForm w fun k =>
          ((((μ k : Fin 1 → ℤ) 0).toNat % 2 : ℕ) : ℤ)) := by
    have hprod : ∀ x : Component w → ZMod 2, (∏ k, ∑ μ ∈ B,
        if (((μ 0).toNat : ℕ) : ZMod 2) = x k then a k μ * qdim t (μ 0).toNat else 0) =
        ∑ μ : Component w → B, if (fun k => ((((μ k : Fin 1 → ℤ) 0).toNat : ℕ) : ZMod 2)) = x then
          ∏ k, a k (μ k) * qdim t ((μ k : Fin 1 → ℤ) 0).toNat else 0 := fun x => by
      rw [Finset.prod_congr rfl fun k _ => (Finset.sum_coe_sort B _).symm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, forall_true_left, funext_iff]
    simp only [hprod, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.prod_mul_distrib]
    have hform : (fun c => ((((((μ c : Fin 1 → ℤ) 0).toNat : ℕ) : ZMod 2)).val : ℤ)) =
        fun c => ((((μ c : Fin 1 → ℤ) 0).toNat % 2 : ℕ) : ℤ) := funext fun c => by
      rw [ZMod.val_natCast]
    rw [hform, show ∀ u : Component w → ℤ, u ⬝ᵥ (linkingMatrix w).mulVec u = linkForm w u from
      fun u => by
        simp only [linkForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring]
    ring
  rw [hrhs]
  refine HasValue.sum _ fun μ _ => (HasValue.prod _ fun k _ => hω k _ (hBcol _ (μ k).2)).mul ?_
  have hμ : ∀ k, (μ k : Fin 1 → ℤ) = fun _ => ((((μ k : Fin 1 → ℤ) 0).toNat : ℕ) : ℤ) :=
    fun k => exists_natCast_eq hρ (hBcol _ (μ k).2)
  have hpar : ∀ c, Odd (((Finset.univ.filter fun a => Component.mk w a = c).card : ℤ) +
      linkingMatrix w c c) := fun c => by
    have h := even_linkingMatrix_self_add_card w c
    rw [Int.even_iff] at h
    rw [Int.odd_iff]
    omega
  have h := hasValue_braidValue h12 h4 hρ hw₀ w hpar (fun k => ((μ k : Fin 1 → ℤ) 0).toNat)
    fun k => hμ k ▸ hBcol _ (μ k).2
  have hcolours : colours (w := w) (fun k => ((μ k : Fin 1 → ℤ) 0).toNat) =
      fun k ν => if (μ k : Fin 1 → ℤ) = ν then 1 else 0 := by
    funext k ν
    rw [colours, ← hμ k]
  rw [hcolours] at h
  exact h

include h12 h4 in
/-- The value at `t` of the Kirby colour. -/
theorem hasValue_kirbyColor (h : IsColourModule (typeA 1) (t : ℂ) ρ col w₀) (μ : Fin 1 → ℤ) :
    HasValue t (IsStrongKirbyLevel.kirbyColor (typeA 1) (t : ℂ) ρ col μ)
      (if 0 ≤ μ 0 ∧ μ 0 < 12 then qdim t (μ 0).toNat else 0) := by
  classical
  unfold IsStrongKirbyLevel.kirbyColor
  by_cases hμ : μ ∈ IsStrongKirbyLevel.box (typeA 1) (t : ℂ)
  · rw [if_pos hμ, if_pos ((mem_box_iff h12 h4 μ).1 hμ)]
    obtain ⟨b, rfl⟩ := h.2.2 hμ
    unfold IsStrongKirbyLevel.quantumDim
    rw [h.1.sum_K_neg_twoRho_sl2 (s := ratParam) not_isOfFinOrder_varUnit b, qdim]
    refine HasValue.sum _ fun j hj => ?_
    rw [Units.val_zpow_eq_zpow_val, Int.toNat_of_nonneg ((mem_box_iff h12 h4 _).1 hμ).1]
    exact HasValue.zpow t _
  · rw [if_neg hμ, if_neg fun h' => hμ ((mem_box_iff h12 h4 μ).2 h')]
    exact HasValue.zero

include h12 h4 in
/-- The part of either parity of the Kirby colour on an unknot with framing zero is four. -/
theorem sum_kirbyColor (h : IsColourModule (typeA 1) (t : ℂ) ρ col w₀) (p : ZMod 2) :
    (∑ μ ∈ Finset.univ.image col,
      if (((μ 0).toNat : ℕ) : ZMod 2) = p then
        (if 0 ≤ μ 0 ∧ μ 0 < 12 then qdim t (μ 0).toNat else 0) * qdim t (μ 0).toNat
      else 0) = 4 := by
  classical
  rw [← sum_qdim_mul_self h12 h4 p]
  refine (Finset.sum_of_injOn (fun k : ℕ => fun _ : Fin 1 => (k : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro k _ l _ hkl
    simpa using congrFun hkl 0
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    rw [Finset.mem_coe, Finset.mem_image]
    obtain ⟨b, hb⟩ := h.2.2 ((mem_box_iff h12 h4 fun _ => (k : ℤ)).2 ⟨Int.natCast_nonneg k,
      show (k : ℤ) < 12 by exact_mod_cast hk⟩)
    exact ⟨b, Finset.mem_univ b, hb⟩
  · intro μ _ hnot
    by_cases hμ : 0 ≤ μ 0 ∧ μ 0 < 12
    · refine absurd ?_ hnot
      refine ⟨(μ 0).toNat, by simp only [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      exact Int.toNat_of_nonneg hμ.1
    · simp [hμ]
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [hk]

include h12 h4 in
/-- **The invariant coloured by the Kirby colour.**  At a twelfth root of unity with fourth
power not one it is `4 ^ m` times the Gauss sum of the linking matrix. -/
theorem kirbyValue_eq (h : IsColourModule (typeA 1) (t : ℂ) ρ col w₀) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue (typeA 1) (t : ℂ) ρ col
        (braiding (typeA 1) ratParam ρ ρ w₀) w =
      4 ^ Fintype.card (Component w) * gaussSum ((t : ℂ) ^ 3) (linkingMatrix w) := by
  refine (hasValue_braidValue_sum h12 h4 h.1 h.2.1 w _ _ fun _ μ _ =>
    hasValue_kirbyColor h12 h4 h μ).2.trans ?_
  simp only [sum_kirbyColor h12 h4 h, Finset.prod_const, Finset.card_univ]
  rw [gaussSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

include h12 h4 in
/-- With the Kirby colour on the component `e j` and modules of even highest weights on the
others only the framing of that component is seen. -/
theorem colouredValue_eq (h : IsColourModule (typeA 1) (t : ℂ) ρ col w₀) {n m : ℕ}
    (w : List (Fin (n - 1) × Bool)) {e : Fin m → Component w} (he : Function.Bijective e)
    (j : Fin m) (ν : Fin m → Fin 1 → ℤ) (hν : ∀ a, a ≠ j → ν a ∈ Set.range col ∧ Even (ν a 0)) :
    colouredValue (typeA 1) (t : ℂ) ρ col w₀ w e
        (fun a => if a = j then IsStrongKirbyLevel.kirbyColor (typeA 1) (t : ℂ) ρ col
          else Pi.single (ν a) 1) =
      (∏ a, if a = j then 4 else qdim t (ν a 0).toNat) *
        (1 + ((t : ℂ) ^ 3) ^ linkingMatrix w (e j) (e j)) := by
  classical
  set g := (Equiv.ofBijective e he).symm with hg
  have heg : ∀ k, e (g k) = k := fun k => (Equiv.ofBijective e he).apply_symm_apply k
  have hge : ∀ a, g (e a) = a := fun a => (Equiv.ofBijective e he).symm_apply_apply a
  have hv := hasValue_braidValue_sum h12 h4 h.1 h.2.1 w
    (fun k μ => ∑ a, if e a = k then
      (if a = j then IsStrongKirbyLevel.kirbyColor (typeA 1) (t : ℂ) ρ col
        else Pi.single (ν a) 1) μ else 0)
    (fun k μ => if g k = j then (if 0 ≤ μ 0 ∧ μ 0 < 12 then qdim t (μ 0).toNat else 0)
      else if μ = ν (g k) then 1 else 0)
    fun k μ _ => by
      rw [Finset.sum_eq_single (g k) (fun a _ ha => if_neg fun h' => ha (by rw [← h', hge]))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos (heg k)]
      by_cases hj : g k = j
      · rw [if_pos hj, if_pos hj]
        exact hasValue_kirbyColor h12 h4 h μ
      · rw [if_neg hj, if_neg hj, Pi.single_apply]
        split_ifs
        exacts [HasValue.one, HasValue.zero]
  refine hv.2.trans ?_
  have hS : ∀ k p, (∑ μ ∈ Finset.univ.image col, if (((μ 0).toNat : ℕ) : ZMod 2) = p then
      (if g k = j then (if 0 ≤ μ 0 ∧ μ 0 < 12 then qdim t (μ 0).toNat else 0)
        else if μ = ν (g k) then 1 else 0) * qdim t (μ 0).toNat else 0) =
      if g k = j then 4 else if p = 0 then qdim t (ν (g k) 0).toNat else 0 := by
    intro k p
    by_cases hj : g k = j
    · simp only [if_pos hj]
      exact sum_kirbyColor h12 h4 h p
    · obtain ⟨⟨b, hb⟩, r, hr⟩ := hν _ hj
      simp only [if_neg hj]
      rw [Finset.sum_eq_single (ν (g k)) (fun μ _ hμ => by simp [hμ])
        (fun h' => absurd (hb ▸ Finset.mem_image_of_mem col (Finset.mem_univ b)) h'), if_pos rfl,
        one_mul]
      have hev : (((ν (g k) 0).toNat : ℕ) : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff_even]
        exact Nat.even_iff.2 (by omega)
      rw [hev]
      exact if_congr eq_comm rfl rfl
  simp only [hS]
  rw [← (Equiv.ofBijective e he).symm.prod_comp fun a => if a = j then (4 : ℂ) else
    qdim t (ν a 0).toNat, ← hg]
  have hinj : Function.Injective fun p : ZMod 2 => (Pi.single (e j) p : Component w → ZMod 2) :=
    Pi.single_injective (M := fun _ : Component w => ZMod 2) (e j)
  rw [← Fintype.sum_of_injective _ hinj
    (fun p : ZMod 2 => ((t : ℂ) ^ 3) ^ ((p.val : ℤ) * p.val * linkingMatrix w (e j) (e j)) *
      ∏ k, if g k = j then (4 : ℂ) else qdim t (ν (g k) 0).toNat) _ ?_ ?_]
  · rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
      Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide), ZMod.val_zero, ZMod.val_one]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, one_mul, zpow_zero]
    ring
  · intro x hx
    obtain ⟨k, hk, hxk⟩ : ∃ k, k ≠ e j ∧ x k ≠ 0 := by
      by_contra hne
      push Not at hne
      refine hx ⟨x (e j), funext fun k => ?_⟩
      by_cases hk : k = e j
      · subst hk
        exact Pi.single_eq_same (M := fun _ : Component w => ZMod 2) (e j) (x (e j))
      · exact (Pi.single_eq_of_ne (M := fun _ : Component w => ZMod 2) hk _).trans (hne k hk).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
      rw [if_neg fun h' => hk (by rw [← h', heg]), if_neg hxk]), mul_zero]
  · intro p
    congr 1
    · congr 1
      have hu : (fun c => (((Pi.single (e j) p : Component w → ZMod 2) c).val : ℤ)) =
          Pi.single (e j) (p.val : ℤ) := funext fun c => by
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [hu, Matrix.mulVec_single, single_dotProduct]
      simp
      ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hj : g k = j
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, if_pos (Pi.single_eq_of_ne (fun h' => hj (by rw [h', hge])) _)]

/-- The invariant of a framed link at a twelfth root of unity through its linking matrix. -/
theorem gaussSum_linkingMatrix_eq {J : ℂ} {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (hw : Braid.IsFramedClosure w L e) :
    gaussSum J (linkingMatrix w) = gaussSum J (L.toLink.linkingMatrix L.framing) := by
  rw [← gaussSum_submatrix (linkingMatrix w) (Equiv.ofBijective e hw.bijective)]
  congr 1
  ext a b
  exact (hw.linkingMatrix_apply a b).symm

/-- **Strong Kirby levels of `sl₂` among the twelfth roots of unity.**  A twelfth root of unity
`ζ` with `ζ ^ 4 ≠ 1` and `ζ ^ 3 ≠ -1` is one, `exp (π i / 6)` for instance. -/
theorem isStrongKirbyLevel_sl2_of_pow_twelve {ζ : ℂ} (h12 : ζ ^ 12 = 1) (h4 : ζ ^ 4 ≠ 1)
    (h3 : ζ ^ 3 ≠ -1) : IsStrongKirbyLevel (typeA 1) ζ := by
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, (t : ℂ) = ζ :=
    ⟨Units.mk0 ζ (fun h => by rw [h] at h12; norm_num at h12), rfl⟩
  have hJ : ((t : ℂ) ^ 3) ^ 4 = 1 := by rw [← pow_mul, h12]
  have hJ0 : (t : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ t.ne_zero
  refine isStrongKirbyLevel_iff.2 ⟨QuantumInvariant.isSimple_typeA_one,
    isOfFinOrder_iff_pow_eq_one.2 ⟨12, by norm_num, h12⟩,
    let ⟨N, ρ, col, h⟩ := exists_isColourModule_typeA_one (t : ℂ); ⟨N, ρ, col, [0], h⟩,
    fun N ρ col w₀ h => ⟨?_, ?_, fun n n' m m' w w' L L' e e' hw hw' =>
      ⟨fun hiso => ?_, fun hs => ?_, fun f i j β hs _ hβ => ?_⟩⟩⟩
  · rw [kirbyValue_eq h12 h4 h]
    have : Subsingleton (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) := ⟨by decide⟩
    let : Unique (Component ([(0, true)] : List (Fin (2 - 1) × Bool))) :=
      uniqueOfSubsingleton (Component.mk _ 0)
    have hB : linkingMatrix ([(0, true)] : List (Fin (2 - 1) × Bool)) default default = 1 := by
      show linkingMatrix _ (Component.mk _ 0) (Component.mk _ 0) = _
      decide
    rw [gaussSum_of_unique, hB, zpow_one]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h' => h3 (eq_neg_of_add_eq_zero_right h')
  · rw [kirbyValue_eq h12 h4 h]
    have : Subsingleton (Component ([(0, false)] : List (Fin (2 - 1) × Bool))) := ⟨by decide⟩
    let : Unique (Component ([(0, false)] : List (Fin (2 - 1) × Bool))) :=
      uniqueOfSubsingleton (Component.mk _ 0)
    have hB : linkingMatrix ([(0, false)] : List (Fin (2 - 1) × Bool)) default default = -1 := by
      show linkingMatrix _ (Component.mk _ 0) (Component.mk _ 0) = _
      decide
    rw [gaussSum_of_unique, hB, zpow_neg_one]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h' => h3 ?_
    field_simp at h'
    linear_combination h'
  · rw [kirbyValue_eq h12 h4 h, kirbyValue_eq h12 h4 h, gaussSum_linkingMatrix_eq hw,
      gaussSum_linkingMatrix_eq hw', ← Fintype.card_of_bijective hw.bijective,
      ← Fintype.card_of_bijective hw'.bijective]
    obtain ⟨g, M, hM, hL⟩ := hiso.exists_linkingMatrix_eq_mul_mul_transpose
    rw [hL, gaussSum_mul_mul_transpose hJ
      ((Knot.Link.linkingMatrix_isSymm _ _).submatrix g) hM, gaussSum_submatrix,
      Fintype.card_congr g]
  · rw [kirbyValue_eq h12 h4 h, kirbyValue_eq h12 h4 h, gaussSum_linkingMatrix_eq hw,
      gaussSum_linkingMatrix_eq hw', ← Fintype.card_of_bijective hw.bijective,
      ← Fintype.card_of_bijective hw'.bijective]
    obtain ⟨g, M, hM, hL⟩ := hs.exists_linkingMatrix_eq_mul_mul_transpose
    rw [← gaussSum_submatrix (L'.toLink.linkingMatrix L'.framing) g, hL,
      gaussSum_mul_mul_transpose hJ (Knot.Link.linkingMatrix_isSymm _ _) hM, Fintype.card_congr g]
  · have hν : ∀ a, a ≠ j → (typeA 1).toWeight (β a) ∈ Set.range col ∧
        Even ((typeA 1).toWeight (β a) 0) := fun a ha =>
      ⟨hβ a ha, by rw [toWeight_typeA_one]; exact even_two_mul _⟩
    have hfun : (fun b => if f.symm b = j then
          IsStrongKirbyLevel.kirbyColor (typeA 1) (t : ℂ) ρ col
        else Pi.single ((typeA 1).toWeight (β (f.symm b))) (1 : RatFunc ℂ)) =
        fun b => if b = f j then IsStrongKirbyLevel.kirbyColor (typeA 1) (t : ℂ) ρ col
          else Pi.single ((typeA 1).toWeight (β (f.symm b))) 1 :=
      funext fun b => if_congr (Equiv.symm_apply_eq f) rfl rfl
    have hfr : linkingMatrix w' (e' (f j)) (e' (f j)) = linkingMatrix w (e j) (e j) := by
      have h1 := hw.linkingMatrix_apply j j
      have h2 := hw'.linkingMatrix_apply (f j) (f j)
      simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_true] at h1 h2
      rw [← h1, ← h2, (hs.2.1 j hs.1.symm).2]
    rw [hfun, colouredValue_eq h12 h4 h w hw.bijective j _ hν,
      colouredValue_eq h12 h4 h w' hw'.bijective (f j) _ fun b hb =>
        hν (f.symm b) fun h' => hb ((Equiv.symm_apply_eq f).1 h'), hfr]
    congr 1
    refine Fintype.prod_equiv f _ _ fun a => ?_
    simp [f.injective.eq_iff]

/-- The root `exp (π i / 6)`, a twelfth root of unity over `ξ = exp (2 π i / 3)`, is a strong
Kirby level of `sl₂`. -/
theorem isStrongKirbyLevel_sl2_exp_pi_div_six :
    IsStrongKirbyLevel (typeA 1) (Complex.exp (Real.pi * Complex.I / 6)) := by
  have hp : IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / 6)) 12 := by
    have h := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    convert h using 2
    push_cast
    ring
  refine isStrongKirbyLevel_sl2_of_pow_twelve hp.pow_eq_one
    (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)) fun h3 => ?_
  refine hp.pow_ne_one_of_pos_of_lt (l := 6) (by norm_num) (by norm_num) ?_
  linear_combination (Complex.exp (Real.pi * Complex.I / 6) ^ 3 - 1) * h3

/-- The cube root of unity `i · exp (π i / 6) = exp (2 π i / 3)` is a strong Kirby level of
`sl₂`. -/
theorem isStrongKirbyLevel_sl2_exp_two_pi_div_three :
    IsStrongKirbyLevel (typeA 1) (Complex.exp (2 * Real.pi * Complex.I / 3)) := by
  have hp := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  push_cast at hp
  have h3 := hp.pow_eq_one
  refine isStrongKirbyLevel_sl2_of_pow_twelve ?_ (fun h4 => hp.ne_one (by norm_num) ?_) ?_
  · rw [show 12 = 3 * 4 from rfl, pow_mul, h3, one_pow]
  · rwa [pow_succ, h3, one_mul] at h4
  · rw [h3]
    norm_num

end FurtherTheory.Sl2LevelThree

end
