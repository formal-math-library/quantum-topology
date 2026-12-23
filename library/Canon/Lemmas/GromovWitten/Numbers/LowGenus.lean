/-
The integrals of Chern characters and cotangent line classes in genus zero and one.
-/
import Canon.Lemmas.GromovWitten.Mumford.Insertion

/-!
# Hodge integrals in genus zero and one

The integrals of classes that are pulled back when a point is forgotten satisfy the string and the
dilaton equation, as the numbers `hodgeCharNumber` do.  So they are these numbers as soon as they
are for exponents of at least two and over the smallest spaces `M̄_{0,3}` and `M̄_{1,1}`.  In genus
zero and one the dimension leaves only the integrals over these two spaces.

## Main results

* `GromovWitten.insertedIntegral_snoc_zero`: the string equation.
* `GromovWitten.insertedIntegral_eq_of_two_le`: exponents of at least two are enough.
* `GromovWitten.insertedIntegral_eq_of_genus_le_one`: all integrals in genus zero and one.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset Function

noncomputable section

namespace GromovWitten

variable {M : ModuliIntersectionData.{1}} {y : ℕ → ∀ g n, evenRing (M.space g n)} {g n : ℕ}

/-- The degree of a product of inserted classes and cotangent line classes. -/
theorem isPureDegree_insertedClass
    (hy : ∀ j, IsPureDegree (2 * (2 * j + 1)) (y j g n : ComplexCohomology (M.space g n)))
    (c : Multiset ℕ) (k : Fin n → ℕ) :
    IsPureDegree (2 * ((univ.val.map k).sum + (c.map fun j => 2 * j + 1).sum))
      (insertedClass M y g c k : ComplexCohomology (M.space g n)) := by
  induction c using Multiset.induction_on with
  | empty =>
    simp only [insertedClass, Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.sum_zero,
      add_zero, coe_prod_evenPsi_pow]
    convert isPureDegree_psiProduct M k using 1
    rw [← sum_mul, mul_comm]
    rfl
  | cons p c ih =>
    have : insertedClass M y g (p ::ₘ c) k = y p g n * insertedClass M y g c k := by
      rw [insertedClass, insertedClass, Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    rw [this, MulMemClass.coe_mul]
    convert (hy p).mul ih using 1
    rw [Multiset.map_cons, Multiset.sum_cons]
    ring

variable (hM : M.IsDeligneMumford)
include hM

/-- An integral of the wrong degree vanishes. -/
theorem insertedIntegral_eq_zero (h : 2 < 2 * g + n)
    (hy : ∀ j, IsPureDegree (2 * (2 * j + 1)) (y j g n : ComplexCohomology (M.space g n)))
    (c : Multiset ℕ) (k : Fin n → ℕ)
    (hk : (univ.val.map k).sum + (c.map fun j => 2 * j + 1).sum + 3 ≠ 3 * g + n) :
    insertedIntegral M y g c k = 0 :=
  (integralFacts_of_isDeligneMumford hM).eq_zero h (isPureDegree_insertedClass hy c k) (by omega)

/-- The order of the marked points does not matter. -/
theorem insertedIntegral_comp_perm (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    (hy : ∀ j, evenPullback (M.relabel (g := g) σ).hom (y j g n) = y j g n) (c : Multiset ℕ)
    (k : Fin n → ℕ) : insertedIntegral M y g c (k ∘ σ) = insertedIntegral M y g c k := by
  have hψ : ∀ i, evenPullback (M.relabel (g := g) σ).hom (evenPsi M i) = evenPsi M (σ.symm i) :=
    fun i => Subtype.ext ((psiGluingFacts_of_isDeligneMumford hM).relabel g n h σ i)
  have e : evenPullback (M.relabel (g := g) σ).hom (insertedClass M y g c k) =
      insertedClass M y g c (k ∘ σ) := by
    simp only [insertedClass, map_mul, map_prod, map_pow, evenPullback_prod_map, hψ, hy]
    rw [← Equiv.prod_comp σ fun i => evenPsi M (σ.symm i) ^ k i]
    simp
  rw [insertedIntegral, ← e, insertedIntegral,
    ← (relabelFacts_of_isDeligneMumford hM).integral_relabel g n h σ (insertedClass M y g c k)]
  rfl

/-- **The string equation** with classes inserted. -/
theorem insertedIntegral_snoc_zero (h : 2 < 2 * g + n)
    (hy : ∀ j, evenPullback (M.forget h) (y j g n) = y j g (n + 1)) (c : Multiset ℕ)
    (k : Fin n → ℕ) :
    insertedIntegral M y g c (Fin.snoc k 0 : Fin (n + 1) → ℕ) =
      ∑ j, if k j = 0 then 0 else insertedIntegral M y g c (update k j (k j - 1)) := by
  have := FurtherTheory.isPushforward_psiProduct_snoc_zero hM h k
    ((c.map fun j => y j g n).prod : evenRing (M.space g n))
  rw [sum_mul, map_sum] at this
  rw [insertedIntegral, insertedClass, MulMemClass.coe_mul, coe_prod_evenPsi_pow,
    ← funext fun j => hy j, ← evenPullback_prod_map, coe_evenPullback, ← this]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [zero_mul, map_zero]
  · rw [insertedIntegral, insertedClass, MulMemClass.coe_mul, coe_prod_evenPsi_pow]

/-- **Exponents of at least two are enough**, with the smallest spaces: if the integrals are the
numbers `hodgeCharNumber` for these, they are so for all exponents. -/
theorem insertedIntegral_eq_of_two_le {c : Multiset ℕ} (hy : ∀ j, IsHodgeCharacter M (y j))
    (hr : ∀ n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) j,
      evenPullback (M.relabel (g := g) σ).hom (y j g n) = y j g n)
    (h2 : ∀ n, 2 < 2 * g + n → ∀ k : Fin n → ℕ, (2 * g + n = 3 ∨ ∀ i, 2 ≤ k i) →
      insertedIntegral M y g c k = hodgeCharNumber g c (univ.val.map k))
    (h : 2 < 2 * g + n) (k : Fin n → ℕ) :
    insertedIntegral M y g c k = hodgeCharNumber g c (univ.val.map k) := by
  induction n with
  | zero => exact h2 0 h k (.inr fun i => i.elim0)
  | succ n ih =>
    by_cases hs : 2 < 2 * g + n
    swap
    · exact h2 _ h k (.inl (by omega))
    by_cases hk : ∀ i, 2 ≤ k i
    · exact h2 _ h k (.inr hk)
    push Not at hk
    obtain ⟨i, hi⟩ := hk
    -- the small exponent comes last
    obtain ⟨k', a, ha, hk'⟩ : ∃ (k' : Fin n → ℕ) (a : ℕ), a < 2 ∧
        k ∘ Equiv.swap i (Fin.last n) = (Fin.snoc k' a : Fin (n + 1) → ℕ) :=
      ⟨Fin.init (k ∘ Equiv.swap i (Fin.last n)), k i, hi, by
        conv_lhs => rw [← Fin.snoc_init_self (k ∘ Equiv.swap i (Fin.last n))]
        simp⟩
    have hl : univ.val.map k = a ::ₘ univ.val.map k' := by
      rw [← map_snoc_eq, ← hk', ← Multiset.map_map]
      exact congrArg (Multiset.map k) (congrArg Finset.val (map_univ_equiv (Equiv.swap i _))).symm
    have hc : Multiset.card (univ.val.map k') = n := by simp
    rw [← insertedIntegral_comp_perm hM h (Equiv.swap i (Fin.last n)) (hr _ h _), hk', hl]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rw [insertedIntegral_snoc_zero hM hs fun j => (hy j).forget g n hs, hodgeCharNumber_zero_cons, stringDefect,
        if_neg, if_neg, add_zero, loweredSum, Multiset.map_map]
      · rw [← eq_ratCast (algebraMap ℚ ℂ), map_multiset_sum, Multiset.map_map]
        refine sum_congr rfl fun j _ => ?_
        rw [comp_apply, comp_apply, ← map_update_eq]
        split_ifs
        · exact (map_zero _).symm
        · exact ih hs _
      · rintro ⟨rfl, -, he⟩
        rw [he, Multiset.card_zero] at hc
        omega
      · rintro ⟨rfl, -, he⟩
        rw [he] at hc
        exact absurd hs (by rw [← hc]; decide)
    · rw [insertedIntegral_snoc_one hM hy hs, hodgeCharNumber_one_cons, dilatonDefect, if_neg,
        add_zero, ih hs, hc]
      · push_cast
        rfl
      · rintro ⟨rfl, -, he⟩
        rw [he, Multiset.card_zero] at hc
        omega

/-- **The integrals in genus zero and one** are the numbers `hodgeCharNumber` as soon as the two
integrals over `M̄_{1,1}` are `1/24`. -/
theorem insertedIntegral_eq_of_genus_le_one (hg : g ≤ 1) {c : Multiset ℕ}
    (hy : ∀ j, IsHodgeCharacter M (y j))
    (hr : ∀ n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) j,
      evenPullback (M.relabel (g := g) σ).hom (y j g n) = y j g n)
    (hd : ∀ n, 2 < 2 * g + n → ∀ j,
      IsPureDegree (2 * (2 * j + 1)) (y j g n : ComplexCohomology (M.space g n)))
    (hψ : g = 1 → c = 0 → M.integral 1 1 (M.psiClass 0) = 1 / 24)
    (h1 : g = 1 → c = {0} → M.integral 1 1 (y 0 1 1) = 1 / 24)
    (h : 2 < 2 * g + n) (k : Fin n → ℕ) :
    insertedIntegral M y g c k = hodgeCharNumber g c (univ.val.map k) := by
  refine insertedIntegral_eq_of_two_le hM hy hr (fun m hm k hk => ?_) h k
  by_cases hdim : (univ.val.map k).sum + (c.map fun j => 2 * j + 1).sum + 3 = 3 * g + m
  swap
  · rw [insertedIntegral_eq_zero hM hm (hd m hm) c k hdim, hodgeCharNumber_eq_zero, Rat.cast_zero]
    simpa using hdim
  have hsum : (univ.val.map k).sum = ∑ i, k i := rfl
  rw [hsum] at hdim
  have hs : 2 * g + m = 3 := by
    refine hk.resolve_right fun hk => ?_
    have := card_nsmul_le_sum univ (fun i => k i) 2 fun i _ => hk i
    rw [card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hc := card_le_sum_degree c
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : g = 0 ∧ m = 3 ∨ g = 1 ∧ m = 1 := by omega
  · have hk0 : k = 0 := funext fun j => (sum_eq_zero_iff.1 (by omega : ∑ i, k i = 0)) _ (mem_univ _)
    obtain rfl : c = 0 := Multiset.card_eq_zero.1 (by omega)
    rw [hk0, hodgeCharNumber_zero, psiNumber_zero_three _ (by simp) (by simp), Rat.cast_one,
      ← (integralFacts_of_isDeligneMumford hM).integral_one, insertedIntegral]
    simp [insertedClass]
  · have hk0 : univ.val.map k = {k 0} := rfl
    rw [univ_unique, sum_singleton, Fin.default_eq_zero] at hdim
    rw [insertedIntegral, hk0]
    obtain hc0 | hc0 : Multiset.card c = 0 ∨ Multiset.card c = 1 := by omega
    · obtain rfl := Multiset.card_eq_zero.1 hc0
      have hk1 : k 0 = 1 := by simpa using hdim
      rw [hk1, hodgeCharNumber_zero, psiNumber_one_one, insertedClass]
      simpa [hk1, evenPsi] using hψ rfl rfl
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc0
      rw [Multiset.map_singleton, Multiset.sum_singleton] at hdim
      obtain rfl : a = 0 := by omega
      have h0 : k 0 = 0 := by omega
      have e : hodgeCharNumber 1 {0} {0} = 1 / 24 := by decide +kernel
      rw [h0, e, insertedClass]
      simpa [h0] using h1 rfl rfl

end GromovWitten
