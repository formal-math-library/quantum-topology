/-
Exponentials of locally nilpotent endomorphisms of tensor products.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Exponentials on tensor products

The exponential of a sum of commuting locally nilpotent endomorphisms is the composite of their
exponentials.  So the exponential of a sum of endomorphisms of the factors of a tensor product is
the tensor product of their exponentials.

## Main results

* `LaszloLoops.locExp_add_apply`: sums of commuting endomorphisms.
* `LaszloLoops.map_locExp`, `LaszloLoops.locExp_bilin`: linear and bilinear maps.
* `LaszloLoops.locExp_sum_factorMap_tprod`: endomorphisms of the factors of a tensor product.
-/

noncomputable section

open scoped TensorProduct
open Module.End CFT

namespace LaszloLoops

section Add

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- The exponential of a sum of commuting locally nilpotent endomorphisms. -/
theorem locExp_add_apply {A B : Module.End k V} (h : Commute A B) (hA : ∀ v, ∃ n, (A ^ n) v = 0)
    (hB : ∀ v, ∃ n, (B ^ n) v = 0) (hAB : ∀ v, ∃ n, ((A + B) ^ n) v = 0) (v : V) :
    locExp (A + B) hAB v = locExp A hA (locExp B hB v) := by
  obtain ⟨q, hq⟩ := hB v
  choose n hn using fun j : ℕ => hA ((B ^ j) v)
  obtain ⟨r, hr⟩ := hAB v
  set p := (Finset.range q).sup n
  set I := max (p + q) r
  have hkill : ∀ i j : ℕ, I ≤ i + j → (A ^ i) ((B ^ j) v) = 0 := by
    intro i j hij
    rcases lt_or_ge j q with hj | hj
    · have h1 : n j ≤ p := Finset.le_sup (Finset.mem_range.2 hj)
      have h2 : p + q ≤ I := le_max_left _ _
      exact pow_map_zero_of_le (by omega) (hn j)
    · rw [pow_map_zero_of_le hj hq, map_zero]
  have hAI : (A ^ I) (truncExp B I v) = 0 := by
    rw [truncExp_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, hkill I j (Nat.le_add_right _ _), smul_zero]
  have hqI : q ≤ I := (Nat.le_add_left _ _).trans (le_max_left _ _)
  rw [locExp_apply_eq_truncExp hAB hr (le_max_right _ _), locExp_apply_eq_truncExp hB hq hqI,
    locExp_apply_eq_truncExp hA hAI le_rfl, truncExp_apply, truncExp_apply]
  have key := Finset.sum_range_sum_range_sub_mem (⊥ : Submodule k V)
    (fun i j => ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) • (A ^ i) ((B ^ j) v)) I
    fun i j _ _ hij => by rw [hkill i j hij, smul_zero]; exact zero_mem _
  rw [Submodule.mem_bot, sub_eq_zero] at key
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (key.symm.trans
    (Finset.sum_congr rfl fun i _ => ?_))
  · rw [h.add_pow', LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [LinearMap.smul_apply, Module.End.mul_apply, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_factorial_mul_choose (Finset.HasAntidiagonal.mem_antidiagonal.1 hij)]
  · rw [truncExp_apply, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_smul]

omit [CharZero k] in
/-- Exponentials of equal endomorphisms are equal. -/
theorem locExp_congr {A B : Module.End k V} (h : A = B) (hA : ∀ v, ∃ n, (A ^ n) v = 0)
    (hB : ∀ v, ∃ n, (B ^ n) v = 0) : locExp A hA = locExp B hB := by
  subst h
  rfl

end Add

section Maps

variable {k V W A : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup A] [Module k A]

omit [CharZero k] in
/-- A map that intertwines endomorphisms intertwines their exponentials. -/
theorem map_locExp (G : V →ₗ[k] W) {D : Module.End k V} {D' : Module.End k W}
    (h : ∀ v, G (D v) = D' (G v)) (hD : ∀ v, ∃ n, (D ^ n) v = 0) (hD' : ∀ w, ∃ n, (D' ^ n) w = 0)
    (v : V) : G (locExp D hD v) = locExp D' hD' (G v) := by
  have hpow : ∀ n, G ((D ^ n) v) = (D' ^ n) (G v) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, h, ih, Module.End.mul_apply]
  obtain ⟨n, hn⟩ := hD v
  rw [locExp_apply_eq_truncExp hD hn le_rfl,
    locExp_apply_eq_truncExp hD' (by rw [← hpow, hn, map_zero]) le_rfl, truncExp_apply,
    truncExp_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hpow]

/-- The exponential of an endomorphism that acts on products by the rule of Leibniz. -/
theorem locExp_bilin (B : A →ₗ[k] V →ₗ[k] W) {DA : Module.End k A} {DV : Module.End k V}
    {DW : Module.End k W} (h : ∀ a v, DW (B a v) = B (DA a) v + B a (DV v))
    (hA : ∀ a, ∃ n, (DA ^ n) a = 0) (hV : ∀ v, ∃ n, (DV ^ n) v = 0)
    (hW : ∀ w, ∃ n, (DW ^ n) w = 0) (a : A) (v : V) :
    locExp DW hW (B a v) = B (locExp DA hA a) (locExp DV hV v) := by
  obtain ⟨p, hp⟩ := hA a
  obtain ⟨q, hq⟩ := hV v
  obtain ⟨r, hr⟩ := hW (B a v)
  set I := max (p + q) r
  have hI : p + q ≤ I := le_max_left _ _
  have key := truncExp_bilin_sub_mem B h a v ⊥ I fun i j hij => by
    rcases le_or_gt p i with hi | hi
    · rw [pow_map_zero_of_le hi hp, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    · rw [pow_map_zero_of_le (show q ≤ j by omega) hq, map_zero]
      exact zero_mem _
  rw [Submodule.mem_bot, sub_eq_zero] at key
  rw [locExp_apply_eq_truncExp hA hp (show p ≤ I by omega),
    locExp_apply_eq_truncExp hV hq (show q ≤ I by omega),
    locExp_apply_eq_truncExp hW hr (le_max_right _ _), key]

omit [CharZero k] in
/-- A form killed by an endomorphism is kept by its exponential. -/
theorem apply_locExp_eq {ψ : Module.Dual k V} {D : Module.End k V}
    (hD : ∀ v, ∃ n, (D ^ n) v = 0) (h : ∀ v, ψ (D v) = 0) (v : V) : ψ (locExp D hD v) = ψ v := by
  obtain ⟨n, hn⟩ := hD v
  rw [locExp_apply_eq_truncExp hD hn (Nat.le_succ n), truncExp_apply, map_sum,
    Finset.sum_range_succ']
  simp [pow_succ', h]

end Maps

section Tensor

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)]

/-- The exponential of an endomorphism of one factor on a pure tensor. -/
theorem locExp_factorMap_tprod {i : ι} {D : Module.End ℂ (H i)} (hD : ∀ v, ∃ n, (D ^ n) v = 0)
    (hD' : ∀ v, ∃ n, (factorMap H i D ^ n) v = 0) (v : ∀ i, H i) :
    locExp (factorMap H i D) hD' (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v i (locExp D hD (v i))) := by
  obtain ⟨n, hn⟩ := hD (v i)
  obtain ⟨m, hm⟩ := hD' (PiTensorProduct.tprod ℂ v)
  rw [locExp_apply_eq_truncExp hD' hm (le_max_right n m),
    locExp_apply_eq_truncExp hD hn (le_max_left n m), truncExp_apply, truncExp_apply]
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [factorMap_pow, factorMap_tprod, MultilinearMap.map_update_smul]

/-- **The exponential of a sum of endomorphisms of the factors of a tensor product** is the tensor
product of the exponentials. -/
theorem locExp_sum_factorMap_tprod [Fintype ι] {D : ∀ i, Module.End ℂ (H i)}
    (hD : ∀ i v, ∃ n, (D i ^ n) v = 0)
    (hsum : ∀ v, ∃ n, ((∑ i, factorMap H i (D i)) ^ n) v = 0) (v : ∀ i, H i) :
    locExp (∑ i, factorMap H i (D i)) hsum (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun i => locExp (D i) (hD i) (v i) := by
  have hcomm : ∀ i j, Commute (factorMap H i (D i)) (factorMap H j (D j)) := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact Commute.refl _
    · exact factorMap_commute h _ _
  have hs : ∀ (s : Finset ι) w, ∃ n, ((∑ i ∈ s, factorMap H i (D i)) ^ n) w = 0 := fun s w =>
    Propagation.exists_pow_sum_eq_zero s _ hcomm w fun i _ => exists_factorMap_pow_eq_zero (hD i) w
  suffices key : ∀ s : Finset ι, locExp (∑ i ∈ s, factorMap H i (D i)) (hs s)
      (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ fun i => if i ∈ s then locExp (D i) (hD i) (v i) else v i by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [locExp_apply_eq_truncExp (hs ∅) (N := 1) (by simp) le_rfl, truncExp_apply]
    simp
  | insert a s ha ih =>
    have hadd := Finset.sum_insert (f := fun i => factorMap H i (D i)) ha
    have hw : ∀ w, ∃ n, ((factorMap H a (D a) + ∑ i ∈ s, factorMap H i (D i)) ^ n) w = 0 :=
      hadd ▸ hs (insert a s)
    rw [locExp_congr hadd (hs _) hw, locExp_add_apply (Commute.sum_right _ _ _ fun i _ => hcomm a i)
      (exists_factorMap_pow_eq_zero (hD a)) (hs s), ih, locExp_factorMap_tprod (hD a)]
    refine congrArg _ (funext fun i => ?_)
    rcases eq_or_ne i a with rfl | hi
    · simp [ha]
    · simp [hi]

end Tensor

end LaszloLoops
