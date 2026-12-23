import Canon.Lemmas.GarsideBaxter.Prefundamental.RootProduct
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystemIdentity
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists

/-!
# Monomials of bounded depth of Kirillov–Reshetikhin modules

Fix the right end of the string. A Kirillov–Reshetikhin module is a subquotient of the tensor
product of two shorter ones, so a monomial that lacks the factor `A` at the split point comes
from the upper part. Hence the products of factors `A⁻¹` of given depth are those of finitely
many modules, however long the string is.

## Main statements

* `GarsideBaxter.exists_add_of_hasTopMonomial_add`.
* `GarsideBaxter.exists_finset_kirillovReshetikhin`.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne

namespace GarsideBaxter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The monomials of a simple module whose top monomial is the product of the top monomials of
two modules are products of monomials of the two. -/
theorem exists_add_of_hasTopMonomial_add (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (V W S : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) S]
    {a b m : I × ℂˣ →₀ ℤ} (hV : HasTopMonomial C q (qCharacter C q V) a)
    (hW : HasTopMonomial C q (qCharacter C q W) b)
    (hS : HasTopMonomial C q (qCharacter C q S) (a + b))
    (hm : (qCharacter C q S).coeff m ≠ 0) :
    ∃ a' b', (qCharacter C q V).coeff a' ≠ 0 ∧ (qCharacter C q W).coeff b' ≠ 0 ∧ m = a' + b' := by
  classical
  obtain ⟨T, hT⟩ := exists_isTensorProduct hC hind hq V W
  have hchar := qCharacter_of_isTensorProduct hC hind hq V W T hT
  have htop : HasTopMonomial C q (qCharacter C q T) (a + b) := hchar ▸ hV.mul hC hq hW
  obtain ⟨N, R, hR, hRm⟩ := exists_simple_subquotient_of_coeff_ne_zero hq T (m := a + b)
    (by rw [htop.1]; exact one_ne_zero)
  have : IsSimpleModule (QuantumAffine C q) ((T.ofQuotient N).ofSubmodule hq R) := hR
  obtain ⟨r, -, -, -, -, -, hr⟩ :=
    exists_highest_hasTopMonomial hC hq ((T.ofQuotient N).ofSubmodule hq R)
  obtain rfl : a + b = r := htop.eq_of_coeff_ne_zero hC hq hr
    (coeff_qCharacter_ne_zero_of_subquotient hq T N R (by rw [hr.1]; exact one_ne_zero)) hRm
  obtain ⟨e⟩ := nonempty_equiv_of_hasTopMonomial hC hq S _ hS hr
  rw [qCharacter_congr hq e] at hm
  have hmT := coeff_qCharacter_ne_zero_of_subquotient hq T N R hm
  rw [hchar] at hmT
  obtain ⟨a', ha', b', hb', he⟩ :=
    Finset.mem_add.mp
      (AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.mpr hmT))
  exact ⟨a', b', Finsupp.mem_support_iff.mp ha', Finsupp.mem_support_iff.mp hb', he.symm⟩

/-- The string is on top of the q-character of a Kirillov–Reshetikhin module. -/
theorem hasTopMonomial_of_isKirillovReshetikhin (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {i : I} {k : ℕ} {a : ℂˣ} {V : TypeOneModule C q} (hV : IsKirillovReshetikhin C q V i k a) :
    HasTopMonomial C q (qCharacter C q V) (stringExponent (qPow C q i) i k a) :=
  ⟨(qCharacter_kirillovReshetikhin hC hq hV).1,
    fun _ hr => (isStringCharacter_qCharacter hC hq hV).exists_cone hr⟩

/-- Kirillov–Reshetikhin modules with the same parameters have the same q-character. -/
theorem qCharacter_eq_of_isKirillovReshetikhin (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {i : I} {k : ℕ} {a : ℂˣ} {V W : TypeOneModule C q}
    (hV : IsKirillovReshetikhin C q V i k a) (hW : IsKirillovReshetikhin C q W i k a) :
    qCharacter C q V = qCharacter C q W := by
  have := hV.2.2.1
  have := hW.2.2.1
  obtain ⟨e⟩ := nonempty_equiv_of_hasTopMonomial hC hq V W
    (hasTopMonomial_of_isKirillovReshetikhin hC hq hV)
    (hasTopMonomial_of_isKirillovReshetikhin hC hq hW)
  exact qCharacter_congr hq e

omit [Fintype I] [DecidableEq I] in
/-- A string cut in two. -/
theorem stringExponent_add (r : ℂˣ) (i : I) (j l : ℕ) (a : ℂˣ) :
    stringExponent r i (j + l) a =
      stringExponent r i j a + stringExponent r i l (a * r ^ (2 * j)) := by
  rw [stringExponent, stringExponent, stringExponent, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [mul_add, pow_add, mul_assoc]

/-- A monomial of a string of length `j + l` that lacks the factor `A` at the split point lies
below its upper part as in a monomial of the module of that part. -/
theorem exists_upper_monomial (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {i : I} {j l : ℕ} {a : ℂˣ} {V : TypeOneModule C q}
    (hV : IsKirillovReshetikhin C q V i (j + l) a) {β : I × ℂˣ →₀ ℕ}
    (hm : (qCharacter C q V).coeff
      (stringExponent (qPow C q i) i (j + l) a - aProduct C q β) ≠ 0)
    (hβ : β (i, a * qPow C q i ^ (2 * j) * (qPow C q i)⁻¹) = 0) :
    ∃ W : TypeOneModule C q, IsKirillovReshetikhin C q W i l (a * qPow C q i ^ (2 * j)) ∧
      (qCharacter C q W).coeff (stringExponent (qPow C q i) i l (a * qPow C q i ^ (2 * j)) -
        aProduct C q β) ≠ 0 := by
  classical
  have hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn he =>
    hn (injective_pow_iff_not_isOfFinOrder.mpr hq (he.trans (pow_zero q).symm))
  obtain ⟨U, hU⟩ := exists_typeOneModule_isKirillovReshetikhin (C := C) hC hq' i j a
  obtain ⟨W, hW⟩ := exists_typeOneModule_isKirillovReshetikhin (C := C) hC hq' i l
    (a * qPow C q i ^ (2 * j))
  have := hV.2.2.1
  have hVtop := hasTopMonomial_of_isKirillovReshetikhin hC hq hV
  rw [stringExponent_add] at hVtop hm
  obtain ⟨u, w, hu, hw, he⟩ := exists_add_of_hasTopMonomial_add hC hind hq U W V
    (hasTopMonomial_of_isKirillovReshetikhin hC hq hU)
    (hasTopMonomial_of_isKirillovReshetikhin hC hq hW) hVtop hm
  refine ⟨W, hW, ?_⟩
  rcases coeff_sub_single_mem (isStringCharacter_qCharacter hC hq hU).below hu with
      rfl | ⟨_, ⟨-, rfl⟩, y, hy, rfl⟩
  · rw [add_sub_assoc] at he
    rwa [add_left_cancel he]
  · obtain ⟨z, hz, rfl⟩ := (isStringCharacter_qCharacter hC hq hW).exists_cone hw
    obtain ⟨γ, hγ⟩ := exists_aProduct_of_mem_lowerCone (add_mem hy hz)
    set x : I × ℂˣ := (i, a * qPow C q i ^ (2 * j) * (qPow C q i)⁻¹)
    have hx : β = Finsupp.single x 1 + γ := aProduct_injective hC hq (by
      rw [aProduct_add, show aProduct C q (Finsupp.single x 1) = aExponent C q i x.2 by
        simp [aProduct, x], show aProduct C q γ = -(y + z) by rw [hγ, neg_neg]]
      rw [← sub_eq_zero] at he ⊢
      rw [← neg_eq_zero, ← he]
      abel)
    rw [hx] at hβ
    simp at hβ

/-- The monomials of given depth in all Kirillov–Reshetikhin modules of a node with a fixed right
end of the string are obtained from their strings by finitely many products of factors `A⁻¹`. -/
theorem exists_finset_kirillovReshetikhin (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (e : ℂˣ) (n : I → ℕ) :
    ∃ F : Finset (I × ℂˣ →₀ ℕ), ∀ (k : ℕ) (a : ℂˣ) (V : TypeOneModule C q),
      IsKirillovReshetikhin C q V i k a → a * qPow C q i ^ (2 * k) = e →
      ∀ m, (qCharacter C q V).coeff m ≠ 0 →
        (monomialWeight m + fun j => ∑ l, C.cartan j l * (n l : ℤ)) =
          monomialWeight (stringExponent (qPow C q i) i k a) →
        ∃ β ∈ F, m = stringExponent (qPow C q i) i k a - aProduct C q β := by
  classical
  set r := qPow C q i
  have hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn he =>
    hn (injective_pow_iff_not_isOfFinOrder.mpr hq (he.trans (pow_zero q).symm))
  choose W hW using fun k =>
    exists_typeOneModule_isKirillovReshetikhin (C := C) hC hq' i k (e * (r ^ (2 * k))⁻¹)
  set G : Set (I × ℂˣ →₀ ℕ) := ⋃ k ∈ Set.Iic (n i),
    (fun β => stringExponent r i k (e * (r ^ (2 * k))⁻¹) - aProduct C q β) ⁻¹'
      {m | (qCharacter C q (W k)).coeff m ≠ 0}
  have hG : G.Finite := (Set.finite_Iic (n i)).biUnion fun k _ =>
    ((qCharacter C q (W k)).coeff.hasFiniteSupport).preimage
      fun β _ β' _ h => aProduct_injective hC hq (sub_right_injective h)
  suffices H : ∀ (k : ℕ) (a : ℂˣ) (V : TypeOneModule C q),
      IsKirillovReshetikhin C q V i k a → a * r ^ (2 * k) = e → ∀ β : I × ℂˣ →₀ ℕ,
      β.mapDomain Prod.fst i = n i →
      (qCharacter C q V).coeff (stringExponent r i k a - aProduct C q β) ≠ 0 → β ∈ G by
    refine ⟨hG.toFinset, fun k a V hV ha m hm hwt => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (isStringCharacter_qCharacter hC hq hV).exists_cone hm
    obtain ⟨β, rfl⟩ := exists_aProduct_of_mem_lowerCone hy
    refine ⟨β, hG.mem_toFinset.mpr (H k a V hV ha β ?_ (by rwa [sub_eq_add_neg])),
      (sub_eq_add_neg _ _).symm⟩
    refine mapDomain_fst_eq_of_monomialWeight_eq hC (q := q) ?_ i
    rw [map_add, map_neg, add_assoc, add_eq_left, neg_add_eq_zero] at hwt
    exact hwt
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a V hV ha β hdepth hm
    rcases le_or_gt k (n i) with hk | hk
    · obtain rfl : a = e * (r ^ (2 * k))⁻¹ := eq_mul_inv_of_mul_eq ha
      refine Set.mem_biUnion (Set.mem_Iic.mpr hk) ?_
      simpa [qCharacter_eq_of_isKirillovReshetikhin hC hq (hW k) hV] using hm
    -- some split point carries no factor, as the depth is less than the number of split points
    obtain ⟨p, hp, hp0⟩ : ∃ p < k, β (i, a * r ^ (2 * (p + 1)) * r⁻¹) = 0 := by
      by_contra! hne
      set f : ℕ → I × ℂˣ := fun p => (i, a * r ^ (2 * (p + 1)) * r⁻¹)
      have hr : ¬ IsOfFinOrder r := fun h => hq (h.of_pow (C.d_pos i).ne')
      have hf : Function.Injective f := fun p p' h => by
        have := injective_pow_iff_not_isOfFinOrder.mpr hr
          (mul_left_cancel (mul_right_cancel (Prod.mk.inj h).2))
        omega
      have hle : k ≤ ∑ x ∈ β.support.filter (fun x => x.1 = i), β x :=
        calc k = ∑ x ∈ (Finset.range k).image f, 1 := by
              simp [Finset.card_image_of_injective _ hf]
          _ ≤ ∑ x ∈ (Finset.range k).image f, β x := Finset.sum_le_sum fun x hx => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact Nat.one_le_iff_ne_zero.mpr (hne p (Finset.mem_range.mp hp))
          _ ≤ _ := Finset.sum_le_sum_of_subset fun x hx => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_filter.mpr
                ⟨Finsupp.mem_support_iff.mpr (hne p (Finset.mem_range.mp hp)), rfl⟩
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum] at hdepth
      simp only [Finsupp.single_apply, ← Finset.sum_filter] at hdepth
      omega
    obtain ⟨l, rfl⟩ : ∃ l, k = p + 1 + l := ⟨k - (p + 1), by omega⟩
    obtain ⟨U, hU, hUm⟩ := exists_upper_monomial hC hind hq hV hm hp0
    refine ih l (by omega) _ U hU ?_ β hdepth hUm
    rw [mul_assoc, ← pow_add, ← mul_add, ha]

end GarsideBaxter
