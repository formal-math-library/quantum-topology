/-
The exponents of the conjugators of Artin's representation.
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BilinearExtension
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.ArtinImage
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.GeneratorCentraliser

/-!
# Crossing numbers from conjugators

When the automorphism of a braid sends each letter `p` to the conjugate of its image `π p` by a
word `U p`, the exponent of the letter `π q` in `U p` for two distinct strands counts crossings:
these numbers sum to the exponent sum, and for the two orders of a pair they differ by the change
of the order of the strands.  For a pure braid they are symmetric.

## Main definitions

* `FloerTheory.AbsoluteGrading.letterExp u q`: the exponent of the letter `q` in `u`.

## Main results

* `FloerTheory.AbsoluteGrading.letterExp_sub_swap`: the two orders of a pair.
* `FloerTheory.AbsoluteGrading.sum_letterExp_eq_exponentSum`: the sum.
-/

open FreeGroup hiding map_mul map_inv map_one
open Braid FiniteTypeFoundations.MoritaCore

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {n : ℕ}

/-- The exponent of a letter in a word. -/
def letterExp (u : FreeGroup (Fin n)) (q : Fin n) : ℤ :=
  freeClass (fun k => (Pi.single k 1 : Fin n → ℤ)) u q

@[simp] theorem letterExp_one (q : Fin n) : letterExp 1 q = 0 := by simp [letterExp]

@[simp] theorem letterExp_of (p q : Fin n) : letterExp (of p) q = if q = p then 1 else 0 := by
  simp [letterExp, Pi.single_apply]

@[simp] theorem letterExp_mul (u v : FreeGroup (Fin n)) (q : Fin n) :
    letterExp (u * v) q = letterExp u q + letterExp v q := by simp [letterExp]

@[simp] theorem letterExp_inv (u : FreeGroup (Fin n)) (q : Fin n) :
    letterExp u⁻¹ q = -letterExp u q := by simp [letterExp]

/-- The words `U` conjugate the letters to their images under the braid. -/
def IsConjugator (β : BraidGroup n) (U : Fin n → FreeGroup (Fin n)) : Prop :=
  ∀ p, artinRepresentation n β (of p) = U p * of (BraidGroup.toPerm n β p) * (U p)⁻¹

/-- A braid permutes the exponents. -/
theorem letterExp_artin (β : BraidGroup n) (u : FreeGroup (Fin n)) (q : Fin n) :
    letterExp (artinRepresentation n β u) (BraidGroup.toPerm n β q) = letterExp u q := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of p =>
    obtain ⟨v, hv⟩ := isConj_iff.1 (isConj_artinRepresentation_of β p)
    simp [← hv]
  | inv_of p hp => simp [map_inv, hp]
  | mul v w hv hw => simp [map_mul, hv, hw]

/-- The indicator of the order of a pair. -/
def pairOrder (p q : Fin n) : ℤ := if p < q then 1 else 0

/-- The properties of the crossing numbers of conjugators. -/
private def HasCrossings (β : BraidGroup n) : Prop :=
  ∃ U, IsConjugator β U ∧
    (∀ p q, p ≠ q → letterExp (U p) (BraidGroup.toPerm n β q) -
      letterExp (U q) (BraidGroup.toPerm n β p) = pairOrder p q -
        pairOrder (BraidGroup.toPerm n β p) (BraidGroup.toPerm n β q)) ∧
    (∑ p, ∑ q, if p = q then 0 else letterExp (U p) (BraidGroup.toPerm n β q)) =
      Multiplicative.toAdd (BraidGroup.exponentSum n β)

private theorem hasCrossings_one : HasCrossings (1 : BraidGroup n) :=
  ⟨fun _ => 1, fun p => by simp, fun p q _ => by simp, by simp⟩

private theorem hasCrossings_σ (i : Fin (n - 1)) : HasCrossings (BraidGroup.σ i) := by
  set a : Fin n := ⟨i.val, by omega⟩ with ha
  set b : Fin n := ⟨i.val + 1, by omega⟩ with hb
  have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
  have hπ : BraidGroup.toPerm n (BraidGroup.σ i) = Equiv.swap a b :=
    BraidGroup.toPerm_σ_eq_swap i
  refine ⟨fun p => if p = a then of a else 1, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · rw [artinRepresentation_σ_apply, artinEndomorphism, hπ, ← ha, ← hb]
    rcases eq_or_ne p a with rfl | h₁
    · simp [artinHom_of_left]
    rcases eq_or_ne p b with rfl | h₂
    · simp [artinHom_of_right hab, h₁]
    · simp [artinHom_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁]
  · rw [hπ]
    simp only [pairOrder, apply_ite letterExp, ite_apply, letterExp_one, letterExp_of,
      Equiv.swap_apply_def, ← Fin.val_fin_lt, Fin.ext_iff, apply_ite Fin.val, ha, hb]
    have := Fin.val_ne_of_ne hpq
    split_ifs <;> omega
  · rw [hπ, Finset.sum_eq_single a (fun p _ hp => by simp [hp]) (by simp),
      Finset.sum_eq_single b (fun q _ hq => ?_) (by simp), if_neg hab]
    · simp
    · split_ifs with h
      · rfl
      · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hq, Ne.symm h]

private theorem HasCrossings.inv {β : BraidGroup n} (h : HasCrossings β) : HasCrossings β⁻¹ := by
  obtain ⟨U, hU, hd, hs⟩ := h
  set π := BraidGroup.toPerm n β with hπ
  have hπi : BraidGroup.toPerm n β⁻¹ = π⁻¹ := map_inv _ _
  have hexp : ∀ p q, letterExp ((artinRepresentation n β⁻¹ (U p))⁻¹) (π⁻¹ q) =
      -letterExp (U p) q := fun p q => by
    rw [← letterExp_artin β⁻¹ (U p) q, hπi]
    simp
  refine ⟨fun p => (artinRepresentation n β⁻¹ (U (π⁻¹ p)))⁻¹, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · have e := congrArg (artinRepresentation n β⁻¹) (hU (π⁻¹ p))
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, map_mul,
      map_mul, ← hπ, show π (π⁻¹ p) = p from π.apply_symm_apply p] at e
    simp only [hπi, map_inv] at e ⊢
    rw [e]
    group
  · rw [hπi, hexp, hexp]
    have := hd (π⁻¹ p) (π⁻¹ q) fun e => hpq (π⁻¹.injective e)
    rw [show π (π⁻¹ q) = q from π.apply_symm_apply q,
      show π (π⁻¹ p) = p from π.apply_symm_apply p] at this
    omega
  · simp only [hπi, hexp]
    simp only [map_inv, toAdd_inv, ← hs, ← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun q _ => ?_)
    simp [Equiv.Perm.inv_def]
    split_ifs <;> simp

private theorem HasCrossings.mul {β β' : BraidGroup n} (h : HasCrossings β)
    (h' : HasCrossings β') : HasCrossings (β * β') := by
  obtain ⟨U, hU, hd, hs⟩ := h
  obtain ⟨U', hU', hd', hs'⟩ := h'
  set π := BraidGroup.toPerm n β
  set π' := BraidGroup.toPerm n β'
  refine ⟨fun p => artinRepresentation n β (U' p) * U (π' p), fun p => ?_, fun p q hpq => ?_, ?_⟩
  · simp only [map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply, hU' p, map_inv]
    rw [hU]
    group
    rfl
  · have h1 := hd' p q hpq
    have h2 := hd (π' p) (π' q) fun e => hpq (π'.injective e)
    simp only [map_mul, Equiv.Perm.mul_apply, letterExp_mul]
    simp only [π, π'] at h1 h2 ⊢
    rw [letterExp_artin, letterExp_artin]
    omega
  · simp only [map_mul, toAdd_mul, ← hs, ← hs', Equiv.Perm.mul_apply, letterExp_mul]
    rw [← Equiv.sum_comp π' fun p => ∑ q, if p = q then 0 else letterExp (U p) (π q),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp π' fun q => if π' p = q then 0 else letterExp (U (π' p)) (π q),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [π'.injective.eq_iff]
    split_ifs with he
    · simp
    · rw [letterExp_artin]
      ring

private theorem hasCrossings (β : BraidGroup n) : HasCrossings β := by
  have h : β ∈ Subgroup.closure (Set.range (BraidGroup.σ (n := n))) := by
    rw [BraidGroup.closure_range_σ]
    trivial
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hasCrossings_σ i
  | one => exact hasCrossings_one
  | mul x y _ _ hx hy => exact hx.mul hy
  | inv x _ hx => exact hx.inv

/-- Other conjugators have the same exponents away from their own strand. -/
private theorem IsConjugator.letterExp_eq {β : BraidGroup n} {U U' : Fin n → FreeGroup (Fin n)}
    (h : IsConjugator β U) (h' : IsConjugator β U') {p q : Fin n} (hpq : p ≠ q) :
    letterExp (U' p) (BraidGroup.toPerm n β q) = letterExp (U p) (BraidGroup.toPerm n β q) := by
  have hc : Commute ((U p)⁻¹ * U' p) (of (BraidGroup.toPerm n β p)) := by
    show _ * _ = _ * _
    calc (U p)⁻¹ * U' p * of (BraidGroup.toPerm n β p)
        = (U p)⁻¹ * (U' p * of (BraidGroup.toPerm n β p) * (U' p)⁻¹) * U' p := by group
      _ = of (BraidGroup.toPerm n β p) * ((U p)⁻¹ * U' p) := by rw [← h' p, h p]; group
  obtain ⟨a, ha⟩ := exists_eq_zpow_of_commute_of hc
  have e : U' p = U p * of (BraidGroup.toPerm n β p) ^ a := by rw [← ha, mul_inv_cancel_left]
  simp [e, letterExp, freeClass, toAdd_zpow, hpq.symm]

/-- **The two orders of a pair of strands.** -/
theorem letterExp_sub_swap {β : BraidGroup n} {U : Fin n → FreeGroup (Fin n)}
    (h : IsConjugator β U) {p q : Fin n} (hpq : p ≠ q) :
    letterExp (U p) (BraidGroup.toPerm n β q) - letterExp (U q) (BraidGroup.toPerm n β p) =
      pairOrder p q - pairOrder (BraidGroup.toPerm n β p) (BraidGroup.toPerm n β q) := by
  obtain ⟨V, hV, hd, -⟩ := hasCrossings β
  rw [hV.letterExp_eq h hpq, hV.letterExp_eq h hpq.symm]
  exact hd p q hpq

/-- **The crossing numbers sum to the exponent sum.** -/
theorem sum_letterExp_eq_exponentSum {β : BraidGroup n} {U : Fin n → FreeGroup (Fin n)}
    (h : IsConjugator β U) :
    (∑ p, ∑ q, if p = q then 0 else letterExp (U p) (BraidGroup.toPerm n β q)) =
      Multiplicative.toAdd (BraidGroup.exponentSum n β) := by
  obtain ⟨V, hV, -, hs⟩ := hasCrossings β
  rw [← hs]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs with he
  · rfl
  · exact hV.letterExp_eq h he

end FloerTheory.AbsoluteGrading
