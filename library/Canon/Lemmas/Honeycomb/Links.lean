import Canon.Lemmas.Honeycomb.Perturbation
import Canon.Lemmas.Quantum.PauliProduct
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Link operators of the honeycomb model on the ground states of the `z`-links

The perturbation of the honeycomb model about its `z`-links is a sum of operators `σˣσˣ` and
`σʸσʸ` of the `x`-links and `y`-links. Each of them is a Pauli string that flips the two spins at
the ends of its link, so that it excites the two `z`-links at its ends, or relaxes them. This file
gives the commutation relations of the link operators and follows their products on the ground
states of the main part: the `z`-links that they excite, the values of the Green function `G₀′` on
the resulting states, and the products of four link operators that are equal in pairs, which act
on the ground states as real multiples of the identity.
-/

namespace Honeycomb

open Quantum

variable (L : ℕ) [NeZero L]

/-! ## Links -/

/-- The step from the `z`-link at the lower end of a link to the `z`-link at its upper end:
`n₁ = (1, 1)` for an `x`-link (`true`) and `n₂ = (0, 1)` for a `y`-link (`false`). -/
def linkStep (b : Bool) : ZMod L × ZMod (2 * L) := if b then (1, 1) else (0, 1)

/-- The bit string with `1` at the two ends of a link: the upper end of the `z`-link `ℓ.2` and
the lower end of the `z`-link `ℓ.2 + linkStep ℓ.1`. -/
def linkFlip (ℓ : Bool × (ZMod L × ZMod (2 * L))) : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  Pi.single (ℓ.2, 1) 1 + Pi.single (ℓ.2 + linkStep L ℓ.1, 0) 1

/-- The operator `σˣσˣ` of an `x`-link (`true`) or `σʸσʸ` of a `y`-link (`false`) from the upper
end of the `z`-link `ℓ.2`. -/
noncomputable def linkOp (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :=
  if ℓ.1 then pauliX (ℓ.2, (1 : Fin 2)) * pauliX (ℓ.2 + (1, 1), (0 : Fin 2))
  else pauliY (ℓ.2, (1 : Fin 2)) * pauliY (ℓ.2 + (0, 1), (0 : Fin 2))

/-- The sign bit string of a link operator: `0` for an `x`-link, the two ends for a `y`-link. -/
def linkSigns (ℓ : Bool × (ZMod L × ZMod (2 * L))) : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2 :=
  if ℓ.1 then 0 else linkFlip L ℓ

/-- A link operator is a Pauli string, up to the sign `-1` for a `y`-link. -/
theorem linkOp_eq (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    linkOp L ℓ =
      (((if ℓ.1 then 1 else -1 : ℝ) : ℂ)) • pauliString (linkFlip L ℓ) (linkSigns L ℓ) := by
  obtain ⟨b, u⟩ := ℓ
  refine ext_single fun s => ?_
  cases b
  · have h : (Pi.single (u + (0, 1), (0 : Fin 2)) (1 : ZMod 2) :
        (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) (u, (1 : Fin 2)) = 0 :=
      Pi.single_eq_of_ne (fun h => absurd (congrArg Prod.snd h) one_ne_zero) _
    simp only [linkOp, linkSigns, linkFlip, linkStep, Bool.false_eq_true, if_false]
    rw [mul_apply_eq_comp, pauliY_single, pauliY_single, smul_apply, pauliString_single,
      smul_single, add_dotProduct, single_one_dotProduct, single_one_dotProduct,
      Pi.add_apply, h, add_zero, add_assoc, add_comm (Pi.single (u + (0, 1), (0 : Fin 2)) 1)]
    congr 1
    rcases bit_eq_zero_or_one (s (u, (1 : Fin 2))) with h1 | h1 <;>
      rcases bit_eq_zero_or_one (s (u + (0, 1), (0 : Fin 2))) with h2 | h2 <;>
      simp [h1, h2, bitSign, (by decide : (1 : ZMod 2) + 1 = 0)]
  · simp only [linkOp, linkSigns, linkFlip, linkStep, if_true]
    rw [mul_apply_eq_comp, pauliX_single, pauliX_single, smul_apply, pauliString_single,
      smul_single, zero_dotProduct, bitSign_zero, add_assoc,
      add_comm (Pi.single (u + (1, 1), (0 : Fin 2)) 1)]
    simp

/-! ## Commutation of link operators -/

omit [NeZero L] in
/-- The flips of a link at the upper ends of the `z`-links: only at the lower end of the link. -/
theorem linkFlip_apply_one (ℓ : Bool × (ZMod L × ZMod (2 * L))) (u : ZMod L × ZMod (2 * L)) :
    linkFlip L ℓ (u, 1) = if u = ℓ.2 then 1 else 0 := by
  have h : ((u, 1) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ (ℓ.2 + linkStep L ℓ.1, 0) :=
    fun h => one_ne_zero (congrArg Prod.snd h)
  by_cases hu : u = ℓ.2
  · simp [linkFlip, hu]
  · have h' : ((u, 1) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ (ℓ.2, 1) :=
      fun h => hu (congrArg Prod.fst h)
    simp [linkFlip, hu, h, h']

omit [NeZero L] in
/-- The flips of a link at the lower ends of the `z`-links: only at the upper end of the link. -/
theorem linkFlip_apply_zero (ℓ : Bool × (ZMod L × ZMod (2 * L))) (w : ZMod L × ZMod (2 * L)) :
    linkFlip L ℓ (w, 0) = if w = ℓ.2 + linkStep L ℓ.1 then 1 else 0 := by
  have h : ((w, 0) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ (ℓ.2, 1) :=
    fun h => zero_ne_one (congrArg Prod.snd h)
  by_cases hw : w = ℓ.2 + linkStep L ℓ.1
  · simp [linkFlip, hw]
  · have h' : ((w, 0) : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ (ℓ.2 + linkStep L ℓ.1, 0) :=
      fun h => hw (congrArg Prod.fst h)
    simp [linkFlip, hw, h, h']

/-- The pairing of the ends of two links counts their common ends. -/
theorem linkFlip_dotProduct_linkFlip (ℓ ℓ' : Bool × (ZMod L × ZMod (2 * L))) :
    linkFlip L ℓ ⬝ᵥ linkFlip L ℓ' =
      (if ℓ.2 = ℓ'.2 then 1 else 0) +
        (if ℓ.2 + linkStep L ℓ.1 = ℓ'.2 + linkStep L ℓ'.1 then 1 else 0) := by
  conv_lhs => rw [linkFlip]
  rw [add_dotProduct, single_one_dotProduct, single_one_dotProduct, linkFlip_apply_one,
    linkFlip_apply_zero]

/-- The pairing of the ends of a link with a bit string. -/
theorem linkFlip_dotProduct (ℓ : Bool × (ZMod L × ZMod (2 * L)))
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    linkFlip L ℓ ⬝ᵥ s = s (ℓ.2, 1) + s (ℓ.2 + linkStep L ℓ.1, 0) := by
  rw [linkFlip, add_dotProduct, single_one_dotProduct, single_one_dotProduct]

/-- Two link operators commute up to a sign. -/
theorem linkOp_mul_comm (ℓ ℓ' : Bool × (ZMod L × ZMod (2 * L))) :
    linkOp L ℓ * linkOp L ℓ' =
      bitSign (linkSigns L ℓ ⬝ᵥ linkFlip L ℓ' + linkSigns L ℓ' ⬝ᵥ linkFlip L ℓ) •
        (linkOp L ℓ' * linkOp L ℓ) := by
  rw [linkOp_eq, linkOp_eq, smul_mul_smul_comm, smul_mul_smul_comm, pauliString_mul_comm,
    smul_smul, smul_smul]
  congr 1
  ring

/-- The square of a link operator is the identity. -/
theorem linkOp_mul_self (ℓ : Bool × (ZMod L × ZMod (2 * L))) : linkOp L ℓ * linkOp L ℓ = 1 := by
  obtain ⟨b, u⟩ := ℓ
  cases b
  · simp only [linkOp, Bool.false_eq_true, if_false]
    calc pauliY (u, (1 : Fin 2)) * pauliY (u + (0, 1), (0 : Fin 2)) *
          (pauliY (u, (1 : Fin 2)) * pauliY (u + (0, 1), (0 : Fin 2))) =
        pauliY (u, (1 : Fin 2)) * (pauliY (u + (0, 1), (0 : Fin 2)) * pauliY (u, (1 : Fin 2))) *
          pauliY (u + (0, 1), (0 : Fin 2)) := by simp only [mul_assoc]
      _ = pauliY (u, (1 : Fin 2)) * pauliY (u, (1 : Fin 2)) *
          (pauliY (u + (0, 1), (0 : Fin 2)) * pauliY (u + (0, 1), (0 : Fin 2))) := by
        rw [pauliY_mul_pauliY_comm (u + (0, 1), (0 : Fin 2))]
        simp only [mul_assoc]
      _ = 1 := by rw [pauliY_mul_self, pauliY_mul_self, one_mul]
  · simp only [linkOp, if_true]
    calc pauliX (u, (1 : Fin 2)) * pauliX (u + (1, 1), (0 : Fin 2)) *
          (pauliX (u, (1 : Fin 2)) * pauliX (u + (1, 1), (0 : Fin 2))) =
        pauliX (u, (1 : Fin 2)) * (pauliX (u + (1, 1), (0 : Fin 2)) * pauliX (u, (1 : Fin 2))) *
          pauliX (u + (1, 1), (0 : Fin 2)) := by simp only [mul_assoc]
      _ = pauliX (u, (1 : Fin 2)) * pauliX (u, (1 : Fin 2)) *
          (pauliX (u + (1, 1), (0 : Fin 2)) * pauliX (u + (1, 1), (0 : Fin 2))) := by
        rw [pauliX_mul_pauliX_comm (u + (1, 1), (0 : Fin 2))]
        simp only [mul_assoc]
      _ = 1 := by rw [pauliX_mul_self, pauliX_mul_self, one_mul]

/-! ## The `z`-links excited by flips of the spins -/

omit [NeZero L] in
/-- The sum of the two bits at the ends of each `z`-link. -/
def pairSum (e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) : ZMod L × ZMod (2 * L) → ZMod 2 :=
  fun j => e (j, 0) + e (j, 1)

omit [NeZero L] in
/-- The sum of the bits at the two ends of the `z`-links is additive. -/
theorem pairSum_add (e e' : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    pairSum L (e + e') = pairSum L e + pairSum L e' := by
  funext j
  simp only [pairSum, Pi.add_apply]
  abel

omit [NeZero L] in
/-- The zero bit string marks no `z`-link. -/
@[simp] theorem pairSum_zero : pairSum L 0 = 0 := by
  funext j
  simp [pairSum]

omit [NeZero L] in
/-- A single flipped spin marks its `z`-link. -/
theorem pairSum_single (j : ZMod L × ZMod (2 * L)) (t : Fin 2) :
    pairSum L (Pi.single (j, t) 1) = Pi.single j 1 := by
  funext k
  by_cases hk : k = j
  · subst hk
    fin_cases t <;> simp [pairSum]
  · have h : ∀ t' : Fin 2, ((k, t') : (ZMod L × ZMod (2 * L)) × Fin 2) ≠ (j, t) :=
      fun t' h => hk (congrArg Prod.fst h)
    simp [pairSum, hk, h]

omit [NeZero L] in
/-- The two `z`-links at the ends of a link. -/
def linkDefect (ℓ : Bool × (ZMod L × ZMod (2 * L))) : ZMod L × ZMod (2 * L) → ZMod 2 :=
  Pi.single ℓ.2 1 + Pi.single (ℓ.2 + linkStep L ℓ.1) 1

omit [NeZero L] in
/-- The flips of a link operator mark the two `z`-links at the ends of the link. -/
theorem pairSum_linkFlip (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    pairSum L (linkFlip L ℓ) = linkDefect L ℓ := by
  rw [linkFlip, pairSum_add, pairSum_single, pairSum_single, linkDefect]

omit [NeZero L] in
/-- The doubled bit string of the sum of two bit strings. -/
theorem pairSum_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) :
    pairSum L (doubled L Jz m) = fun _ => if 0 < Jz then 0 else 1 := by
  funext j
  by_cases hJz : 0 < Jz
  · simp [pairSum, doubled, hJz, CharTwo.add_self_eq_zero]
  · simp [pairSum, doubled, hJz, ← add_assoc, CharTwo.add_self_eq_zero]

/-- The number of `z`-links marked by a bit string of the `z`-links. -/
def weight (d : ZMod L × ZMod (2 * L) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => d j ≠ 0).card

/-- Only the zero bit string marks no `z`-link. -/
theorem weight_eq_zero_iff (d : ZMod L × ZMod (2 * L) → ZMod 2) : weight L d = 0 ↔ d = 0 := by
  rw [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h => funext fun j => ?_, fun h j _ => by simp [h]⟩
  simpa using h (Finset.mem_univ j)

/-- A bit string that marks two `z`-links is not zero. -/
theorem ne_zero_of_weight_two {d : ZMod L × ZMod (2 * L) → ZMod 2} (h : weight L d = 2) :
    d ≠ 0 := fun h0 => by
  rw [(weight_eq_zero_iff L d).mpr h0] at h
  exact two_ne_zero h.symm

/-- A bit string that marks four `z`-links is not zero. -/
theorem ne_zero_of_weight_four {d : ZMod L × ZMod (2 * L) → ZMod 2} (h : weight L d = 4) :
    d ≠ 0 := fun h0 => by
  rw [(weight_eq_zero_iff L d).mpr h0] at h
  exact four_ne_zero h.symm

/-- The indicator bit strings of two different `z`-links add up to a bit string that marks two
`z`-links. -/
theorem weight_single_add_single {p q : ZMod L × ZMod (2 * L)} (h : p ≠ q) :
    weight L (Pi.single p 1 + Pi.single q 1) = 2 := by
  have hs : (Finset.univ.filter fun j => (Pi.single p 1 + Pi.single q 1 :
      ZMod L × ZMod (2 * L) → ZMod 2) j ≠ 0) = {p, q} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Pi.add_apply, Pi.single_apply]
    by_cases hp : j = p
    · subst hp
      simp [h]
    · by_cases hq : j = q
      · subst hq
        simp [hp]
      · simp [hp, hq]
  rw [weight, hs, Finset.card_pair h]

/-- The indicator bit strings of four different `z`-links add up to a bit string that marks four
`z`-links. -/
theorem weight_four_single {p q r s : ZMod L × ZMod (2 * L)} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    weight L (Pi.single p 1 + Pi.single q 1 + Pi.single r 1 + Pi.single s 1) = 4 := by
  have hs : (Finset.univ.filter fun j => (Pi.single p 1 + Pi.single q 1 + Pi.single r 1 +
      Pi.single s 1 : ZMod L × ZMod (2 * L) → ZMod 2) j ≠ 0) = {p, q, r, s} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Pi.add_apply, Pi.single_apply]
    by_cases hp : j = p
    · subst hp
      simp [hpq, hpr, hps]
    · by_cases hq : j = q
      · subst hq
        simp [hp, hqr, hqs]
      · by_cases hr : j = r
        · subst hr
          simp [hp, hq, hrs]
        · by_cases hs : j = s
          · subst hs
            simp [hp, hq, hr]
          · simp [hp, hq, hr, hs]
  rw [weight, hs, Finset.card_insert_of_notMem (by simp [hpq, hpr, hps]),
    Finset.card_insert_of_notMem (by simp [hqr, hqs]), Finset.card_pair hrs]

/-- The step of a link is not `0`. -/
theorem add_linkStep_ne (u : ZMod L × ZMod (2 * L)) (b : Bool) : u ≠ u + linkStep L b := by
  intro h
  have h1 : (linkStep L b).2 = 0 := by
    have := congrArg Prod.snd h
    simpa using this.symm
  have : Fact (1 < 2 * L) := ⟨by have := NeZero.pos L; omega⟩
  cases b <;> simp [linkStep] at h1

/-! ## Energies and values of the Green function -/

/-- The energy of a bit string in the main part of the Hamiltonian: each `z`-link whose two spins
differ from a ground state costs `2 |J_z|`. -/
theorem mainEnergy_doubled_add (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    mainEnergy L Jz (doubled L Jz m + e) =
      groundEnergy L Jz + 2 * |Jz| * weight L (pairSum L e) := by
  have h : ∀ j : ZMod L × ZMod (2 * L),
      (if (doubled L Jz m + e) (j, 0) = (doubled L Jz m + e) (j, 1) then (1 : ℝ) else -1) =
        (if 0 < Jz then 1 else -1) * (1 - 2 * (if pairSum L e j ≠ 0 then 1 else 0)) := by
    intro j
    have key : ∀ a b c : ZMod 2, (a + b = a + c ↔ b + c = 0) ∧ (a + b = a + 1 + c ↔ b + c ≠ 0) := by
      decide
    by_cases hJz : 0 < Jz
    · simp only [Pi.add_apply, doubled, hJz, true_or, if_true, pairSum, (key _ _ _).1]
      by_cases h0 : e (j, 0) + e (j, 1) = 0 <;> simp [h0]
      norm_num
    · simp only [Pi.add_apply, doubled, hJz, false_or, if_false, pairSum, (key _ _ _).2,
        if_true, Fin.isValue, one_ne_zero]
      by_cases h0 : e (j, 0) + e (j, 1) = 0 <;> simp [h0]
      norm_num
  have hsum : ∑ j : ZMod L × ZMod (2 * L), (if pairSum L e j ≠ 0 then (1 : ℝ) else 0) =
      weight L (pairSum L e) := by
    rw [weight, Finset.sum_boole]
  unfold mainEnergy groundEnergy
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one]
  by_cases hJz : 0 < Jz
  · simp only [hJz, if_true, abs_of_pos hJz]
    push_cast
    ring
  · simp only [hJz, if_false, abs_of_nonpos (not_lt.mp hJz)]
    push_cast
    ring

/-- The value of the Green function on the states with the `z`-links of `d` excited: `0` on the
ground states, and `-1 / (2 |J_z| n)` if `n ≥ 1` links are excited. -/
noncomputable def greenCoeff (Jz : ℝ) (d : ZMod L × ZMod (2 * L) → ZMod 2) : ℝ :=
  if d = 0 then 0 else (-(2 * |Jz| * weight L d))⁻¹

/-- The value of the Green function on a basis vector that differs from a ground state by the
flips `e`. -/
theorem greenValue_doubled_add (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2)
    (e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    (if mainEnergy L Jz (doubled L Jz m + e) = groundEnergy L Jz then (0 : ℂ)
      else ((groundEnergy L Jz - mainEnergy L Jz (doubled L Jz m + e) : ℝ) : ℂ)⁻¹) =
      ((greenCoeff L Jz (pairSum L e) : ℝ) : ℂ) := by
  rw [mainEnergy_doubled_add, greenCoeff]
  by_cases hd : pairSum L e = 0
  · simp [hd, (weight_eq_zero_iff L _).mpr rfl]
  · have hw : (weight L (pairSum L e) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr fun h => hd ((weight_eq_zero_iff L _).mp h)
    rw [if_neg hd]
    by_cases hJ : Jz = 0
    · simp [hJ]
    · have h2 : 2 * |Jz| * (weight L (pairSum L e) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hJ)) hw
      rw [if_neg (fun h => h2 (by linarith)), ← Complex.ofReal_inv]
      congr 2
      ring

/-- The Green function has the value `-1 / (4 |J_z|)` on the states with two excited `z`-links. -/
theorem greenCoeff_of_weight_two (Jz : ℝ) {d : ZMod L × ZMod (2 * L) → ZMod 2}
    (h : weight L d = 2) : greenCoeff L Jz d = -(4 * |Jz|)⁻¹ := by
  have hne : d ≠ 0 := fun h0 => by
    rw [(weight_eq_zero_iff L d).mpr h0] at h
    exact two_ne_zero h.symm
  rw [greenCoeff, if_neg hne, h, ← neg_inv]
  congr 2
  push_cast
  ring

/-- The Green function has the value `-1 / (8 |J_z|)` on the states with four excited `z`-links. -/
theorem greenCoeff_of_weight_four (Jz : ℝ) {d : ZMod L × ZMod (2 * L) → ZMod 2}
    (h : weight L d = 4) : greenCoeff L Jz d = -(8 * |Jz|)⁻¹ := by
  have hne : d ≠ 0 := fun h0 => by
    rw [(weight_eq_zero_iff L d).mpr h0] at h
    exact four_ne_zero h.symm
  rw [greenCoeff, if_neg hne, h, ← neg_inv]
  congr 2
  push_cast
  ring

/-- A link excites two `z`-links: the Green function has the value `-1 / (4 |J_z|)` after one
link. -/
theorem greenCoeff_linkDefect (Jz : ℝ) (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    greenCoeff L Jz (linkDefect L ℓ) = -(4 * |Jz|)⁻¹ := by
  have hw : weight L (linkDefect L ℓ) = 2 := weight_single_add_single L (add_linkStep_ne L ℓ.2 ℓ.1)
  have hne : linkDefect L ℓ ≠ 0 := fun h => by
    rw [← weight_eq_zero_iff, hw] at h
    exact two_ne_zero h
  rw [greenCoeff, if_neg hne, hw, ← neg_inv]
  congr 2
  push_cast
  ring

/-! ## Pauli strings on the ground states -/

/-- The operator `B` from the effective spins is a multiple of a Pauli string with flips `e`
after the embedding of the ground states. -/
def IsString (Jz : ℝ)
    (B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) : Prop :=
  ∃ (k : ℂ) (z : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2),
    B = k • (pauliString e z).comp (embedding L Jz)

/-- The embedding of the ground states is a Pauli string without flips. -/
theorem isString_embedding (Jz : ℝ) : IsString L Jz (embedding L Jz) 0 := by
  refine ⟨1, 0, ?_⟩
  rw [pauliString_zero, one_smul]
  rfl

variable {L}

/-- A link operator after a multiple of a Pauli string on the ground states is again one, with
the flips of the link added. -/
theorem IsString.linkOp_comp {Jz : ℝ}
    {B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)}
    {e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2} (h : IsString L Jz B e)
    (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    IsString L Jz ((linkOp L ℓ).comp B) (linkFlip L ℓ + e) := by
  obtain ⟨k, z, rfl⟩ := h
  refine ⟨((if ℓ.1 then 1 else -1 : ℝ) : ℂ) * k * bitSign (linkSigns L ℓ ⬝ᵥ e),
    linkSigns L ℓ + z, ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun (pauliString_mul (linkFlip L ℓ) (linkSigns L ℓ) e z)
    (embedding L Jz v)
  rw [mul_apply_eq_comp, smul_apply] at h1
  rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
    linkOp_eq, smul_apply, h1, smul_apply, ContinuousLinearMap.comp_apply, smul_smul, smul_smul]
  congr 1
  ring

/-- On a multiple of a Pauli string on the ground states, the Green function acts by its value on
the `z`-links that the flips excite. -/
theorem IsString.excitedGreen_comp {Jz : ℝ}
    {B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)}
    {e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2} (h : IsString L Jz B e) :
    (excitedGreen L Jz (groundEnergy L Jz)).comp B =
      ((greenCoeff L Jz (pairSum L e) : ℝ) : ℂ) • B := by
  obtain ⟨k, z, rfl⟩ := h
  refine ext_single fun m => ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, embedding_single, pauliString_single,
    smul_single, excitedGreen_single, greenValue_doubled_add]

/-- A multiple of a Pauli string on the ground states that excites a `z`-link has no matrix
elements between ground states. -/
theorem IsString.adjoint_comp_eq_zero {Jz : ℝ}
    {B : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)}
    {e : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2} (h : IsString L Jz B e)
    (he : pairSum L e ≠ 0) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp B = 0 := by
  obtain ⟨k, z, rfl⟩ := h
  refine ext_single fun m => ?_
  ext m'
  have hne : ¬ doubled L Jz m' = doubled L Jz m + e := by
    intro h'
    apply he
    have h2 := congrArg (pairSum L) h'
    rw [pairSum_add, pairSum_doubled, pairSum_doubled] at h2
    exact add_eq_left.mp h2.symm
  rw [ContinuousLinearMap.comp_apply, adjoint_embedding_apply, smul_apply,
    ContinuousLinearMap.comp_apply, embedding_single, pauliString_single, smul_single,
    PiLp.single_apply, if_neg hne]
  rfl

variable (L)

/-- The Green function vanishes on the ground states. -/
theorem excitedGreen_embedding (Jz : ℝ)
    (v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    excitedGreen L Jz (groundEnergy L Jz) (embedding L Jz v) = 0 := by
  have h := (isString_embedding L Jz).excitedGreen_comp
  rw [pairSum_zero, greenCoeff, if_pos rfl] at h
  have h' := DFunLike.congr_fun h v
  simpa using h'

/-- The Green function after two link operators on a ground state. -/
theorem excitedGreen_linkOp_linkOp (Jz : ℝ) (ℓ ℓ' : Bool × (ZMod L × ZMod (2 * L)))
    (v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    excitedGreen L Jz (groundEnergy L Jz) (linkOp L ℓ (linkOp L ℓ' (embedding L Jz v))) =
      ((greenCoeff L Jz (linkDefect L ℓ + linkDefect L ℓ') : ℝ) : ℂ) •
        linkOp L ℓ (linkOp L ℓ' (embedding L Jz v)) := by
  have h := (((isString_embedding L Jz).linkOp_comp ℓ').linkOp_comp ℓ).excitedGreen_comp
  simp only [pairSum_add, pairSum_linkFlip, add_zero] at h
  exact DFunLike.congr_fun h v

/-- Two link operators that excite `z`-links have no matrix elements between ground states. -/
theorem adjoint_linkOp_linkOp_eq_zero (Jz : ℝ) {ℓ ℓ' : Bool × (ZMod L × ZMod (2 * L))}
    (hne : linkDefect L ℓ + linkDefect L ℓ' ≠ 0)
    (v : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) :
    ContinuousLinearMap.adjoint (embedding L Jz)
      (linkOp L ℓ (linkOp L ℓ' (embedding L Jz v))) = 0 := by
  have h := (((isString_embedding L Jz).linkOp_comp ℓ').linkOp_comp ℓ).adjoint_comp_eq_zero
    (by simpa only [pairSum_add, pairSum_linkFlip, pairSum_zero, add_zero] using hne)
  exact DFunLike.congr_fun h v

/-- The adjoint of the embedding sends the basis vector of a doubled bit string back. -/
theorem adjoint_embedding_single_doubled (Jz : ℝ) (m : ZMod L × ZMod (2 * L) → ZMod 2) (c : ℂ) :
    ContinuousLinearMap.adjoint (embedding L Jz) (EuclideanSpace.single (doubled L Jz m) c) =
      EuclideanSpace.single m c := by
  have h := DFunLike.congr_fun (adjoint_embedding_comp_embedding L Jz) (EuclideanSpace.single m c)
  rwa [ContinuousLinearMap.comp_apply, embedding_single, one_apply_eq_self] at h

/-- With the Green function between four link operators, on the ground states, the Green function
acts by its values on the `z`-links excited by the links to its right. -/
theorem adjoint_comp_linkOp_green (Jz : ℝ) (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((linkOp L ℓ₀ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₁ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₂ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₃).comp (embedding L Jz)) =
      ((greenCoeff L Jz (linkDefect L ℓ₃) * greenCoeff L Jz (linkDefect L ℓ₂ + linkDefect L ℓ₃) *
        greenCoeff L Jz (linkDefect L ℓ₁ + (linkDefect L ℓ₂ + linkDefect L ℓ₃)) : ℝ) : ℂ) •
        (ContinuousLinearMap.adjoint (embedding L Jz)).comp
          ((linkOp L ℓ₀ * linkOp L ℓ₁ * linkOp L ℓ₂ * linkOp L ℓ₃).comp (embedding L Jz)) := by
  have h3 := (isString_embedding L Jz).linkOp_comp ℓ₃
  have h2 := h3.linkOp_comp ℓ₂
  have h1 := h2.linkOp_comp ℓ₁
  have g3 := h3.excitedGreen_comp
  have g2 := h2.excitedGreen_comp
  have g1 := h1.excitedGreen_comp
  simp only [pairSum_add, pairSum_linkFlip, add_zero] at g3 g2 g1
  refine ContinuousLinearMap.ext fun v => ?_
  have g3' := DFunLike.congr_fun g3 v
  have g2' := DFunLike.congr_fun g2 v
  have g1' := DFunLike.congr_fun g1 v
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at g3' g2' g1'
  simp only [ContinuousLinearMap.comp_apply, smul_apply, mul_apply_eq_comp, g3', map_smul, g2',
    g1', smul_smul]
  congr 1
  push_cast
  ring

/-- Four link operators that do not bring the ground states back to ground states have no matrix
elements between ground states. -/
theorem adjoint_comp_linkOp_eq_zero (Jz : ℝ) (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L)))
    (h : linkDefect L ℓ₀ + (linkDefect L ℓ₁ + (linkDefect L ℓ₂ + linkDefect L ℓ₃)) ≠ 0) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((linkOp L ℓ₀ * linkOp L ℓ₁ * linkOp L ℓ₂ * linkOp L ℓ₃).comp (embedding L Jz)) = 0 := by
  have h0 := ((((isString_embedding L Jz).linkOp_comp ℓ₃).linkOp_comp ℓ₂).linkOp_comp
    ℓ₁).linkOp_comp ℓ₀
  have h1 := h0.adjoint_comp_eq_zero
    (by simpa only [pairSum_add, pairSum_linkFlip, pairSum_zero, add_zero] using h)
  rw [← h1]
  rfl

/-- The middle Green function between two pairs of link operators, on the ground states, acts by
its value on the `z`-links excited by the two links to its right. -/
theorem adjoint_comp_linkOp_green_mid (Jz : ℝ) (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))) :
    (ContinuousLinearMap.adjoint (embedding L Jz)).comp
        ((linkOp L ℓ₀ * linkOp L ℓ₁ * excitedGreen L Jz (groundEnergy L Jz) *
          linkOp L ℓ₂ * linkOp L ℓ₃).comp (embedding L Jz)) =
      ((greenCoeff L Jz (linkDefect L ℓ₂ + linkDefect L ℓ₃) : ℝ) : ℂ) •
        (ContinuousLinearMap.adjoint (embedding L Jz)).comp
          ((linkOp L ℓ₀ * linkOp L ℓ₁ * linkOp L ℓ₂ * linkOp L ℓ₃).comp (embedding L Jz)) := by
  have h3 := (isString_embedding L Jz).linkOp_comp ℓ₃
  have h2 := h3.linkOp_comp ℓ₂
  have g2 := h2.excitedGreen_comp
  simp only [pairSum_add, pairSum_linkFlip, add_zero] at g2
  refine ContinuousLinearMap.ext fun v => ?_
  have g2' := DFunLike.congr_fun g2 v
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at g2'
  simp only [ContinuousLinearMap.comp_apply, smul_apply, mul_apply_eq_comp, map_smul, g2']

/-! ## Real multiples of the identity -/

/-- The operator `T` on the effective spins is a real multiple of the identity. -/
def IsScalar
    (T : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) : Prop :=
  ∃ r : ℝ, T = (r : ℂ) • 1

/-- The zero operator is a real multiple of the identity. -/
theorem isScalar_zero : IsScalar L 0 :=
  ⟨0, by
    rw [Complex.ofReal_zero]
    exact (zero_smul ℂ (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))).symm⟩

variable {L}

/-- The difference of two real multiples of the identity is one. -/
theorem IsScalar.sub {T T' : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)} (h : IsScalar L T) (h' : IsScalar L T') :
    IsScalar L (T - T') := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨r', rfl⟩ := h'
  refine ⟨r - r', ?_⟩
  rw [Complex.ofReal_sub]
  exact (sub_smul (r : ℂ) (r' : ℂ) (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))).symm

/-- A real multiple of a real multiple of the identity is one. -/
theorem IsScalar.smul_ofReal {T : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)} (h : IsScalar L T) (r : ℝ) :
    IsScalar L ((r : ℂ) • T) := by
  obtain ⟨r', rfl⟩ := h
  refine ⟨r * r', ?_⟩
  rw [Complex.ofReal_mul]
  exact smul_smul (r : ℂ) (r' : ℂ) (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))

/-- A sum of real multiples of the identity is one. -/
theorem isScalar_sum {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2)) (h : ∀ i ∈ s, IsScalar L (f i)) :
    IsScalar L (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isScalar_zero L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨r, hr⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨r', hr'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨r + r', ?_⟩
    rw [hr, hr', Complex.ofReal_add]
    exact (add_smul (r : ℂ) (r' : ℂ) (1 : EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod (2 * L) → ZMod 2))).symm

variable (L)

/-! ## Products of link operators that are equal in pairs -/

/-- The operator `A` is a real multiple of the Pauli string with flips `e` and signs `z`. -/
def IsPauli
    (A : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (e z : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) : Prop :=
  ∃ r : ℝ, A = (r : ℂ) • pauliString e z

/-- A link operator is a real multiple of a Pauli string. -/
theorem isPauli_linkOp (ℓ : Bool × (ZMod L × ZMod (2 * L))) :
    IsPauli L (linkOp L ℓ) (linkFlip L ℓ) (linkSigns L ℓ) :=
  ⟨_, linkOp_eq L ℓ⟩

variable {L}

/-- The product of two real multiples of Pauli strings is a real multiple of the Pauli string of
the sums of their flips and of their signs. -/
theorem IsPauli.mul
    {A A' : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2)}
    {e z e' z' : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2} (h : IsPauli L A e z)
    (h' : IsPauli L A' e' z') : IsPauli L (A * A') (e + e') (z + z') := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨r', rfl⟩ := h'
  refine ⟨r * r' * (if z ⬝ᵥ e' = 0 then 1 else -1), ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun (pauliString_mul e z e' z') v
  rw [mul_apply_eq_comp, smul_apply] at h1
  rw [mul_apply_eq_comp, smul_apply, smul_apply, map_smul, h1, smul_apply, smul_smul, smul_smul]
  congr 1
  rw [bitSign]
  split_ifs <;> simp

variable (L)

/-- Two bit strings of the spins that are equal in pairs add up to `0`. -/
theorem add_add_add_eq_zero_of_paired {α : Type*} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (f : α → M) {a b c d : α}
    (h : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) : f a + f b + f c + f d = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ZModModule.add_self, zero_add, ZModModule.add_self]
  · rw [add_assoc, ZModModule.add_self]
  · rw [add_assoc (f a), ZModModule.add_self, add_zero, ZModModule.add_self]

/-- Four link operators that are equal in pairs multiply to a sign: their matrix on the ground
states is a real multiple of the identity. -/
theorem isScalar_adjoint_comp_linkOp_of_paired (Jz : ℝ)
    {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))}
    (h : (ℓ₀ = ℓ₁ ∧ ℓ₂ = ℓ₃) ∨ (ℓ₀ = ℓ₂ ∧ ℓ₁ = ℓ₃) ∨ (ℓ₀ = ℓ₃ ∧ ℓ₁ = ℓ₂)) :
    IsScalar L ((ContinuousLinearMap.adjoint (embedding L Jz)).comp
      ((linkOp L ℓ₀ * linkOp L ℓ₁ * linkOp L ℓ₂ * linkOp L ℓ₃).comp (embedding L Jz))) := by
  obtain ⟨r, hr⟩ := (((isPauli_linkOp L ℓ₀).mul (isPauli_linkOp L ℓ₁)).mul
    (isPauli_linkOp L ℓ₂)).mul (isPauli_linkOp L ℓ₃)
  rw [add_add_add_eq_zero_of_paired (linkFlip L) h, add_add_add_eq_zero_of_paired (linkSigns L) h,
    pauliString_zero] at hr
  refine ⟨r, ?_⟩
  rw [hr]
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := DFunLike.congr_fun (adjoint_embedding_comp_embedding L Jz) v
  rw [ContinuousLinearMap.comp_apply] at h1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_apply,
    one_apply_eq_self, map_smul, h1]

end Honeycomb
