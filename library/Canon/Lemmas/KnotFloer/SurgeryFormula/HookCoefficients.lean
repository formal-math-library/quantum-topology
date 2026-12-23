/-
The coefficients on a hook of products of values with an integral label.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedEntries

/-!
# Coefficients on a hook

With labels in the integers a value has a coefficient for every multiplicity `n` at `w` and every
difference `ℓ` of the multiplicities at `z` and at `w`, and it is effective when none has
`n + ℓ < 0`.  The hook of `s` reads at a point of level `a` the coefficient with multiplicities
`max 0 (a - s)` at `w` and `max 0 (s - a)` at `z`, one of which is zero.  So of a product of two
effective values it only sees the extreme terms: a left factor of label zero enters by its
constant coefficient, and a right factor of label `a' - a` by that coefficient which joins the
hook at the level `a'` to the hook at the level `a`.

## Main definitions

* `KnotFloer.SurgeryFormula.IsEffective`: no coefficient is negative at `z`.
* `KnotFloer.SurgeryFormula.hookCoeff`: the coefficient on the hook.

## Main results

* `KnotFloer.SurgeryFormula.isEffective_finsum`: weights at `(w, w, z)` are effective.
* `KnotFloer.SurgeryFormula.hookCoeff_untwisted_mul`, `hookCoeff_mul_homogeneous`: the products.
-/

noncomputable section

open Function FloerAnalysis FloerAnalysis.Weighted

open FloerAnalysis.Degeneration (exponentOf)

namespace KnotFloer.SurgeryFormula

variable {N m : ℕ}

/-- A value with a single label has no coefficient at the others. -/
theorem twistedCoeff_eq_zero_of_homogeneous {r : TwistedRing N m} {b : ZMod m}
    (h : ∀ ℓ, ℓ ≠ b → r.coeff ℓ = 0) (n : ℤ) {ℓ : ZMod m} (hℓ : ℓ ≠ b) :
    twistedCoeff N n ℓ r = 0 := by
  rw [twistedCoeff_apply, h ℓ hℓ, map_zero]

/-- The coefficient of a product with a value of a single label, whatever the group of labels. -/
theorem twistedCoeff_mul_homogeneous (r : TwistedRing N m) {d : TwistedRing N m} {b : ZMod m}
    (hd : ∀ ℓ, ℓ ≠ b → d.coeff ℓ = 0) {n : ℤ} (hn : n < N) (ℓ : ZMod m) :
    twistedCoeff N n ℓ (r * d) = ∑ i ∈ Finset.Icc 0 n,
      twistedCoeff N i (ℓ - b) r * twistedCoeff N (n - i) b d := by
  have hd' : d = AddMonoidAlgebra.single b (d.coeff b) := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun l => ?_)
    rcases eq_or_ne l b with rfl | hl
    · simp
    · rw [hd l hl, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hl]
  conv_lhs => rw [twistedCoeff_apply, hd']
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (ℓ - b)
    fun l _ => (eq_sub_iff_add_eq).symm, truncCoeff_mul _ _ hn]
  simp only [twistedCoeff_apply]

/-- *Effective*: no coefficient has a negative multiplicity at `z`. -/
def IsEffective (r : TwistedRing N 0) : Prop :=
  ∀ n ℓ : ℤ, n + ℓ < 0 → twistedCoeff N n (Int.cast ℓ) r = 0

/-- Zero is effective. -/
theorem isEffective_zero : IsEffective (0 : TwistedRing N 0) := fun _ _ _ => map_zero _

/-- Sums of effective values are effective. -/
theorem IsEffective.add {r r' : TwistedRing N 0} (h : IsEffective r) (h' : IsEffective r') :
    IsEffective (r + r') := fun n ℓ hn => by
  rw [map_add, h n ℓ hn, h' n ℓ hn, add_zero]

/-- Finite sums of effective values are effective. -/
theorem isEffective_sum {I : Type*} {s : Finset I} {r : I → TwistedRing N 0}
    (h : ∀ i ∈ s, IsEffective (r i)) : IsEffective (∑ i ∈ s, r i) := fun n ℓ hn => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi n ℓ hn

/-- A value is effective when its weights are read at `(w, w, z)`. -/
theorem isEffective_finsum {T : Type*} {P : T → Fin 3 → ℤ → Prop} (hP : ∀ t, P t 0 = P t 1)
    (hf : (support fun t => weight (twistedValue N 0) (exponentOf (P t))).Finite) :
    IsEffective (∑ᶠ t, weight (twistedValue N 0) (exponentOf (P t))) := by
  intro n ℓ hn
  rcases lt_or_ge n N with hnN | hnN
  · rw [twistedCoeff_finsum hf hnN]
    have : IsEmpty {t // (exponentOf (P t) 0 : ℤ) = n ∧
        (exponentOf (P t) 2 : ZMod 0) - (exponentOf (P t) 1 : ZMod 0) = Int.cast ℓ} := by
      refine ⟨fun t => ?_⟩
      obtain ⟨h0, h1⟩ := t.2
      have e : exponentOf (P t.1) 1 = exponentOf (P t.1) 0 := by simp [exponentOf, hP t.1]
      rw [e] at h1
      have h2 : ((exponentOf (P t.1) 2 : ℤ) - (exponentOf (P t.1) 0 : ℤ) : ℤ) = ℓ :=
        (Int.cast_inj (α := ZMod 0)).1 (by push_cast; exact h1)
      omega
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · rw [twistedCoeff_apply, truncCoeff, if_neg fun e => not_lt.2 hnN e.2, LinearMap.zero_apply]

/-- Products of effective values are effective. -/
theorem IsEffective.mul {r r' : TwistedRing N 0} (h : IsEffective r) (h' : IsEffective r') :
    IsEffective (r * r') := by
  classical
  intro n ℓ hn
  rcases lt_or_ge n N with hnN | hnN
  swap
  · rw [twistedCoeff_apply, truncCoeff, if_neg fun e => not_lt.2 hnN e.2, LinearMap.zero_apply]
  have hsum : r' = ∑ b ∈ r'.coeff.support, AddMonoidAlgebra.single b (r'.coeff b) :=
    AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun l => by
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact Finsupp.notMem_support_iff.1 hl
  rw [hsum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [twistedCoeff_mul_homogeneous r (b := b) (fun l hl => by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hl]) hnN]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, rfl⟩ : ∃ c : ℤ, Int.cast c = b := ⟨ZMod.cast b, ZMod.intCast_zmod_cast b⟩
  rw [← Int.cast_sub]
  rcases lt_or_ge (i + (ℓ - c)) 0 with hi | hi
  · rw [h i _ hi, zero_mul]
  · have := h' (n - i) c (by omega)
    simp only [twistedCoeff_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this ⊢
    rw [this, mul_zero]

/-! ### The hook -/

/-- *The coefficient on the hook* of `s` at the level `a`. -/
def hookCoeff (s a : ℤ) (r : TwistedRing N 0) : ZMod 2 :=
  twistedCoeff N ((a - s).toNat : ℤ) (Int.cast (s - a)) r

variable {s a : ℤ} (ha : ((a - s).toNat : ℤ) < N)
include ha

/-- **A left factor of label zero** enters by its constant coefficient. -/
theorem hookCoeff_untwisted_mul {u r : TwistedRing N 0} (hu : ∀ ℓ, ℓ ≠ 0 → u.coeff ℓ = 0)
    (hr : IsEffective r) :
    hookCoeff s a (u * r) = twistedCoeff N 0 0 u * hookCoeff s a r := by
  rw [mul_comm u, hookCoeff, twistedCoeff_mul_homogeneous r hu ha, sub_zero,
    Finset.sum_eq_single ((a - s).toNat : ℤ)]
  · rw [sub_self, mul_comm, hookCoeff]
  · intro i hi hne
    rw [Finset.mem_Icc] at hi
    rw [hr i (s - a) (by omega), zero_mul]
  · intro hni
    exact absurd (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) hni

/-- **A right factor of the label `a' - a`** enters by the coefficient that joins the two
hooks. -/
theorem hookCoeff_mul_homogeneous {a' : ℤ} {r d : TwistedRing N 0} (hr : IsEffective r)
    (hd : ∀ ℓ, ℓ ≠ (Int.cast (a' - a)) → d.coeff ℓ = 0) (hde : IsEffective d) :
    hookCoeff s a (r * d) = hookCoeff s a' r *
      if (a' - s).toNat ≤ (a - s).toNat then
        twistedCoeff N ((a - s).toNat - (a' - s).toNat : ℤ) (Int.cast (a' - a)) d
      else 0 := by
  rw [hookCoeff, twistedCoeff_mul_homogeneous r hd ha, ← Int.cast_sub,
    show s - a - (a' - a) = s - a' by ring]
  have hzero : ∀ i ∈ Finset.Icc (0 : ℤ) ((a - s).toNat : ℤ), i ≠ ((a' - s).toNat : ℤ) →
      twistedCoeff N i (Int.cast (s - a')) r *
        twistedCoeff N (((a - s).toNat : ℤ) - i) (Int.cast (a' - a)) d = 0 := by
    intro i hi hne
    rw [Finset.mem_Icc] at hi
    rcases lt_or_ge (i + (s - a')) 0 with h | h
    · rw [hr i _ h, zero_mul]
    · rw [hde _ _ (by omega), mul_zero]
  split_ifs with hle
  · rw [Finset.sum_eq_single ((a' - s).toNat : ℤ) hzero
      fun hni => absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hni, hookCoeff]
  · rw [mul_zero, Finset.sum_eq_zero fun i hi => hzero i hi fun e => hle (by
      rw [Finset.mem_Icc] at hi
      omega)]

end KnotFloer.SurgeryFormula
