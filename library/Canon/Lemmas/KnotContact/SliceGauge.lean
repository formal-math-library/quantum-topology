import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.Braid.ExponentSum
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The redundancy of the variable `V` for knots

For a braid whose closure is a knot the augmentable points in the variables `(λ, μ, U, V)` are
those that the map `(λ, μ, U, V) ↦ (λ V, μ V, U V)` carries to the augmentable points with
`V = 1`: multiplying the second weight matrix by `V` is absorbed by a scaling of the strands,
which on a single cycle matters only through its product.
-/

noncomputable section

namespace KnotContact

open NgDGA

/-- The exponent sum gives the sign of the permutation of a braid. -/
theorem sign_toPerm_eq_negOnePow {n : ℕ} (β : Braid.BraidGroup n) :
    Equiv.Perm.sign (Braid.BraidGroup.toPerm n β) =
      Int.negOnePow (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) := by
  induction β using braid_induction with
  | h1 => simp
  | hmul a b ha hb => rw [map_mul, map_mul, map_mul, toAdd_mul, Int.negOnePow_add, ha, hb]
  | hσ i =>
    rw [Braid.BraidGroup.toPerm_σ_eq_swap, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  | hσ' i =>
    rw [map_inv, map_inv, map_inv, Braid.BraidGroup.toPerm_σ_eq_swap,
      Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp

/-- For a braid on `m + 1` strands whose permutation is one cycle the exponent sum minus the
number of strands is odd. -/
theorem even_exponentSum_sub {m : ℕ} (β : Braid.BraidGroup (m + 1))
    (hβ : ∀ i j, (Braid.BraidGroup.toPerm (m + 1) β).SameCycle i j) :
    Even (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (m + 1) β) - (m + 1 : ℕ) + 1) := by
  have hsign := sign_toPerm_eq_negOnePow β
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (Braid.BraidGroup.toPerm 1 β) 1, map_one, eq_comm,
      Int.negOnePow_eq_one_iff] at hsign
    simpa using hsign
  · have hmoved : ∀ i, Braid.BraidGroup.toPerm (m + 1) β i ≠ i := by
      intro i hi
      have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨j, hj⟩ := exists_ne i
      exact hj ((hβ i j).eq_of_left hi).symm
    have hcyc : (Braid.BraidGroup.toPerm (m + 1) β).IsCycle :=
      ⟨0, hmoved 0, fun j _ => hβ 0 j⟩
    have hsupp : (Braid.BraidGroup.toPerm (m + 1) β).support = Finset.univ :=
      Finset.eq_univ_of_forall fun i => Equiv.Perm.mem_support.2 (hmoved i)
    rw [hcyc.sign, hsupp, Finset.card_univ, Fintype.card_fin] at hsign
    have h2 : Int.negOnePow (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (m + 1) β)) =
        Int.negOnePow (m : ℤ) := by
      rw [← hsign, pow_succ, Int.negOnePow_def]
      simp
    rw [Int.negOnePow_eq_iff] at h2
    push_cast
    simpa [sub_add] using h2

variable {R : Type*} [CommRing R]

/-- Multiplying all scalings by `V` absorbs the factor `V` of the second weight matrix. -/
theorem augments_mul_left_iff {n : ℕ} {μ U V : Rˣ} {β : Braid.BraidGroup n} {l : Fin n → Rˣ}
    {ε : CordAlg R (Fin n) →ₐ[R] R} :
    Augments (augWeight ((μ * V : Rˣ) : R) (U * V : Rˣ) 1 n)
        ((braidTwist R n β : Twist R (Fin n)) * scaleTwist (fun i => V * l i)) ε ↔
      Augments (augWeight (μ : R) U V n)
        ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l) ε := by
  have hA : (augWeight ((μ * V : Rˣ) : R) (U * V : Rˣ) 1 n).mA.map ε =
      (augWeight (μ : R) U V n).mA.map ε := by
    ext i j
    by_cases h : i = j
    · simp [Weight.mA, weighted, augWeight, h, mul_comm]
    · simp [Weight.mA, weighted, augWeight, h, mul_comm]
  have hH : (augWeight ((μ * V : Rˣ) : R) (U * V : Rˣ) 1 n).mH.map ε =
      (V : R) • (augWeight (μ : R) U V n).mH.map ε := by
    ext i j
    by_cases h : i = j
    · simp [Weight.mH, weighted, augWeight, h]; ring
    · by_cases h' : i < j <;> simp [Weight.mH, weighted, augWeight, h, h'] <;> ring
  have hφ : (scaleTwist (fun i => V * l i) : Twist R (Fin n)).φ = (scaleTwist l).φ := by
    ext p
    simp only [scaleTwist, FreeAlgebra.lift_ι_apply, Function.comp_apply]
    rw [show V * l p.1.1 * (V * l p.1.2)⁻¹ = l p.1.1 * (l p.1.2)⁻¹ by
      rw [mul_inv_rev, mul_comm V, mul_assoc, mul_comm (l p.1.2)⁻¹, mul_inv_cancel_left]]
  have hLR : ((braidTwist R n β : Twist R (Fin n)) * scaleTwist (fun i => V * l i)).L.map ε =
        (V : R) • ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l).L.map ε ∧
      ((braidTwist R n β : Twist R (Fin n)) * scaleTwist (fun i => V * l i)).R'.map ε =
        ((V⁻¹ : Rˣ) : R) • ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l).R'.map ε := by
    constructor <;> ext i j <;>
      simp [Twist.mul_L, Twist.mul_R', scaleTwist, Matrix.mul_apply, Matrix.diagonal_apply,
        apply_ite, mul_inv_rev, mul_comm, mul_assoc]
  constructor <;> rintro ⟨hfix, hl, hr⟩
  · refine ⟨by simpa [Twist.mul_φ, hφ] using hfix, ?_, ?_⟩
    · rw [hH, hA, hLR.1, Matrix.smul_mul] at hl
      exact V.isUnit.smul_left_cancel.1 hl
    · rw [hA, hH, hLR.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_smul] at hr
      exact hr
  · refine ⟨by simpa [Twist.mul_φ, hφ] using hfix, ?_, ?_⟩
    · rw [hH, hA, hLR.1, Matrix.smul_mul, hl]
    · rw [hA, hH, hLR.2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_smul, hr]

/-- For a knot braid a point is augmentable exactly when its image with `V = 1` is. -/
theorem isAugmentablePoint_slice_iff {m : ℕ} (β : Braid.BraidGroup (m + 1))
    (hβ : ∀ i j, (Braid.BraidGroup.toPerm (m + 1) β).SameCycle i j) (lam μ U V : Rˣ) :
    IsAugmentablePoint lam μ U V β ↔
      IsAugmentablePoint (lam * V) (μ * V) (U * V) 1 β := by
  obtain ⟨k, hk⟩ := even_exponentSum_sub β hβ
  have hprod : ∏ i, V * longitudeScale lam μ U V β i =
      ∏ i, longitudeScale (lam * V) (μ * V) (U * V) 1 β i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [longitudeScale, Fin.val_eq_zero_iff, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    set e := Multiplicative.toAdd (Braid.BraidGroup.exponentSum (m + 1) β)
    rw [show (e - (m + 1 : ℕ) + 1) / 2 = k by omega, inv_one, mul_one, mul_zpow μ V e,
      mul_zpow U V (-k), mul_zpow U V⁻¹ (-k), zpow_neg V, inv_zpow' V, neg_neg]
    rw [← zpow_natCast V (m + 1)]
    have he : e = 2 * k + (m : ℤ) := by push_cast at hk; omega
    rw [show V ^ ((m + 1 : ℕ) : ℤ) * (lam * μ ^ e * (U ^ (-k) * V ^ k)) =
      lam * μ ^ e * U ^ (-k) * (V ^ ((m + 1 : ℕ) : ℤ) * V ^ k) by ac_rfl,
      show lam * V * (μ ^ e * V ^ e) * (U ^ (-k) * (V ^ k)⁻¹) =
      lam * μ ^ e * U ^ (-k) * (V ^ (1 : ℤ) * V ^ e * (V ^ k)⁻¹) by rw [zpow_one]; ac_rfl]
    rw [← zpow_add, ← zpow_add, ← zpow_neg, ← zpow_add, he]
    congr 2
    push_cast
    ring
  constructor
  · rintro ⟨ε, h⟩
    exact Augmentable.of_prod_eq hβ hprod ⟨ε, augments_mul_left_iff.2 h⟩
  · intro h
    obtain ⟨ε, h⟩ := Augmentable.of_prod_eq hβ hprod.symm h
    exact ⟨ε, augments_mul_left_iff.1 h⟩

/-- The braid of a word whose closure is a knot: the augmentation set is the inverse image of its
slice at `V = 1`, a subset of `(ℂˣ)³`, under `(λ, μ, U, V) ↦ (λ V, μ V, U V)`. -/
theorem mem_augmentationSet_iff_slice {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : ∀ i j, (Braid.BraidGroup.toPerm (m + 1)
      (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))).SameCycle i j) (p : Fin 4 → ℂ) :
    p ∈ augmentationSet (m + 1) w ↔
      (∀ i, p i ≠ 0) ∧ ![p 0 * p 3, p 1 * p 3, p 2 * p 3, 1] ∈ augmentationSet (m + 1) w := by
  simp only [mem_augmentationSet_iff, show IsKnotWord (m + 1) w from ⟨m.succ_pos, hw⟩, true_and]
  constructor
  · rintro ⟨lam, μ, U, V, rfl, h⟩
    refine ⟨fun i => by fin_cases i <;> simp, lam * V, μ * V, U * V, 1, ?_,
      (isAugmentablePoint_slice_iff _ hw lam μ U V).1 h⟩
    simp [Matrix.cons_val_two, Matrix.cons_val_three]
  · rintro ⟨h0, lam', μ', U', V', he, h⟩
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have e3 := congrFun he 3
    simp [Matrix.cons_val_two, Matrix.cons_val_three] at e0 e1 e2 e3
    refine ⟨Units.mk0 _ (h0 0), Units.mk0 _ (h0 1), Units.mk0 _ (h0 2), Units.mk0 _ (h0 3),
      by funext i; fin_cases i <;> rfl, ?_⟩
    rw [isAugmentablePoint_slice_iff _ hw]
    have hV : V' = 1 := Units.ext (by simpa using e3.symm)
    subst hV
    convert h using 1 <;> ext <;> simp [e0, e1, e2]

end KnotContact
