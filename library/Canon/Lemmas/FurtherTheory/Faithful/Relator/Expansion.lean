import Canon.Lemmas.FurtherTheory.Faithful.Relator.Jet

/-!
# Expansion of the values of words to second order

When the generators of a free group are moved by the exponentials of elements of the Lie algebra of
`SU(n)`, the values of the words are given by their jets up to terms of third order, uniformly in
the tuple.

## Main definitions

* `FurtherTheory.Faithful.Relator.Jet.approx`: the matrix of a jet.
* `FurtherTheory.Faithful.Relator.IsExpansion`: expansions to second order.

## Main results

* `FurtherTheory.Faithful.Relator.isExpansion_wordJet`: the expansion of the value of a word.
-/

open Filter Topology Matrix Asymptotics NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful.Relator

variable {n : ℕ}

/-- The matrix of a jet. -/
def Jet.approx (x : Jet n) : Matrix (Fin n) (Fin n) ℂ :=
  (1 + x.fst.1 + (1 / 2 : ℝ) • (x.fst.1 * x.fst.1 + x.snd.1)) * x.val.1

/-- The matrix of the inverse of a jet. -/
theorem Jet.approx_inv (x : Jet n) : x⁻¹.approx = star x.approx := by
  have h : star x.val.1 * x.fst.1 * x.val.1 * (star x.val.1 * x.fst.1 * x.val.1) =
      star x.val.1 * (x.fst.1 * x.fst.1) * x.val.1 := by
    simp only [mul_assoc]
    rw [← mul_assoc x.val.1, su_mul_star, one_mul]
  have h1 : (suAd n x.val⁻¹ x.fst).1 = star x.val.1 * x.fst.1 * x.val.1 := by
    rw [coe_suAd]
    exact congrArg _ (star_star _)
  have h2 : (suAd n x.val⁻¹ x.snd).1 = star x.val.1 * x.snd.1 * x.val.1 := by
    rw [coe_suAd]
    exact congrArg _ (star_star _)
  simp only [Jet.approx, Jet.val_inv, Jet.fst_inv, Jet.snd_inv, Submodule.coe_neg, h1, h2, neg_mul,
    mul_neg, neg_neg, h, StarMul.star_mul, star_add, star_one, star_smul, star_trivial, x.fst.2.1,
    x.snd.2.1]
  show (1 + -(star x.val.1 * x.fst.1 * x.val.1) + (1 / 2 : ℝ) •
    (star x.val.1 * (x.fst.1 * x.fst.1) * x.val.1 + -(star x.val.1 * x.snd.1 * x.val.1))) *
      star x.val.1 = _
  have h3 : ∀ Y : Matrix (Fin n) (Fin n) ℂ, star x.val.1 * Y * x.val.1 * star x.val.1 =
      star x.val.1 * Y := fun Y => by rw [mul_assoc, su_mul_star, mul_one]
  simp only [add_mul, neg_mul, smul_mul_assoc, h3, one_mul, mul_add, mul_one, mul_neg,
    mul_smul_comm]

variable {P : Type*} {l : Filter P} {s : P → ℝ}

/-- A family of special unitary matrices has an expansion to second order in a small quantity `s`
when it agrees with a family of jets up to terms of third order. -/
structure IsExpansion (l : Filter P) (s : P → ℝ) (A : P → specialUnitaryGroup (Fin n) ℂ)
    (J : P → Jet n) : Prop where
  sub : (fun p => (A p).1 - (J p).approx) =O[l] fun p => s p ^ 3
  fst : (fun p => (J p).fst.1) =O[l] s
  snd : (fun p => (J p).snd.1) =O[l] fun p => s p ^ 2

/-- Conjugation by special unitary matrices does not change the order of a family. -/
theorem isBigO_suAd {k : P → specialUnitaryGroup (Fin n) ℂ} {X : P → suAlgebra n} {r : P → ℝ}
    (hX : (fun p => (X p).1) =O[l] r) : (fun p => (suAd n (k p) (X p)).1) =O[l] r := by
  refine (isBigO_of_le l fun p => ?_).trans hX
  rw [coe_suAd, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (k p).2.1),
    CStarRing.norm_mem_unitary_mul _ (k p).2.1]

/-- The expansion of a product. -/
theorem IsExpansion.mul {A A' : P → specialUnitaryGroup (Fin n) ℂ} {J J' : P → Jet n}
    (hs : s =O[l] fun _ => (1 : ℝ)) (h : IsExpansion l s A J) (h' : IsExpansion l s A' J') :
    IsExpansion l s (fun p => A p * A' p) fun p => J p * J' p := by
  set D : P → Matrix (Fin n) (Fin n) ℂ := fun p => (J p).fst.1
  set C : P → Matrix (Fin n) (Fin n) ℂ := fun p => (J p).snd.1
  set E : P → Matrix (Fin n) (Fin n) ℂ := fun p => (suAd n (J p).val (J' p).fst).1
  set F : P → Matrix (Fin n) (Fin n) ℂ := fun p => (suAd n (J p).val (J' p).snd).1
  have hD : D =O[l] s := h.fst
  have hC : C =O[l] fun p => s p ^ 2 := h.snd
  have hE : E =O[l] s := isBigO_suAd h'.fst
  have hF : F =O[l] fun p => s p ^ 2 := isBigO_suAd h'.snd
  have h2 : ∀ {U V : P → Matrix (Fin n) (Fin n) ℂ}, U =O[l] s → V =O[l] s →
      (fun p => U p * V p) =O[l] fun p => s p ^ 2 := fun hU hV => by
    simpa only [sq] using hU.mul hV
  have h3 : ∀ {U V : P → Matrix (Fin n) (Fin n) ℂ}, U =O[l] s → (V =O[l] fun p => s p ^ 2) →
      (fun p => U p * V p) =O[l] fun p => s p ^ 3 := fun hU hV => by
    simpa only [← pow_succ'] using hU.mul hV
  have h3' : ∀ {U V : P → Matrix (Fin n) (Fin n) ℂ}, (U =O[l] fun p => s p ^ 2) → V =O[l] s →
      (fun p => U p * V p) =O[l] fun p => s p ^ 3 := fun hU hV => by
    simpa only [← pow_succ] using hU.mul hV
  have hs2 : (fun p => s p ^ 2) =O[l] s := by simpa [sq] using (isBigO_refl s l).mul hs
  have hDD := (h2 hD hD).add hC
  have hEE := (h2 hE hE).add hF
  refine ⟨?_, ?_, ?_⟩
  · -- the terms of third and fourth order of the product of the two jets
    have hR : (fun p => (1 / 2 : ℝ) • (D p * (E p * E p + F p)) +
        (1 / 2 : ℝ) • ((D p * D p + C p) * E p) +
        (1 / 4 : ℝ) • ((D p * D p + C p) * (E p * E p + F p))) =O[l] fun p => s p ^ 3 :=
      (((h3 hD hEE).const_smul_left (1 / 2 : ℝ)).add
        ((h3' hDD hE).const_smul_left (1 / 2 : ℝ))).add
          ((h3' hDD (hEE.trans hs2)).const_smul_left (1 / 4 : ℝ))
    have e : ∀ p, (J p).approx * (J' p).approx - (J p * J' p).approx =
        ((1 / 2 : ℝ) • (D p * (E p * E p + F p)) + (1 / 2 : ℝ) • ((D p * D p + C p) * E p) +
        (1 / 4 : ℝ) • ((D p * D p + C p) * (E p * E p + F p))) * (J p * J' p).val.1 := fun p => by
      have e1 : (J p).val.1 * (1 + (J' p).fst.1 + (1 / 2 : ℝ) •
          ((J' p).fst.1 * (J' p).fst.1 + (J' p).snd.1)) =
          (1 + E p + (1 / 2 : ℝ) • (E p * E p + F p)) * (J p).val.1 := by
        have e2 : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
            (J p).val.1 * Y * star (J p).val.1 * (J p).val.1 = (J p).val.1 * Y := fun Y => by
          rw [mul_assoc, su_star_mul, mul_one]
        have e3 : E p * E p * (J p).val.1 = (J p).val.1 * ((J' p).fst.1 * (J' p).fst.1) := by
          simp only [E, coe_suAd]
          rw [mul_assoc, e2, ← mul_assoc, e2, mul_assoc]
        simp only [add_mul, smul_mul_assoc, e3]
        simp only [E, F, coe_suAd, e2, mul_add, mul_one, one_mul, mul_smul_comm]
      have e4 : (J p).approx * (J' p).approx = (1 + D p + (1 / 2 : ℝ) • (D p * D p + C p)) *
          (1 + E p + (1 / 2 : ℝ) • (E p * E p + F p)) * (J p * J' p).val.1 := by
        rw [Jet.approx, Jet.approx, mul_assoc, ← mul_assoc (J p).val.1, e1]
        simp only [mul_assoc]
        rfl
      have e5 : (J p * J' p).approx = (1 + (D p + E p) + (1 / 2 : ℝ) • ((D p + E p) * (D p + E p) +
          (C p + F p + (D p * E p - E p * D p)))) * (J p * J' p).val.1 := rfl
      rw [e4, e5, ← sub_mul]
      congr 1
      simp only [add_mul, mul_add, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul,
        one_mul, mul_one]
      module
    have hb : ∀ k : P → specialUnitaryGroup (Fin n) ℂ, (fun p => (k p).1) =O[l] fun _ => (1 : ℝ) :=
      fun k => by
        refine IsBigO.of_bound ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ (Eventually.of_forall fun p => ?_)
        rw [norm_one (α := ℝ), mul_one, ← mul_one (k p).1,
          CStarRing.norm_mem_unitary_mul _ (k p).2.1]
    have hJ : (fun p => (J p).approx) =O[l] fun _ => (1 : ℝ) := by
      have h1 : (fun p => s p ^ 3) =O[l] fun _ => (1 : ℝ) := by simpa using hs.pow 3
      simpa using (hb A).sub (h.sub.trans h1)
    have e' : ∀ p, (A p * A' p).1 - (J p * J' p).approx = ((A p).1 - (J p).approx) * (A' p).1 +
        (J p).approx * ((A' p).1 - (J' p).approx) +
        ((J p).approx * (J' p).approx - (J p * J' p).approx) := fun p => by
      rw [Submonoid.coe_mul]
      noncomm_ring
    have hbA : ∀ {U : P → Matrix (Fin n) (Fin n) ℂ}, (U =O[l] fun p => s p ^ 3) →
        ∀ {V : P → Matrix (Fin n) (Fin n) ℂ}, (V =O[l] fun _ => (1 : ℝ)) →
        ((fun p => U p * V p) =O[l] fun p => s p ^ 3) ∧
          (fun p => V p * U p) =O[l] fun p => s p ^ 3 := fun hU V hV =>
      ⟨by simpa using hU.mul hV, by simpa using hV.mul hU⟩
    simp only [e', e]
    exact ((hbA h.sub (hb A')).1.add (hbA h'.sub hJ).2).add (hbA hR (hb fun p =>
      (J p * J' p).val)).1
  · exact hD.add hE
  · exact (hC.add hF).add ((h2 hD hE).sub (h2 hE hD))

/-- The expansion of the inverse. -/
theorem IsExpansion.inv {A : P → specialUnitaryGroup (Fin n) ℂ} {J : P → Jet n}
    (h : IsExpansion l s A J) : IsExpansion l s (fun p => (A p)⁻¹) fun p => (J p)⁻¹ where
  sub := by
    refine (isBigO_of_le l fun p => ?_).trans h.sub
    rw [Jet.approx_inv, ← norm_star ((A p).1 - (J p).approx), star_sub]
    rfl
  fst := (isBigO_suAd h.fst).neg_left
  snd := (isBigO_suAd h.snd).neg_left

/-- The expansion of the exponential. -/
theorem isExpansion_suExp {X : P → suAlgebra n} {k : P → specialUnitaryGroup (Fin n) ℂ}
    (hs : Tendsto s l (𝓝 0)) (hX : (fun p => (X p).1) =O[l] s) :
    IsExpansion l s (fun p => suExp (X p) * k p) fun p => ⟨k p, X p, 0⟩ where
  sub := by
    have h1 : (fun y : Matrix (Fin n) (Fin n) ℂ => exp y - (1 + y + (1 / 2 : ℝ) • (y * y)))
        =O[𝓝 0] fun y => ‖y‖ ^ 3 := by
      refine ((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)).isBigO_sub_partialSum_pow 3).congr_left
        fun y => ?_
      simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq, sq]
    have h2 := (h1.comp_tendsto (hX.trans_tendsto hs)).trans (hX.norm_left.pow 3)
    refine (isBigO_of_le l fun p => ?_).trans h2
    have h3 : (suExp (X p) * k p).1 - Jet.approx ⟨k p, X p, 0⟩ =
        (exp (X p).1 - (1 + (X p).1 + (1 / 2 : ℝ) • ((X p).1 * (X p).1))) * (k p).1 := by
      rw [sub_mul, Jet.approx, Submonoid.coe_mul, coe_suExp]
      simp
    rw [h3, CStarRing.norm_mul_mem_unitary _ (k p).2.1]
    rfl
  fst := hX
  snd := by
    simpa using isBigO_zero _ _

/-- **The expansion of the value of a word** at a tuple that is moved by exponentials. -/
theorem isExpansion_wordJet {S : Type*} {a : P → S → specialUnitaryGroup (Fin n) ℂ}
    {X : P → S → suAlgebra n} (hs : Tendsto s l (𝓝 0))
    (hX : ∀ x, (fun p => (X p x).1) =O[l] s) (w : FreeGroup S) :
    IsExpansion l s (fun p => FreeGroup.lift (fun x => suExp (X p x) * a p x) w)
      fun p => wordJet (a p) (X p) w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [map_one]
    exact ⟨by simpa [Jet.approx] using isBigO_zero _ _, by simpa using isBigO_zero _ _,
      by simpa using isBigO_zero _ _⟩
  | of x =>
    simp only [FreeGroup.lift_apply_of, wordJet_of]
    exact isExpansion_suExp hs (hX x)
  | inv_of x h => simpa only [map_inv] using h.inv
  | mul v w hv hw => simpa only [map_mul] using hv.mul (hs.isBigO_one ℝ) hw

end FurtherTheory.Faithful.Relator
