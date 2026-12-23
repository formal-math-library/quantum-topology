/-
The correlators of a torus knot as evaluated cumulants.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.TorusKnot.Correlator
import Canon.Lemmas.Homfly.TorusKnot.ExpansionCoefficient
import Canon.Lemmas.Homfly.TorusKnot.FramingOperator
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.Homfly.TorusKnot.Weight

/-!
# The values of framed products

The framing operator takes a product of power sums to a framed product and a Schur function to a
multiple of itself, so `s_V ↦ q^(f κ_V / 2) dim_q V` takes a product of power sums to the
evaluated framed product.  Hence the connected correlators are the evaluated cumulants, only the
powers `2 g - 2 + h` of the coupling occur in them, and their coefficients are expansion
coefficients.

## Main results

* `Homfly.TorusKnot.twistedDimension_prod_powerSum`: the values at products of power sums.
* `Homfly.TorusKnot.orderedCorrelator_eq_evalStar_cumulant`: the correlators.
* `Homfly.TorusKnot.exists_genus_of_coeff_connectedCorrelator_ne_zero`: the powers of the
  coupling.
* `Homfly.TorusKnot.coeff_orderedCorrelator`: the coefficients.
-/

noncomputable section

open SymmetricFunction

namespace Homfly.TorusKnot

/-- The map `s_V ↦ q^(f κ_V / 2) dim_q V` through the framing operator. -/
theorem twistedDimension_eq_evalStar_framing (f : ℂ) (l : ℂˣ) (G : MvPolynomial ℕ ℚ) :
    twistedDimension f l G = evalStar l (framing f (specializePowerSum
      (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ))) G)) := by
  conv_rhs => rw [← (schurBasis ℚ).linearCombination_repr G]
  rw [twistedDimension, Module.Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have hlin : ∀ (c : ℚ) (H : MvPolynomial ℕ (LaurentSeries ℂ)),
      evalStar l (framing f (c • H)) = c • evalStar l (framing f H) := fun c H => by
    have hC : algebraMap ℚ (MvPolynomial ℕ (LaurentSeries ℂ)) c =
        MvPolynomial.C (algebraMap ℚ (LaurentSeries ℂ) c) :=
      RingHom.congr_fun (RingHom.ext_rat _ (MvPolynomial.C.comp (algebraMap ℚ (LaurentSeries ℂ)))) c
    rw [Algebra.smul_def c H, hC, ← MvPolynomial.smul_eq_C_mul, map_smul,
      MvPolynomial.smul_eq_C_mul, map_mul, ratSMul_eq_C_mul]
    congr 1
    rw [evalStar, MvPolynomial.eval_C, eq_ratCast, map_ratCast]
  rw [schurBasis_apply, map_smul, hlin, framing_schur, MvPolynomial.smul_eq_C_mul, map_mul]
  have hv : evalStar l (specializePowerSum
      (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries ℂ))) (schur ℚ V)) =
      quantumDimension l V := by
    rw [← evalStar_schur l V, ringHom_specializePowerSum (K := MvPolynomial ℕ ℚ)
      (L := MvPolynomial ℕ (LaurentSeries ℂ)) (MvPolynomial.map (algebraMap ℚ _))]
    simp only [MvPolynomial.map_X]
  rw [hv, evalStar, MvPolynomial.eval_C, expPow_eq_qPow, mul_comm f]

/-- The framing of a product of power sums is a framed product. -/
theorem framing_prod_powerSum {F : Type*} [Field F] [Algebra ℚ F] {f : F} (hf : f ≠ 0)
    (L : List ℕ+) :
    framing f (specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries F)))
        (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod) =
      framedProduct f (L.map fun w : ℕ+ => ((w : ℕ) : ℤ)) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, map_one, framing_one]; rfl
  | cons w L ih =>
    have hp : specializePowerSum
        (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries F)))
        (powerSum ℚ (w : ℕ)) = MvPolynomial.X ((w : ℕ) - 1) := by
      have h := specializePowerSum_apply_powerSum
        (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ (LaurentSeries F))) ((w : ℕ) - 1)
      rwa [Nat.sub_add_cancel (show 1 ≤ (w : ℕ) from w.pos)] at h
    have hne : varsigma (f * ((w : ℕ) : F)) ≠ 0 :=
      varsigma_ne_zero (mul_ne_zero hf (Nat.cast_ne_zero.2 w.pos.ne'))
    rw [List.map_cons, List.prod_cons, map_mul, hp, List.map_cons, framedProduct_cons, ← ih,
      Int.cast_natCast, ← varsigma_mul_framing_X_mul f w.pos, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hne, map_one, one_mul]

/-- **The values at products of power sums** are the evaluated framed products. -/
theorem twistedDimension_prod_powerSum {f : ℂ} (hf : f ≠ 0) (l : ℂˣ) (L : List ℕ+) :
    twistedDimension f l (L.map fun w : ℕ+ => powerSum ℚ (w : ℕ)).prod =
      evalStar l (framedProduct f (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))) := by
  rw [twistedDimension_eq_evalStar_framing, framing_prod_powerSum hf]

/-- The correlators are the evaluated cumulants of the framed products. -/
theorem orderedCorrelator_eq_evalStar_cumulant {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (l : ℂˣ)
    {h : ℕ} (w₀ : ℕ+) (w : Fin h → ℕ+) :
    orderedCorrelator (colouredTorusKnot P Q l) (Fin.cons w₀ w) =
      HahnSeries.C (∏ i, (l : ℂ) ^ (Q * ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ)) /
          (((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) : ℂ)) *
        evalStar l (cumulant (framedProduct ((Q : ℂ) / P)) ((P : ℤ) * (w₀ : ℕ))
          (List.ofFn fun i => (P : ℤ) * (w i : ℕ))) := by
  have hf : (Q : ℂ) / P ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 hQ.ne') (Nat.cast_ne_zero.2 hP.ne')
  rw [orderedCorrelator_colouredTorusKnot Q l hP (twistedDimension_prod_powerSum hf l)]
  congr 1
  exact (map_connectedPart (evalStar l) (fun S => framedProduct ((Q : ℂ) / P) (_ :: S))
    (framedProduct ((Q : ℂ) / P)) rfl _).symm

/-- **A correlator of `h` parts has only the powers `2 g - 2 + h` of the coupling.** -/
theorem exists_genus_of_coeff_connectedCorrelator_ne_zero {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (l : ℂˣ) (h : ℕ) (hh : 0 < h) (w : Fin h → ℕ+) (n : ℤ)
    (hn : (connectedCorrelator (colouredTorusKnot P Q l) w).coeff n ≠ 0) :
    ∃ g : ℕ, n = 2 * (g : ℤ) - 2 + h := by
  rw [coeff_connectedCorrelator_eq_mul] at hn
  replace hn := right_ne_zero_of_mul hn
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [← Fin.cons_self_tail w, orderedCorrelator_eq_evalStar_cumulant hP hQ,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at hn
  obtain ⟨g, hg⟩ := exists_genus_of_coeff_evalStar_cumulant_ne_zero l _ _ _ (right_ne_zero_of_mul hn)
  exact ⟨g, by simpa using hg⟩

/-- **The coefficients of the correlators** are expansion coefficients. -/
theorem coeff_orderedCorrelator {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (l : ℂˣ) (g : ℕ) {h : ℕ}
    (w₀ : ℕ+) (w : Fin h → ℕ+) :
    (orderedCorrelator (colouredTorusKnot P Q l) (Fin.cons w₀ w)).coeff
        (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) =
      (∏ i, (l : ℂ) ^ (Q * ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ)) /
          (((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) : ℂ)) *
        (l : ℂ) ^ (-((P : ℤ) * (w₀ : ℕ) + ∑ i, (P : ℤ) * (w i : ℕ))) *
        expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2) g ((P : ℤ) * (w₀ : ℕ))
          (List.ofFn fun i => P.toPNat hP * w i) := by
  set f : ℂ := (Q : ℂ) / P
  set K := List.ofFn fun i => P.toPNat hP * w i with hK
  have hm : 0 < (P : ℤ) * (w₀ : ℕ) := by positivity
  have hcast : ∀ x : ℕ+, (((P.toPNat hP * x : ℕ+) : ℕ) : ℤ) = (P : ℤ) * (x : ℕ) := fun x => by
    rw [PNat.mul_coe, Nat.cast_mul]
    rfl
  have hints : toInts K = List.ofFn fun i => (P : ℤ) * (w i : ℕ) := by
    rw [hK, toInts, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => hcast _)
  have hneg : negWeight ((P : ℤ) * (w₀ : ℕ)) K = 0 := by
    rcases K with _ | ⟨k, _ | ⟨k', A⟩⟩
    · rfl
    · exact if_neg (by omega)
    · rfl
  have hpos : ((posPart ((P : ℤ) * (w₀ : ℕ)) : ℕ+) : ℤ) = (P : ℤ) * (w₀ : ℕ) := by
    rw [posPart, PNat.toPNat'_coe (by omega)]
    omega
  have hfull : fullCumulant f ((P : ℤ) * (w₀ : ℕ)) K =
      cumulant (framedProduct f) ((P : ℤ) * (w₀ : ℕ))
        (List.ofFn fun i => (P : ℤ) * (w i : ℕ)) := by
    have h1 := cumulant_map (fun k : ℕ+ => (k : ℤ)) (framedProduct f) rfl
      (posPart ((P : ℤ) * (w₀ : ℕ))) K
    rw [← toInts, hints, hpos] at h1
    rw [fullCumulant, if_pos hm, hneg, map_zero, add_zero, h1]
    rfl
  have hsum : exponentSum K = ∑ i, (P : ℤ) * (w i : ℕ) := by
    have hexp : ∀ A : List ℕ+, exponentSum A = (A.map fun k : ℕ+ => ((k : ℕ) : ℤ)).sum := fun A => by
      induction A <;> simp_all [exponentSum]
    rw [hexp, hK, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hcast _
  rw [orderedCorrelator_eq_evalStar_cumulant hP hQ, expansionCoeff, genusCoeff, hfull, hsum,
    evalStar_eq_evalScaled,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, zpow_neg,
    show (2 * (g : ℤ) - 1 + (K.length : ℤ)) = 2 * (g : ℤ) - 2 + (h + 1 : ℕ) by
      rw [hK, List.length_ofFn]; push_cast; ring,
    mul_assoc (∏ i, _), inv_mul_cancel_left₀ (zpow_ne_zero _ l.ne_zero)]

end Homfly.TorusKnot
