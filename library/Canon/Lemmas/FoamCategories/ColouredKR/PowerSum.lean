import Canon.FoamCategories.MarkedWeb
import Mathlib.Tactic.LinearCombination

/-!
# Telescoping the power sum over the rows of a web

The power sum in elementary symmetric polynomials is the only polynomial with its value at them,
the telescoping quotients of a polynomial give back the difference of its values, and so the rows
of a web add up to the differences of the power sums leaving and entering its vertices.

## Main results

* `FoamCat.MarkedWeb.sum_rowLeft_mul_rowRight_eq`: the potential as a sum over the vertices.
-/

open MvPolynomial

namespace FoamCat

variable (k : Type*) [CommRing k]

/-- The value of the power sum in elementary symmetric polynomials at these. -/
theorem aeval_esymm_powerSum (n r : ℕ) :
    aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)) (powerSumInElementary k r n) =
      psum (Fin r) k (n + 1) :=
  (esymmAlgHom_apply ..).symm.trans
    (congrArg Subtype.val ((esymmAlgEquiv (Fin r) k (Fintype.card_fin r)).apply_symm_apply _))

/-- A polynomial with the value of the power sum at the elementary symmetric polynomials is the
power sum in them. -/
theorem powerSumInElementary_unique {n r : ℕ} {P : MvPolynomial (Fin r) k}
    (h : aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)) P = psum (Fin r) k (n + 1)) :
    powerSumInElementary k r n = P := by
  rw [powerSumInElementary, AlgEquiv.symm_apply_eq]
  exact Subtype.ext (h.symm.trans (esymmAlgHom_apply ..).symm)

/-- A difference quotient times the difference of the points. -/
theorem differenceQuotient_mul_sub {A : Type*} [CommRing A] (p : Polynomial A) (a b : A) :
    p.differenceQuotient a b * (a - b) = p.eval a - p.eval b := by
  have h := congrArg (Polynomial.eval a) ((Polynomial.mul_divByMonic_eq_iff_isRoot
    (a := b) (p := p - Polynomial.C (p.eval b))).2 (by simp))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [mul_comm, Polynomial.differenceQuotient]
  exact h

variable {k}

/-- The telescoping quotients give back the difference of the values. -/
theorem sum_telescopingQuotient_mul_eq {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) :
    ∑ i, telescopingQuotient k h a b i * (a i - b i) = aeval a h - aeval b h := by
  let mix : ℕ → Fin m → A := fun n l => if (l : ℕ) < n then b l else a l
  have step : ∀ i : Fin m, telescopingQuotient k h a b i * (a i - b i) =
      aeval (mix i) h - aeval (mix ((i : ℕ) + 1)) h := fun i => by
    have point : ∀ x n, (∀ l : Fin m,
        Polynomial.eval x (if l < i then Polynomial.C (b l) else if l = i then Polynomial.X
          else Polynomial.C (a l)) = mix n l) →
        Polynomial.eval x (aeval (fun l : Fin m => if l < i then Polynomial.C (b l)
          else if l = i then Polynomial.X else Polynomial.C (a l)) h) = aeval (mix n) h :=
      fun x n hx => by
        rw [← Polynomial.coe_aeval_eq_eval,
          ← AlgHom.coe_restrictScalars' (R := k) (Polynomial.aeval x), ← AlgHom.comp_apply,
          comp_aeval]
        exact congrArg (fun g => aeval g h) (_root_.funext fun l =>
          (Polynomial.coe_aeval_eq_eval x ▸ hx l))
    rw [telescopingQuotient, differenceQuotient_mul_sub, point _ (i : ℕ), point _ ((i : ℕ) + 1)]
    · intro l
      simp only [mix, Fin.lt_def, Fin.ext_iff]
      split_ifs <;> simp_all [Fin.ext_iff] <;> first | omega | (congr 1; exact Fin.ext (by omega))
    · intro l
      simp only [mix, Fin.lt_def, Fin.ext_iff]
      (split_ifs <;> simp_all [Fin.ext_iff]); first | omega | (congr 1; exact Fin.ext (by omega))
  rw [Finset.sum_congr rfl fun i _ => step i,
    Fin.sum_univ_eq_sum_range fun n => aeval (mix n) h - aeval (mix (n + 1)) h,
    Finset.sum_range_sub']
  simp [mix]

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (K : Type) [CommRing K]

/-- The rows of a web add up to the differences of the power sums at its vertices. -/
theorem sum_rowLeft_mul_rowRight_eq (N : ℕ) :
    ∑ r, W.rowLeft K N r * W.rowRight K r = ∑ v,
      (aeval (fun i : Fin (W.size v) => W.esymmUnion K (W.outs v) ((i : ℕ) + 1))
          (powerSumInElementary K (W.size v) N) -
        aeval (fun i : Fin (W.size v) => W.esymmUnion K (W.ins v) ((i : ℕ) + 1))
          (powerSumInElementary K (W.size v) N)) := by
  simp only [← sum_telescopingQuotient_mul_eq]
  rw [← Fintype.sum_sigma' fun v i => telescopingQuotient K (powerSumInElementary K (W.size v) N)
      (fun i => W.esymmUnion K (W.outs v) ((i : ℕ) + 1))
      (fun i => W.esymmUnion K (W.ins v) ((i : ℕ) + 1)) i *
      (W.esymmUnion K (W.outs v) ((i : ℕ) + 1) - W.esymmUnion K (W.ins v) ((i : ℕ) + 1))]
  exact (finSigmaFinEquiv.symm : Fin W.numRows ≃ Σ v, Fin (W.size v)).sum_comp
    fun s => telescopingQuotient K (powerSumInElementary K (W.size s.1) N)
      (fun i => W.esymmUnion K (W.outs s.1) ((i : ℕ) + 1))
      (fun i => W.esymmUnion K (W.ins s.1) ((i : ℕ) + 1)) s.2 *
      (W.esymmUnion K (W.outs s.1) ((s.2 : ℕ) + 1) - W.esymmUnion K (W.ins s.1) ((s.2 : ℕ) + 1))

end MarkedWeb

end FoamCat
