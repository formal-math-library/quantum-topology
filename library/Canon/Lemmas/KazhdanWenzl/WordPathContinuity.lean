/-
The path elements of the Hecke algebras act continuously on words where their tableau is regular.
-/
import Canon.Lemmas.KazhdanWenzl.WordContinuity
import Canon.Lemmas.KazhdanWenzl.WordPathElement

/-!
# Continuity of the path elements on words

The path element `QuantumGroup.OqSL.pathElt q n m S` of a standard tableau `S` is a product of
Lagrange polynomials in the Jucys–Murphy elements, whose coefficients are rational functions of
the quantum integers at `q ^ 2`. The quantum integers are continuous functions of `q`
(`QuantumGroup.OqSL.continuous_qnum_sq`), and the denominators do not vanish at a parameter `ζ`
at which the tableau is regular. Hence the family of the path elements of `S` acts continuously
on words at `ζ` (`QuantumGroup.OqSL.wordContinuousAt_pathElt`), so that identities on words
between path elements pass from the admissible parameters to `ζ`.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial

namespace QuantumGroup

namespace OqSL

/-- The quantum integers at `p ^ 2` are continuous functions of the unit `p`. -/
theorem continuous_qnum_sq (d : ℤ) : Continuous fun p : ℂˣ => qnum (p ^ 2) d := by
  unfold qnum
  split_ifs
  · exact continuous_finsetSum _ fun i _ =>
      (Units.continuous_val.comp (continuous_pow 2)).pow i
  · exact ((Units.continuous_val.comp ((continuous_pow 2).zpow d)).mul
      (continuous_finsetSum _ fun i _ =>
        (Units.continuous_val.comp (continuous_pow 2)).pow i)).neg

/-- The family of the elements of a standard tableau acts continuously on words at every
parameter at which the tableau is regular. -/
theorem wordContinuousAt_pathElt (n : ℕ) : ∀ {m : ℕ} (ζ : ℂˣ) {S : Std m},
    IsRegular (ζ ^ 2) n S → WordContinuousAt n (fun p : ℂˣ => pathElt p n m S) ζ := by
  intro m
  induction m with
  | zero =>
    intro ζ S _
    simp only [pathElt_zero]
    exact wordContinuousAt_one n 0 ζ
  | succ m ih =>
    intro ζ S hS
    obtain ⟨h1, -, h3⟩ := (isRegular_succ_iff _ _ S).1 hS
    simp only [pathElt_succ]
    refine (ih ζ h1).incl.mul ?_
    -- the Lagrange polynomial at the Jucys–Murphy element is a product of linear factors
    have key : ∀ p : ℂˣ, aeval (pathJm p (m + 1) m)
          (lagPoly (p ^ 2) n S.trunc.shape (S.content (Fin.last m))) =
        ((((addContents n S.trunc.shape).erase (S.content (Fin.last m))).toList.map
          fun (c' : ℤ) (p : ℂˣ) =>
            Ring.inverse (qnum (p ^ 2) (S.content (Fin.last m)) - qnum (p ^ 2) c') •
              (pathJm p (m + 1) m - qnum (p ^ 2) c' • 1)).map fun z => z p).prod := by
      intro p
      rw [lagPoly, ← Finset.prod_map_toList, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun c' _ => ?_
      simp only [Function.comp_apply, map_mul, map_sub, aeval_C, aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp only [key]
    refine WordContinuousAt.list_prod fun z hz => ?_
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hz
    rw [Finset.mem_toList] at hc'
    refine WordContinuousAt.smul ?_
      ((wordContinuousAt_jm n (m + 1) m ζ).sub
        ((wordContinuousAt_one n (m + 1) ζ).smul (continuous_qnum_sq c').continuousAt))
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_qnum_sq _).continuousAt.sub (continuous_qnum_sq c').continuousAt).inv₀
      (h3 c' hc').ne_zero

end OqSL

end QuantumGroup
