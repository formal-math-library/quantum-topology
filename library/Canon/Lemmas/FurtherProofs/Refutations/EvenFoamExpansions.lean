import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.KashiwaraVergne.EvenSolution
import Canon.Lemmas.WFoam.Wen.FromExpansion

/-!
# Even Kashiwara–Vergne solutions do not have the printed Duflo function

Theorem 4.8 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, is a
bijection from expansions of the w-tangled foams to solutions of the Kashiwara–Vergne problem with
an even Duflo function `a`. By the end of its proof `a = -2 c` when the value on the cap is the
exponential of the wheels of `c`. With this formula the theorem, as we read and formalise it, fails in Lean.

**The witness** is an expansion that the bijection sends to an even solution; such a solution exists
(`KV.exists_isSolution_even`). Its Duflo function begins with `x² / 48`, like that of every solution
(`KV.coeff_two_of_isDufloFunction`). The equations for the values on the vertex and on the cap give
`a = 2 c` (`WFoamB.IsHomomorphicExpansion.coeff_smul_eq_two_smul_component`). So `c` begins with
`x² / 96`, and `-2 c` with `-x² / 48`.

**The sign is lost** in Proposition 3.27. By Definition 3.21 the divergence of `D` is the lower tree
of `D` less the upper one; the last line of the proof of the proposition has the upper tree less the
lower one. Hence `e^{uD} (e^{uD})*` is `e^{-j}` and not `e^{j}`
(`WFoamB.StrandWords.vertex_mul_adjointSeries`), and by unitarity the wheels on the vertex are those
of `j / 2` and not of `-j / 2`. The theorem with `a = 2 c` is true:
`FurtherProofs.expansions_wTF_equiv_evenSolutions`.

## Main results

* `FurtherProofs.not_expansions_wTF_equiv_even_solutions`: the theorem as printed, in our formal reading, has a counterexample in Lean.
-/

namespace FurtherProofs

open KV WFoamB

/-- **Theorem 4.8 with the printed Duflo function fails as we read it.** In degree two the Duflo function of
each solution is twice the series of the wheels on the cap, and it is not zero there. -/
theorem not_expansions_wTF_equiv_even_solutions :
    ¬ ((∃ Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
        IsHomomorphicExpansion ℚ Z ∧
          ∀ g, ArrowSpace.IsGroupLike ℚ false (Z (wTF.gen g).1 (wTF.gen g).2)) ∧
      ∃ e : {Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m //
            IsHomomorphicExpansion ℚ Z ∧ (∀ α x, ArrowSpace.IsGroupLike ℚ false (Z α x)) ∧
              ArrowSpace.IsVSmall ℚ false Z ∧ ArrowSpace.IsWenValue ℚ Z 1} ≃
          {p : KV.tder ℚ 2 × PowerSeries ℚ // KV.IsSolution p.1 ∧
            KV.IsDufloFunction p.1 p.2 ∧ PowerSeries.constantCoeff p.2 = 0 ∧
            PowerSeries.evalNegHom p.2 = p.2},
        ∀ Z, ∃ (V : GradedCompletion (ArrowAlgebra.degreePart ℚ 2)) (c : KV.Ass ℚ (Fin 1)),
          ArrowSpace.IsVertexValue ℚ false Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
            ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
              (GradedCompletion.exp
                (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
              (ArrowSpace.capValue ℚ false Z.1) ∧
            (∀ c' : KV.Ass ℚ (Fin 1),
              ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
                (GradedCompletion.exp
                  (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c'))))
                (ArrowSpace.capValue ℚ false Z.1) →
                ∀ k, 2 ≤ k →
                  GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c' =
                    GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c) ∧
            ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι ℚ (0 : Fin 1) ^ k =
              (-2 : ℚ) • GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c) := by
  rintro ⟨-, e, he⟩
  obtain ⟨F, a, hF, ha, h0, heven⟩ := exists_isSolution_even ℚ
  let Z := e.symm ⟨(F, a), hF, ha, h0, heven⟩
  obtain ⟨V, c, hV, hVF, hC, -, hc⟩ := he Z
  obtain ⟨hsol, hduflo, -⟩ := (e Z).2
  rw [ArrowAlgebra.wheelSum_mk] at hC
  have h : PowerSeries.coeff 2 (e Z).1.2 • FreeAlgebra.ι ℚ (0 : Fin 1) ^ 2 =
      -(PowerSeries.coeff 2 (e Z).1.2 • FreeAlgebra.ι ℚ (0 : Fin 1) ^ 2) := by
    nth_rw 1 [hc 2]
    rw [neg_smul, Z.2.1.coeff_smul_eq_two_smul_component Z.2.2.1 Z.2.2.2.1 hV hVF hduflo hC le_rfl]
  rw [self_eq_neg, smul_eq_zero, coeff_two_of_isDufloFunction hsol.1 hduflo] at h
  exact h.elim (by norm_num) (pow_ne_zero 2 (FreeAlgebra.ι_ne_zero 0))

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
