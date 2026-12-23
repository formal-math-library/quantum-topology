import Canon.Lemmas.KashiwaraVergne.EvenSolution
import Canon.Lemmas.WFoam.Classify.Equivalence
import Canon.Lemmas.WFoam.Wen.FromSolution

/-!
# Expansions of w-tangled foams and even Kashiwara–Vergne solutions

Theorem 4.8 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: the
group-like, v-small homomorphic expansions of the w-tangled foams whose value on the wen is trivial
correspond to the solutions `(F, a)` of the Kashiwara–Vergne equations with even Duflo function.
The correspondence is written here without coefficients: `F` is the conjugation by the value of the
vertex on the arrows to a third strand, and the value of the cap is `e^{a/2}`.

The last lines of the printed proof say `e^{-a/2}`.  With this sign the claim, as we read and formalise it, fails in Lean, see
`Canon/Lemmas/FurtherProofs/Refutations/EvenFoamExpansions.lean`.

## Main results

* `FurtherProofs.vertex_mul_evalGen_subst_swap`: the tangential automorphism attached to a vertex
  value acts on the arrows to a third strand by conjugation.
* `FurtherProofs.expansions_wTF_equiv_evenSolutions`: the theorem.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace FurtherProofs

open WFoamB

/-- The tangential automorphism `F = e^L` attached to a vertex value `V` acts by conjugation with
`V` on the series in the arrows from the two strands at the vertex to a third strand, the two
strands being exchanged. -/
theorem vertex_mul_evalGen_subst_swap {K : Type*} [Field K] [CharZero K]
    {V : ArrowAlgebra.Series K 2} {L : tder K 2} (h : IsVertexTangentialAut V L)
    (g : Ass K (Fin 2)) :
    ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V *
        Ass.evalGen (StrandWords.arrowsTo K) (subst ![Ass.gen 1, Ass.gen 0] g) =
      Ass.evalGen (StrandWords.arrowsTo K)
          (subst ![Ass.gen 1, Ass.gen 0] (tanExp (L : Fin 2 → Ass K (Fin 2)) g)) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V := by
  obtain ⟨b, D, rfl, hL⟩ := h
  rw [hL, tanExp_ins_swap, Module.End.mul_apply, Module.End.mul_apply, subst_swap_subst_swap,
    ← StrandWords.treeSeries_coe]
  exact StrandWords.placeSeries_vertex_mul_evalGen (fun k => (KV.mem_tder_iff.1 D.2 k).1) b _

/-- **Expansions of w-tangled foams and even Kashiwara–Vergne solutions** (Bar-Natan–Dancso,
Theorem 4.8). Group-like homomorphic expansions `Z : wTF → 𝒜ˢʷ` exist, and those that are v-small
with trivial value of the wen are in bijection with the solutions `(F, a)`, `F = e^L`, of the
Kashiwara–Vergne equations whose Duflo function `a` is even. The bijection sends `Z` to `(F, a)`,
where

* `V = e^b e^{uD}` is the value of `Z` on the vertex and `F = e^{D²¹}`; so `F` acts on the arrows
  `x`, `y` from the strands at the vertex to a third strand by conjugation with `V`;
* the value of `Z` on the cap is `e^{a/2}`, with `x^k` read as the wheel with `k` spokes.

The proof is that of the source. The values of an expansion on the crossings, the vertices and the
cap satisfy R4, unitarity and the cap equation, which are the Kashiwara–Vergne equations, and they
determine it; the cap is its own wenjugate, so the Duflo function is even
(`WFoamB.IsHomomorphicExpansion.exists_corresponds_solution`). Conversely the series of a vertex and
of a cap of a solution, placed on the vertices and the caps of a diagram, give the values of an
expansion (`WFoamB.exists_corresponds_of_evalNegHom_eq`).
First proved or stated (we believe): Bar-Natan, Dancso (2014), Finite type invariants of w-knotted objects II; Bar-Natan, Dancso (2023), Corrigendum to "Finite type invariants of w-knotted objects II" [form assuming wen value 1]. -/
theorem expansions_wTF_equiv_evenSolutions :
    (∃ Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
        IsHomomorphicExpansion ℚ Z ∧ ∀ α x, ArrowSpace.IsGroupLike ℚ false (Z α x)) ∧
      ∃ e : {Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m //
            IsHomomorphicExpansion ℚ Z ∧ (∀ α x, ArrowSpace.IsGroupLike ℚ false (Z α x)) ∧
              ArrowSpace.IsVSmall ℚ false Z ∧ ArrowSpace.IsWenValue ℚ Z 1} ≃
          {p : tder ℚ 2 × PowerSeries ℚ // IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
            PowerSeries.evalNegHom p.2 = p.2},
        ∀ Z, (∃ V : ArrowAlgebra.Series ℚ 2, ArrowSpace.IsVertexValue ℚ false Z.1 V ∧
            IsVertexTangentialAut V (e Z).1.1 ∧
            ∀ g : Ass ℚ (Fin 2),
              ArrowAlgebra.placeSeries ℚ Fin.castSucc (Fin.castSucc_injective 2) V *
                  Ass.evalGen (StrandWords.arrowsTo ℚ) (subst ![Ass.gen 1, Ass.gen 0] g) =
                Ass.evalGen (StrandWords.arrowsTo ℚ) (subst ![Ass.gen 1, Ass.gen 0]
                    (tanExp ((e Z).1.1 : Fin 2 → Ass ℚ (Fin 2)) g)) *
                  ArrowAlgebra.placeSeries ℚ Fin.castSucc (Fin.castSucc_injective 2) V) ∧
          ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
            (exp (ArrowAlgebra.wheelsOfTr
              (tr.mk (evalSeries ((2 : ℚ)⁻¹ • (e Z).1.2) (Ass.gen (0 : Fin 1))))))
            (ArrowSpace.capValue ℚ false Z.1) := by
  obtain ⟨e, he⟩ := exists_equiv_evenSolutions (K := ℚ) fun hL _ ha he =>
    exists_corresponds_of_evalNegHom_eq hL ha he
  refine ⟨?_, e.trans (Equiv.subtypeEquivRight fun p => ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, PowerSeries.coeff_zero_eq_constantCoeff_apply p.2 ▸
      PowerSeries.X_pow_dvd_iff.1 h.2.1.1 0 two_pos, h.2.2⟩⟩), fun Z => ?_⟩
  · obtain ⟨L, a, hL, ha, -, he⟩ := KV.exists_isSolution_even ℚ
    obtain ⟨Z, hZ, hg, -⟩ := exists_corresponds_of_evalNegHom_eq hL ha he
    exact ⟨Z, hZ, hg⟩
  obtain ⟨V, c, hV, hu, hc, -, hac⟩ := he Z
  refine ⟨⟨V, hV, hu, vertex_mul_evalGen_subst_swap hu⟩, ?_⟩
  have h : evalSeries ((2 : ℚ)⁻¹ • (e Z).1.2) (Ass.gen (0 : Fin 1)) = c :=
    GradedCompletion.ext fun k => by
      rw [ArrowAlgebra.component_evalSeries_gen, map_smul, smul_assoc, hac k, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
  exact h ▸ hc

end FurtherProofs
