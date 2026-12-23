import Canon.Lemmas.FurtherProofs.WFoam.EvenSolutions

/-!
# Expansions of orientable w-foams and Kashiwara–Vergne solutions

Theorem 4.23 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, with the
condition on the Duflo function that the operations of the orientable foams force: the group-like,
v-small homomorphic expansions of the orientable w-tangled foams correspond to the solutions
`(F, a)` of the Kashiwara–Vergne equations with even Duflo function. The correspondence is written
without coefficients: `F` is the conjugation by the value of the vertex on the arrows to a third
strand, and the value of the cap is `e^{a/2}`. Without the condition the theorem fails, see
`Canon/Lemmas/FurtherProofs/Refutations/OrientableFoamExpansions.lean`.

## Main results

* `FurtherProofs.IsFoamSolutionOf`: the relation between an expansion and a solution.
* `FurtherProofs.expansions_wTFo_equiv_evenSolutions`: the theorem.
* `FurtherProofs.expansions_wTFo_equiv_allSolutions`: the same for all solutions, if wenjugation
  is asked of the foams without caps and disc unzip of the positive vertices only.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace FurtherProofs

open WFoamB

variable (K : Type*) [Field K] [CharZero K]

/-- An expansion `Z` of the orientable w-tangled foams **gives the pair `(F, a)`**, `F = e^L`:

* `V = e^b e^{uD}` is the value of `Z` on the vertex and `F = e^{D²¹}`; so `F` acts on the arrows
  `x`, `y` from the strands at the vertex to a third strand by conjugation with `V`;
* the value of `Z` on the cap is `e^{a/2}`, with `x^k` read as the wheel with `k` spokes. -/
def IsFoamSolutionOf (Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (p : tder K 2 × PowerSeries K) : Prop :=
  (∃ V : ArrowAlgebra.Series K 2, ArrowSpace.IsVertexValue K true Z V ∧
      IsVertexTangentialAut V p.1 ∧
      ∀ g : Ass K (Fin 2),
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V *
            Ass.evalGen (StrandWords.arrowsTo K) (subst ![Ass.gen 1, Ass.gen 0] g) =
          Ass.evalGen (StrandWords.arrowsTo K) (subst ![Ass.gen 1, Ass.gen 0]
              (tanExp (p.1 : Fin 2 → Ass K (Fin 2)) g)) *
            ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V) ∧
    ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
      (exp (ArrowAlgebra.wheelsOfTr
        (tr.mk (evalSeries ((2 : K)⁻¹ • p.2) (Ass.gen (0 : Fin 1))))))
      (ArrowSpace.capValue K true Z)

variable {K}

/-- The correspondence in coefficients gives the one without. -/
theorem isFoamSolutionOf_of_corresponds
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    {p : tder K 2 × PowerSeries K} (h : Corresponds K true Z p) : IsFoamSolutionOf K Z p := by
  obtain ⟨V, c, hV, hu, hc, hac⟩ := h
  refine ⟨⟨V, hV, hu, vertex_mul_evalGen_subst_swap hu⟩, ?_⟩
  have h : evalSeries ((2 : K)⁻¹ • p.2) (Ass.gen (0 : Fin 1)) = c :=
    GradedCompletion.ext fun k => by
      rw [ArrowAlgebra.component_evalSeries_gen, map_smul, smul_assoc, hac k, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
  exact h ▸ hc

variable (K)

/-- **Expansions of orientable w-foams and all Kashiwara–Vergne solutions.** If wenjugation is
asked of the foams without caps only, and disc unzip of the positive vertices only, then the
group-like, v-small expansions of the orientable w-tangled foams are in bijection with all the
solutions `(F, a)` of the Kashiwara–Vergne equations whose Duflo function has no terms of degree
`0` and `1`. -/
theorem expansions_wTFo_equiv_allSolutions :
    ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
          IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
            (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} ≃
        {p : tder K 2 × PowerSeries K // IsSolution p.1 ∧ IsDufloFunction p.1 p.2},
      ∀ Z, IsFoamSolutionOf K Z.1 (e Z).1 := by
  obtain ⟨e, he⟩ := exists_equiv_solutions (K := K)
    fun hL _ ha => exists_isHomomorphicExpansionOn_of_isDufloFunction hL ha
  exact ⟨e.trans (Equiv.subtypeEquivRight fun p => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
    PowerSeries.X_pow_dvd_iff.1 h.2.1 0 two_pos, PowerSeries.X_pow_dvd_iff.1 h.2.1 1 one_lt_two⟩⟩),
    fun Z => isFoamSolutionOf_of_corresponds (he Z)⟩

/-- **Expansions of orientable w-foams and Kashiwara–Vergne solutions** (Bar-Natan–Dancso,
Theorem 4.23). Group-like homomorphic expansions `Z : wTFᵒ → 𝒜ˢʷ`, commuting with all the
operations, exist, and those that are v-small are in bijection with the solutions `(F, a)`,
`F = e^L`, of the Kashiwara–Vergne equations whose Duflo function `a` is even and has no terms of
degree `0` and `1`. The bijection sends `Z` to the automorphism `F` attached to its value on the
vertex and to the series `a` for which its value on the cap is `e^{a/2}`. -/
theorem expansions_wTFo_equiv_evenSolutions :
    (∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionO K Z ∧ ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃
          {p : tder K 2 × PowerSeries K // IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
            PowerSeries.evalNegHom p.2 = p.2},
        ∀ Z, IsFoamSolutionOf K Z.1 (e Z).1 := by
  refine ⟨exists_isHomomorphicExpansionO_of_isDufloFunction K, ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_solutions (K := K)
    fun hL _ ha => exists_isHomomorphicExpansionOn_of_isDufloFunction hL ha
  refine ⟨((Equiv.subtypeEquivRight fun Z =>
      ⟨fun h => ⟨⟨⟨h.1.1, fun β x _ => h.1.2 β x⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm).trans ((e.subtypeEquiv fun Z =>
      (he Z).isHomomorphicExpansionO_iff (e Z).2.1 (e Z).2.2.1 Z.2.1 Z.2.2.1 Z.2.2.2).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun p : tder K 2 × PowerSeries K =>
        PowerSeries.evalNegHom p.2 = p.2).trans
      (Equiv.subtypeEquivRight fun p => ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1,
        PowerSeries.X_pow_dvd_iff.1 h.2.1.1 0 two_pos,
        PowerSeries.X_pow_dvd_iff.1 h.2.1.1 1 one_lt_two⟩, h.2.2⟩⟩))),
    fun Z => isFoamSolutionOf_of_corresponds
      (he ⟨Z.1, ⟨Z.2.1.1, fun β x _ => Z.2.1.2 β x⟩, Z.2.2⟩)⟩

end FurtherProofs
