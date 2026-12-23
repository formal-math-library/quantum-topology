import Canon.Lemmas.StatementNotions.WFoam.CapValue

/-!
# Expansions of orientable w-tangled foams, by operations

An expansion and a solution of the Kashiwara–Vergne problem correspond when the value on the
vertex gives the automorphism and the value on the cap gives half the Duflo function. Every
solution has exactly one expansion and every expansion exactly one solution, if wenjugation is
asked of the foams without caps only and disc unzip of the positive vertices only. An expansion
commutes with all the operations exactly if the Duflo function is even.

## Main results

* `FurtherProofs.expansions_wTFo_equiv_solutions_of_operations`.
-/

namespace FurtherProofs

open StatementNotions.WFoam WFoamB

/-- **Expansions of orientable w-tangled foams and Kashiwara–Vergne solutions**, after Theorem 4.23
of Bar-Natan–Dancso, over a field `K` of characteristic zero.

1. There is a homomorphic expansion `Z : wTFᵒ → 𝒜ˢʷ`, for all the operations, all of whose values
   are group-like.
2. The group-like, v-small homomorphic expansions, for all the operations but wenjugation of foams
   with caps and disc unzip at negative vertices, are in bijection with all the solutions `(F, a)`
   of the Kashiwara–Vergne problem whose Duflo function has no terms of degree `0` and `1`. The
   value on the vertex gives `F`, and the value on the cap is `exp (∑_{k ≥ 2} c_k w_k)` exactly for
   the coefficients with `a(x) = 2 ∑_{k ≥ 2} c_k x^k`.
3. Those that are homomorphic for all the operations are the ones with `a` even.

The proof is that of the source, through the value `V` on the vertex and the value `C` on the cap.
They determine the expansion
(`WFoamB.IsHomomorphicExpansionOn.eq_of_isVertexValue_of_isPlacedOnStrands`) because a crossing has
the value `exp a` (Lemma 4.10: `WFoamB.IsHomomorphicExpansionOn.crossing_value`). They solve R4
(Lemma 4.11: `WFoamB.IsHomomorphicExpansionOn.vertex_r4`), the cap equation (Lemma 4.16:
`WFoamB.IsHomomorphicExpansionOn.capEquation_of_isVertexValue`) and, by wenjugation and edge unzip,
unitarity (`WFoamB.IsHomomorphicExpansionOn.unitary_of_isVertexValue`). With Proposition 3.27
(`WFoamB.StrandWords.vertex_mul_adjointSeries`) these become the Kashiwara–Vergne equations:
`WFoamB.ArrowAlgebra.exists_isSolution_of_isVertexSeries`, and for the way back
`WFoamB.ArrowAlgebra.exists_isVertexSeries_of_isDufloFunction`. Part 1 takes a solution with even
Duflo function (Alekseev–Torossian, Proposition 6.2: `KV.exists_isSolution_even`).

Departures: foams are taken up to relations that all operations keep, so the values from a solution
are well defined only together with those from its conjugate
(`WFoamB.ArrowSpace.IsConjugatePair.isHomomorphicExpansionOn`). As printed, part 2 has all the
operations, which force `a` to be even (`WFoamB.IsHomomorphicExpansionO.evalNegHom_eq`), and
`a = -2 c` in place of `a = 2 c`.
First proved or stated (we believe): Bar-Natan, Dancso (2014), Finite type invariants of w-knotted objects II; Bar-Natan, Dancso (2023), Corrigendum to "Finite type invariants of w-knotted objects II" [form with wenjugation]. -/
theorem expansions_wTFo_equiv_solutions_of_operations {K : Type*} [Field K] [CharZero K] :
    (∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionWith K (Set.univ : Set oSkeletonSig.2.1) Z ∧
          ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations Z ∧
              (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} ≃
          {p : KV.tder K 2 × PowerSeries K // KV.IsSolution p.1 ∧ KV.IsDufloFunction p.1 p.2 ∧
            PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0},
        ∀ Z, (∃ V, ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1) ∧
          (∀ c : KV.Ass K (Fin 1),
            ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
                (GradedCompletion.exp
                  (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
                (ArrowSpace.capValue K true Z.1) ↔
              ∀ k, 2 ≤ k → PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
                (2 : K) • GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 1)) k c) ∧
          (IsHomomorphicExpansionWith K (Set.univ : Set oSkeletonSig.2.1) Z.1 ↔
            PowerSeries.evalNegHom (e Z).1.2 = (e Z).1.2) := by
  have hall : IsHomomorphicExpansionWith K (Set.univ : Set oSkeletonSig.2.1) =
      IsHomomorphicExpansionO K :=
    funext fun _ => propext isHomomorphicExpansionWith_univ_iff
  have hsome : IsHomomorphicExpansionWith K capFreeWenjugationPositiveDiscOperations =
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations :=
    funext fun Z => propext (isHomomorphicExpansionWith_iff_on wiring_mem_capFree Z)
  rw [hall, hsome]
  obtain ⟨e, he⟩ := exists_equiv_solutions (K := K) fun hF _ ha =>
    exists_isHomomorphicExpansionOn_of_isDufloFunction hF ha
  refine ⟨exists_isHomomorphicExpansionO_of_isDufloFunction K, e, fun ⟨Z, hZ, hg, hv⟩ => ?_⟩
  have hc := he ⟨Z, hZ, hg, hv⟩
  obtain ⟨hF, ha, -⟩ := (e ⟨Z, hZ, hg, hv⟩).2
  exact ⟨hc.imp fun V ⟨_, hV, hu, _⟩ => ⟨hV, hu⟩, isPlacedOnStrands_capValue_iff hZ hg hv hc ha,
    hc.isHomomorphicExpansionO_iff hF ha hZ hg hv⟩

end FurtherProofs
