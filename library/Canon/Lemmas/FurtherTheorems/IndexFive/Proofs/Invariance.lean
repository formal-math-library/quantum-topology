import Canon.Lemmas.Checks.GroupSubgroupSubfactor
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.FactorClause
import Canon.FurtherTheorems.IndexFive
import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Invariant

/-!
# The standard invariant of a group–subgroup subfactor

## Main results

* `FurtherTheorems.IndexFive.haveIsomorphic_of_isGroupSubgroupSubfactorOf`: group–subgroup subfactors
  of the same group and subgroup have isomorphic standard invariants.
-/

open Equiv MulAction SmallIndexSubfactors Subfactor
open VonNeumannAlgebra (jonesIndex)

universe u

namespace FurtherTheorems.IndexFive

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K} {G : Type} [Group G] {S : Subgroup G}

/-- A group–subgroup subfactor is extremal. -/
theorem isExtremal_of_isGroupSubgroupSubfactorOf (h : IsGroupSubgroupSubfactorOf N M S) :
    IsExtremal N M := by
  obtain ⟨hle, hfin, L, i₁, i₂, i₃, R, P, Q, α, h⟩ := h
  have h' : IsGroupSubgroupSubfactor N M S.index :=
    ⟨hle, G, inferInstance, hfin, S, L, i₁, i₂, i₃, R, P, Q, α, rfl, h⟩
  refine isExtremal_of_isIrreducible (Checks.isIrreducible_of_isGroupSubgroupSubfactor h')
    (Checks.isIIOneFactor_of_isGroupSubgroupSubfactor h').1
    (Checks.isIIOneFactor_of_isGroupSubgroupSubfactor h').2 ?_
  rw [Checks.jonesIndex_of_isGroupSubgroupSubfactor h']
  exact ENNReal.natCast_ne_top _

/-- The standard invariant of a group–subgroup subfactor depends on the group and the subgroup
alone. -/
theorem haveIsomorphic_of_isGroupSubgroupSubfactorOf (h : IsGroupSubgroupSubfactorOf N M S)
    (h' : IsGroupSubgroupSubfactorOf P Q S) : HaveIsomorphicStandardInvariants N M P Q := by
  have hNM := isExtremal_of_isGroupSubgroupSubfactorOf h
  have hPQ := isExtremal_of_isGroupSubgroupSubfactorOf h'
  obtain ⟨-, hfin, L, _, _, _, R, A, B, α, hR, hyp, hα, hA, hB, hc⟩ := h
  obtain ⟨-, -, L', _, _, _, R', A', B', α', hR', hyp', hα', hA', hB', hc'⟩ := h'
  have hAB : IsGroupSubgroupSubfactorOf A B S := ⟨fun x hx => (hB.2 ⟨x, hA.1 hx⟩).2 fun g _ =>
    (hA.2 ⟨x, hA.1 hx⟩).1 hx g trivial, hfin, L, inferInstance, inferInstance, inferInstance, R, A,
    B, α, hR, hyp, hα, hA, hB, StarAlgEquiv.refl ℂ _, fun _ => Iff.rfl⟩
  have hAB' : IsGroupSubgroupSubfactorOf A' B' S := ⟨fun x hx => (hB'.2 ⟨x, hA'.1 hx⟩).2 fun g _ =>
    (hA'.2 ⟨x, hA'.1 hx⟩).1 hx g trivial, hfin, L', inferInstance, inferInstance, inferInstance, R',
    A', B', α', hR', hyp', hα', hA', hB', StarAlgEquiv.refl ℂ _, fun _ => Iff.rfl⟩
  have := Fintype.ofFinite G
  let e := Finite.equivFin (G ⧸ S)
  have : NeZero (Nat.card (G ⧸ S)) := ⟨Nat.card_pos.ne'⟩
  have key : HaveIsomorphicStandardInvariants A B A' B' :=
    GroupSpin.haveIsomorphicStandardInvariants (n := Nat.card (G ⧸ S))
      (ρ := (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom G (G ⧸ S)))
      (x₀ := e (1 : G)) (fun g => by
        change _ ↔ e (g • e.symm (e (1 : G))) = e (1 : G)
        rw [e.symm_apply_apply, e.apply_eq_iff_eq, MulAction.Quotient.smul_coe, smul_eq_mul,
          mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]) (fun i => by
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm i)
        refine ⟨g, ?_⟩
        change e (g • e.symm (e (1 : G))) = i
        rw [e.symm_apply_apply, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, hg,
          e.apply_symm_apply]) hα hR hA hB hα' hR' hA' hB'
  exact haveIsomorphic_trans (IndexFour.haveIsomorphicStandardInvariants_of_areConjugate hNM
    (isExtremal_of_isGroupSubgroupSubfactorOf hAB) hc) (haveIsomorphic_trans key
      (haveIsomorphic_symm (IndexFour.haveIsomorphicStandardInvariants_of_areConjugate hPQ
        (isExtremal_of_isGroupSubgroupSubfactorOf hAB') hc')))

end FurtherTheorems.IndexFive
