/-
The table of the standard invariants of index four.
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicInvariants
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.DihedralInvariants
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.ExceptionalInvariants
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.InfiniteConjugacy
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.InfiniteModels
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.OddCycle

/-!
# The table of the standard invariants of index four

The extended and the infinite Dynkin diagrams, each with the number of its standard invariants of
index four. For all of them the standard invariant determines a subfactor of a hyperfinite factor.

## Main definitions

* `FurtherTheorems.IndexFour.IsTabulated`: a pointed graph and a number in the table.

## Main results

* `FurtherTheorems.IndexFour.HasInvariants.congr`: isomorphic pointed graphs have the same number of
  standard invariants.
* `FurtherTheorems.IndexFour.IsTabulated.hasInvariants`: the numbers of the table are right.
* `FurtherTheorems.IndexFour.IsTabulated.areConjugate`: the standard invariant determines the
  subfactor.
-/

open PointedGraph Subfactor VonNeumannAlgebra

universe v w

namespace FurtherTheorems.IndexFour

variable {V : Type} {Γ : PointedGraph V} {c : ℕ}

/-- Isomorphic pointed graphs are principal graphs of the same number of standard invariants. -/
theorem HasInvariants.congr {V' : Type} {Γ' : PointedGraph V'} (h : HasInvariants.{v, w} Γ c)
    (e : Γ.Isomorphic Γ') : HasInvariants.{v, w} Γ' c := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hNM, hinj, hall⟩ := h
  refine ⟨H, i₁, i₂, i₃, N, M, fun i => ⟨(hNM i).1, (hNM i).2.1, (hNM i).2.2.1,
    isPrincipalGraph_of_isomorphic (hNM i).2.2.2 e⟩, hinj,
    fun K _ _ _ P Q W Δ hPQ hidx hΔ hiso => ?_⟩
  obtain ⟨f, hf, hadj⟩ := id e
  obtain ⟨g, hg⟩ := hiso
  obtain ⟨h1, h2⟩ := hall K P Q W Δ hPQ hidx hΔ ⟨g.trans f.symm, fun v w => by
    rw [← hg, ← hadj, Equiv.trans_apply, Equiv.trans_apply, f.apply_symm_apply,
      f.apply_symm_apply]⟩
  exact ⟨isomorphic_trans h1 e, h2⟩

/-- The number `c` stands next to the diagram `Γ` in the table: `0` for a cycle of odd length, `n`
for the cycle of length `2 n`, `n - 2` for the extended diagram of type `D` with `n + 1` vertices,
and `1` for the exceptional and the infinite diagrams. -/
def IsTabulated (Γ : PointedGraph V) (c : ℕ) : Prop :=
  (∃ n, 1 ≤ n ∧ Γ.Isomorphic (affineDynkinA (2 * n)) ∧ c = 0) ∨
    (∃ n, 1 ≤ n ∧ Γ.Isomorphic (affineDynkinA (2 * n - 1)) ∧ c = n) ∨
    (∃ n, 4 ≤ n ∧ Γ.Isomorphic (affineDynkinD n) ∧ c = n - 2) ∨
    ((Γ.Isomorphic affineDynkinE6 ∨ Γ.Isomorphic affineDynkinE7 ∨ Γ.Isomorphic affineDynkinE8 ∨
      Γ.Isomorphic dynkinAInfty ∨ Γ.Isomorphic dynkinDInfty) ∧ c = 1)

/-- **The numbers of the table.** -/
theorem IsTabulated.hasInvariants (h : IsTabulated Γ c) : HasInvariants.{v, w} Γ c := by
  rcases h with ⟨n, -, h, rfl⟩ | ⟨n, hn, h, rfl⟩ | ⟨n, hn, h, rfl⟩ | ⟨h | h | h | h | h, rfl⟩
  · exact (hasInvariants_affineDynkinA_two_mul n).congr (isomorphic_symm h)
  · exact (hasInvariants_affineDynkinA hn).congr (isomorphic_symm h)
  · exact (hasInvariants_affineDynkinD hn).congr (isomorphic_symm h)
  · exact hasInvariants_affineDynkinE (.inl h)
  · exact hasInvariants_affineDynkinE (.inr (.inl h))
  · exact hasInvariants_affineDynkinE (.inr (.inr h))
  · exact hasInvariants_dynkinInfty (.inl h)
  · exact hasInvariants_dynkinInfty (.inr h)

/-- **Popa's theorem for the diagrams of the table.** The standard invariant determines a subfactor
of index four of a hyperfinite factor up to conjugacy. -/
theorem IsTabulated.areConjugate (h : IsTabulated Γ c) {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K} {L : Type w}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] {N M : VonNeumannAlgebra L}
    (hQ : Q.IsHyperfiniteB) (hM : M.IsHyperfiniteB) (hidx : jonesIndex P Q = 4)
    (hΓ : P.IsPrincipalGraph Q Γ) (hinv : HaveIsomorphicStandardInvariants P Q N M) :
    AreConjugate P Q N M := by
  have hfin : ∀ {n : ℕ} {Δ : PointedGraph (Fin n)}, Γ.Isomorphic Δ → AreConjugate P Q N M :=
    fun h => FiniteDepth.areConjugate hQ hM (isPrincipalGraph_of_isomorphic hΓ h) hinv
  rcases h with ⟨n, -, h, -⟩ | ⟨n, -, h, -⟩ | ⟨n, -, h, -⟩ | ⟨h | h | h | h | h, -⟩
  · exact hfin h
  · exact hfin h
  · exact hfin h
  · exact hfin h
  · exact hfin h
  · exact hfin h
  · exact areConjugate_of_infinite (.inl h) hQ hM hidx hΓ hinv
  · exact areConjugate_of_infinite (.inr h) hQ hM hidx hΓ hinv

end FurtherTheorems.IndexFour
