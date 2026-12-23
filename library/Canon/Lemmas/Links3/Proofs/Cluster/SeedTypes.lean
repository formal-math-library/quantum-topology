import Canon.Cluster.ExchangeType
import Canon.Cluster.Freezing
import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Freezing
import Canon.Other.Proofs.QuantumGroup.Cluster.ExchangeType

/-!
# Frozen seeds and exchange types of quantum seeds

Under the identification `Published3.Links.QuantumSeed.seedEquiv` of the two presentations of
quantum seeds, freezing a mutable index in the sense of `Canon.QuantumSeed.freeze` is the official
freezing that leaves the other mutable indices exchangeable, and a matrix belongs to the exchange
type of a seed in the sense of `Canon.QuantumSeed.HasExchangeType` exactly when it is
skew-symmetric and the official exchange type of the quantum cluster algebra is its class.

## Main results

* `Published3.Links.QuantumSeed.seedEquiv_freeze`
* `Published3.Links.QuantumSeed.hasExchangeType_iff`
-/

namespace Published3.Links.QuantumSeed

open Matrix Cluster

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- Freezing the mutable index `i` is the official freezing at `i`. -/
theorem seedEquiv_freeze (S : Canon.QuantumSeed v F ex) (i : ex) :
    seedEquiv (S.freeze i) = (seedEquiv S).freeze (ex.erase (i : ι)) (Finset.erase_subset _ _) :=
  rfl

/-- Two skew-symmetric matrices have equal exchange types exactly when they are related by a
relabelling and mutations. -/
private theorem of_eq_of_iff {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (A : Matrix n n ℤ) (hA : Aᵀ = -A) (A' : Matrix n' n' ℤ) (hA' : A'ᵀ = -A') :
    ExchangeType.of A hA = ExchangeType.of A' hA' ↔ Cluster.SameExchangeType A A' := by
  have hr : Equivalence fun X Y : (Σ m : ℕ, {B : Matrix (Fin m) (Fin m) ℤ // Bᵀ = -B}) =>
      Cluster.SameExchangeType X.2.1 Y.2.1 :=
    ⟨fun X => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  exact ⟨fun h => ((sameExchangeType_reindex _ A).trans
      (hr.eqvGen_iff.1 (Quot.eqvGen_exact h))).trans (sameExchangeType_reindex _ A').symm,
    fun h => Quot.sound (((sameExchangeType_reindex _ A).symm.trans h).trans
      (sameExchangeType_reindex _ A'))⟩

/-- The exchange type of the quantum cluster algebra of a seed is that of the seed. -/
private theorem exchangeType_mk (S : Cluster.QuantumSeed v F ex) :
    QuantumSeed.MutationClass.exchangeType (Quot.mk _ S) = S.exchangeType := by
  have hr : Equivalence (QuantumSeed.MutationEquiv : Cluster.QuantumSeed v F ex → _ → Prop) :=
    Relation.EqvGen.is_equivalence _
  exact (of_eq_of_iff _ (Matrix.ext fun i j => QuantumSeed.principal_skew _ j i) _ _).2
    (hr.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (Quot.mk _ S)))).sameExchangeType

/-- A matrix belongs to the exchange type of a seed exactly when it is skew-symmetric and its class
is the official exchange type of the quantum cluster algebra of the seed. -/
theorem hasExchangeType_iff {m : Type*} [Fintype m] (S : Canon.QuantumSeed v F ex)
    (A : Matrix m m ℤ) :
    S.HasExchangeType A ↔ ∃ hA : Aᵀ = -A,
      QuantumSeed.MutationClass.exchangeType (Quot.mk _ (seedEquiv S)) = ExchangeType.of A hA := by
  classical
  rw [exchangeType_mk]
  constructor
  · rintro ⟨S', e, hS', hA⟩
    have hA' : Aᵀ = -A := by
      ext a b
      rw [transpose_apply, neg_apply, ← hA, ← hA]
      exact S'.B_skew _ _
    have h : Matrix.reindex e.symm e.symm (principalPart (seedEquiv S').B) = A := by
      ext a b
      exact hA a b
    exact ⟨hA', (of_eq_of_iff _ _ _ _).2
      ((QuantumSeed.mutationEquiv_ofOther (.refl ι) (fun _ => .rfl) hS').sameExchangeType.trans
        (h ▸ sameExchangeType_reindex e.symm _))⟩
  · rintro ⟨hA, h⟩
    have h1 := (of_eq_of_iff _ _ _ _).1 h
    obtain ⟨e, -⟩ := id h1
    obtain ⟨T, hT, h2⟩ := (seedEquiv S).exists_mutationEquiv_of_sameExchangeType
      (h1.trans (sameExchangeType_reindex e.symm A))
    obtain ⟨S', hS', rfl⟩ := hT.exists_ofOther
    refine ⟨S', e.symm, hS', fun a b => ?_⟩
    exact (congrFun (congrFun h2 (e.symm a)) (e.symm b)).trans (by simp)

end Published3.Links.QuantumSeed
