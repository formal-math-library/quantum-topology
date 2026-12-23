import Canon.Bridge.Proofs.MullerSkein.Seed
import Canon.Lemmas.SharedLemmas.Bridges.UpperBound
import Canon.Lemmas.SharedLemmasB.QuantumSeedClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Laurent

/-!
# Quantum seeds, their mutations and their upper cluster algebras

The quantum seeds of the proofs are the official quantum seeds of skew-symmetric type, with the same
mutations, upper bounds and quantum upper cluster algebras. In the skew field of fractions of a
quantum torus over `ℤ[q ^ (± 1 / 2)]`, those whose frame is a toric frame are the official pairs of
a toric frame and an exchange matrix with skew-symmetric principal part. The pair has the opposite
exchange matrix, as the two sources place the sign in the compatibility condition differently.

## Main statements

* `Published2.Links.Cluster.bijective_officialSeed`: the quantum seeds.
* `Published2.Links.Cluster.upperClusterAlgebra_officialSeed`: the quantum upper cluster algebras.
* `Published2.Links.Cluster.exists_labelling_eq_iff`: the pairs that come from a quantum seed.
* `Published2.Links.Cluster.mutation_labelling`: the mutations.
* `Published2.Links.Cluster.upperBound_labelling`: the upper bounds.
-/

noncomputable section

open Cluster Cluster.ToricSeed Skein

namespace Published2.Links.Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

section SkewField

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- The official quantum seed with the exchange matrix, the compatibility matrix and the frame of a
quantum seed of the proofs. -/
def officialSeed (Q : Canon.QuantumSeed v F ex) : QuantumSeed v F ex :=
  .ofOther (Equiv.refl ι) (fun _ => Iff.rfl) Q

@[simp] theorem officialSeed_B (Q : Canon.QuantumSeed v F ex) : (officialSeed Q).B = Q.B := rfl

@[simp] theorem officialSeed_Λ (Q : Canon.QuantumSeed v F ex) : (officialSeed Q).Λ = Q.Λ := rfl

@[simp] theorem officialSeed_M (Q : Canon.QuantumSeed v F ex) : (officialSeed Q).M = Q.M := rfl

/-- **Quantum seeds agree.** The quantum seeds of the proofs and the official ones are the same
data. -/
theorem bijective_officialSeed :
    Function.Bijective (officialSeed : Canon.QuantumSeed v F ex → QuantumSeed v F ex) :=
  ⟨QuantumSeed.ofOther_injective _ _, QuantumSeed.ofOther_surjective _ _⟩

/-- **Quantum upper cluster algebras agree**, for every quantum seed in a skew field. -/
theorem upperClusterAlgebra_officialSeed (Q : Canon.QuantumSeed v F ex) :
    (officialSeed Q).upperClusterAlgebra = Q.quantumUpperClusterAlgebra :=
  QuantumSeed.upperClusterAlgebra_ofOther _ _ Q

/-- **Mutations agree**, in any skew field: a seed is the official mutation of `Q` at `i` exactly
when it is the mutation of the proofs. -/
theorem isMutation_officialSeed_iff (i : ex) (Q Q' : Canon.QuantumSeed v F ex) :
    (officialSeed Q).IsMutation i (officialSeed Q') ↔ Q' = Q.mutate i :=
  (QuantumSeed.isMutation_ofOther_iff (Equiv.refl ι) (fun _ => Iff.rfl) i Q Q').trans
    ⟨fun h => h.eq_mutate, fun h => h ▸ Q.isMutationAt_mutate i⟩

theorem officialSeed_mutate (i : ex) (Q : Canon.QuantumSeed v F ex) :
    officialSeed (Q.mutate i) = (officialSeed Q).mutate i :=
  ((isMutation_officialSeed_iff i Q _).2 rfl).eq_mutate

/-- The upper bound of a quantum seed of the proofs, computed from its official seed. -/
theorem upperBound_officialSeed (Q : Canon.QuantumSeed v F ex) :
    (officialSeed Q).upperBound = Q.upperBound := by
  have h (Q : Canon.QuantumSeed v F ex) : (officialSeed Q).torus = Q.laurentTorus :=
    QuantumSeed.torus_ofOther _ _ Q
  simp only [QuantumSeed.upperBound, Canon.QuantumSeed.upperBound, ← officialSeed_mutate, h]

end SkewField

section ToricFrame

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ}

/-- The official pair of a toric frame and an exchange matrix that belongs to a quantum seed of the
proofs in the skew field of fractions of a quantum torus, if its frame is a toric frame: the same
frame, with the opposite exchange matrix. -/
def labelling (hω : ∀ a b, ω a b = -ω b a)
    (Q : Canon.QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex)
    (hQ : IsToricFrame qHalf ω Q.M) : Labelling ω ι :=
  SharedLemmas.toricPair hω (officialSeed Q) hQ

variable (hω : ∀ a b, ω a b = -ω b a)
  (Q : Canon.QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex)
  (hQ : IsToricFrame qHalf ω Q.M)

@[simp] theorem labelling_M : (labelling hω Q hQ).M = Q.M := rfl

@[simp] theorem labelling_ex : (labelling hω Q hQ).ex = ex := rfl

theorem labelling_B : (labelling hω Q hQ).B = -Q.B := rfl

/-- The pairs that belong to quantum seeds of the proofs are exactly those whose exchange matrix has
a skew-symmetric principal part. -/
theorem exists_labelling_eq_iff (S : Labelling ω ι) :
    (∃ (ex : Finset ι)
      (Q : Canon.QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex)
      (hQ : IsToricFrame qHalf ω Q.M), labelling hω Q hQ = S) ↔
        ∀ i j : S.ex, S.B i j = -S.B j i := by
  refine ⟨?_, fun hS => ?_⟩
  · rintro ⟨ex, Q, hQ, rfl⟩
    exact SharedLemmas.toricPair_skew hω (officialSeed Q) hQ
  · obtain ⟨Q, hQ⟩ := bijective_officialSeed.2 (SharedLemmas.skewSeed S hS)
    have hM : Q.M = S.M := congrArg QuantumSeed.M hQ
    refine ⟨S.ex, Q, hM ▸ S.isToricFrame, ?_⟩
    refine Eq.trans ?_ (SharedLemmas.toricPair_skewSeed S hS)
    simp only [labelling, hQ]

theorem isPair_labelling : SharedLemmasB.IsPair (officialSeed Q) (labelling hω Q hQ) :=
  ⟨rfl, rfl, fun i j _ hj => by rw [← Subtype.ext hj]; rfl⟩

/-- A quantum seed of the proofs is determined by its pair. -/
theorem eq_of_labelling_eq {Q Q' :
    Canon.QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω) ex}
    {hQ : IsToricFrame qHalf ω Q.M} {hQ' : IsToricFrame qHalf ω Q'.M}
    (h : labelling hω Q hQ = labelling hω Q' hQ') : Q = Q' := by
  have h₁ := isPair_labelling hω Q hQ
  have h₂ := isPair_labelling hω Q' hQ'
  rw [← h] at h₂
  exact Canon.QuantumSeed.ext
    (Matrix.ext fun i j => neg_injective ((h₁.B_eq i j j rfl).symm.trans (h₂.B_eq i j j rfl)))
    (h₁.frameMatrix_eq.symm.trans h₂.frameMatrix_eq) (h₁.M_eq.symm.trans h₂.M_eq)

/-- **Mutations agree.** The official mutation of the pair of a quantum seed `Q` consists of the
frame and the opposite exchange matrix of the mutation of `Q` in the proofs. -/
theorem mutation_labelling (i : ex) :
    (labelling hω Q hQ).mutation i = ((Q.mutate i).M, -(Q.mutate i).B) := by
  have h := (isPair_labelling hω Q hQ).mutate i i rfl
  rw [← officialSeed_mutate] at h
  exact Prod.ext h.M_eq (Matrix.ext fun j l => h.B_eq j l l rfl)

/-- **Upper bounds agree.** The official upper bound of the pair of a quantum seed is the upper
bound of the proofs. -/
theorem upperBound_labelling : upperBound (labelling hω Q hQ).toSeed = Q.upperBound :=
  (SharedLemmas.upperBound_toricPair hω (officialSeed Q) hQ).trans (upperBound_officialSeed Q)

end ToricFrame

end Published2.Links.Cluster
