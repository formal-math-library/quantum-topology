import Canon.Bridge.Proofs.MullerSkein.Seed
import Canon.Cluster.QuantumSeedTorus
import Canon.Lemmas.Cluster.Criterion
import Canon.Lemmas.Cluster.ToricSeedMutation
import Canon.Other.Proofs.QuantumGroup.Cluster.XMutation
import Canon.RingTheory.ClusterAlgebra.Basic

/-!
# Quantum seeds: the two presentations

A quantum seed of `Canon.QuantumSeed` and one of `Cluster.QuantumSeed` have the same exchange
matrix, compatibility matrix and frame. Under this identification the mutations, the based quantum
tori and the exchange types of the two presentations agree, and so does the mutation equivalence
when `v` is not a root of unity. The mutation also agrees with that of the pairs of a toric frame
and an exchange matrix, and the mutation of exchange forms with that of exchange matrices with
coefficient rows.
-/

namespace Published3.Links.QuantumSeed

open Matrix Cluster

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The quantum seeds of the two presentations correspond to each other: corresponding seeds have
the same exchange matrix, compatibility matrix and frame. -/
def seedEquiv : Canon.QuantumSeed v F ex ≃ Cluster.QuantumSeed v F ex where
  toFun := QuantumSeed.ofOther (Equiv.refl ι) fun _ => Iff.rfl
  invFun := QuantumSeed.toOther (Equiv.refl ι) fun _ => Iff.rfl
  left_inv := QuantumSeed.toOther_ofOther _ _
  right_inv := QuantumSeed.ofOther_toOther _ _

/-- Corresponding seeds have the same exchange matrix, compatibility matrix and frame. -/
theorem seedEquiv_data (S : Canon.QuantumSeed v F ex) :
    (seedEquiv S).B = S.B ∧ (seedEquiv S).Λ = S.Λ ∧ (seedEquiv S).M = S.M :=
  ⟨rfl, rfl, rfl⟩

/-- Mutation equivalence of quantum seeds is the same in the two presentations. -/
theorem mutationEquivalent_agreement (S T : Canon.QuantumSeed v F ex) :
    S.MutationEquivalent T ↔ (seedEquiv S).MutationEquiv (seedEquiv T) := by
  refine ⟨QuantumSeed.mutationEquiv_ofOther _ _, fun h => ?_⟩
  obtain ⟨T', hT', h'⟩ := h.exists_ofOther
  exact seedEquiv.injective h' ▸ hT'

/-- The mutation of a quantum seed at a mutable index is the same in the two presentations. -/
theorem isMutationAt_agreement (i : ex) (S T : Canon.QuantumSeed v F ex) :
    Canon.QuantumSeed.IsMutationAt i S T ↔ (seedEquiv S).IsMutation i (seedEquiv T) :=
  (QuantumSeed.isMutation_ofOther_iff (Equiv.refl ι) (fun _ => Iff.rfl) i S T).symm

section ToricSeed

open Skein ToricSeed

/-- Mutation commutes with the change of all signs of a matrix. -/
theorem matrixMutation_neg {m n : Type*} [DecidableEq m] [DecidableEq n] (f : n → m)
    (B : Matrix m n ℤ) (i : n) : matrixMutation f (-B) i = -matrixMutation f B i := by
  ext j l
  by_cases h : j = f i ∨ l = i
  · rw [Matrix.neg_apply, matrixMutation_of_eq f _ i j l h, matrixMutation_of_eq f _ i j l h,
      Matrix.neg_apply]
  · rw [not_or] at h
    rw [Matrix.neg_apply, matrixMutation_of_ne f _ i j l h.1 h.2,
      matrixMutation_of_ne f _ i j l h.1 h.2]
    simp only [Matrix.neg_apply, neg_neg]
    have h1 := max_zero_sub_max_neg_zero (B j i)
    have h2 := max_zero_sub_max_neg_zero (B (f i) l)
    linear_combination B (f i) l * h1 - B j i * h2

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ}

/-- The mutation of a quantum seed is the mutation of the pair of its toric frame and the opposite
of its exchange matrix. -/
theorem isMutationAt_toricSeed_agreement (S : ToricSeed.Labelling ω ι) (i : S.ex)
    (Q Q' : Canon.QuantumSeed qHalf (QuantumTorus.FractionField (LaurentPolynomial ℤ) qHalf ω)
      S.ex) (hM : Q.M = S.M) (hB : Q.B = -S.B) :
    Canon.QuantumSeed.IsMutationAt i Q Q' ↔
      Q'.M = (S.mutation i).1 ∧ Q'.B = -(S.mutation i).2 := by
  set P := seedEquiv Q with hP
  have hPM : P.M = S.M := hM
  have hPB : P.B = -S.B := hB
  have hΛ : P.Λ = S.frameMatrix :=
    S.frameMatrix_eq (hPM ▸ isFrameMatrix_of_mul P.Λ_skew P.M_mul)
  have h1 : (P.mutate i).M = (S.mutation i).1 := by
    change P.mutM i = S.mutationFrame i 1
    rw [S.mutationFrame_eq]
    have h2 : P.ePlus i = (S.seedAt i).ePlus (S.idx i) := by
      funext j
      exact congrArg (fun B : Matrix ι S.ex ℤ =>
        max (B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) hPB
    have h3 : P.eMinus i = (S.seedAt i).eMinus (S.idx i) := by
      funext j
      exact congrArg (fun B : Matrix ι S.ex ℤ =>
        max (-B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) hPB
    funext α
    simp only [QuantumSeed.mutM, QuantumSeed.form, QuantumSeed.exch, h2, h3, hPM, hΛ]
    rfl
  have h2 : (P.mutate i).B = -(S.mutation i).2 := by
    change matrixMutation _ P.B i = _
    rw [hPB, matrixMutation_neg]
    rfl
  rw [isMutationAt_agreement]
  constructor
  · intro h
    have h3 := h.eq_mutate
    exact ⟨(congrArg QuantumSeed.M h3).trans h1, (congrArg QuantumSeed.B h3).trans h2⟩
  · rintro ⟨h3, h4⟩
    have h5 : seedEquiv Q' = P.mutate i := by
      refine QuantumSeed.ext (h4.trans h2.symm) ?_ (h3.trans h1.symm)
      have h6 := isFrameMatrix_of_mul (seedEquiv Q').Λ_skew (seedEquiv Q').M_mul
      have h7 := isFrameMatrix_of_mul (P.mutate i).Λ_skew (P.mutate i).M_mul
      rw [h1] at h7
      rw [show (seedEquiv Q').M = _ from h3] at h6
      exact h6.unique (S.isToricFrame_mutationFrame i 1) h7
    rw [h5]
    exact P.isMutation_mutate i

end ToricSeed

/-- The based quantum torus of a quantum seed is the same in the two presentations. -/
theorem laurentTorus_agreement (S : Canon.QuantumSeed v F ex) :
    S.laurentTorus = (seedEquiv S).quantumTorus := by
  refine le_antisymm (fun x hx => Algebra.span_le_adjoin k _ hx) ?_
  exact Algebra.adjoin_le fun x hx => Submodule.subset_span hx

/-- Two quantum seeds have the same exchange type when the principal parts of their exchange
matrices do. -/
theorem sameExchangeType_agreement {κ : Type*} [Fintype κ] [DecidableEq κ] {ex' : Finset κ}
    {k' : Type*} [CommRing k'] {v' : k'ˣ} {F' : Type*} [DivisionRing F'] [Algebra k' F']
    (S : Canon.QuantumSeed v F ex) (T : Canon.QuantumSeed v' F' ex') :
    S.SameExchangeType T ↔ Cluster.SameExchangeType (principalPart S.B) (principalPart T.B) := by
  constructor
  · rintro ⟨S₁, T₁, hS, hT, e, he⟩
    have h1 := (QuantumSeed.mutationEquiv_ofOther (.refl ι) (fun _ => .rfl) hS).sameExchangeType
    have h2 := (QuantumSeed.mutationEquiv_ofOther (.refl κ) (fun _ => .rfl) hT).sameExchangeType
    have h3 : Matrix.reindex e e (principalPart S₁.B) = principalPart T₁.B := by
      ext i j
      simpa [principalPart] using (he (e.symm i) (e.symm j)).symm
    exact h1.trans ((h3 ▸ sameExchangeType_reindex e _).trans h2.symm)
  · rintro ⟨e, he⟩
    have h1 : Cluster.SameExchangeType (principalPart T.B)
        (Matrix.reindex e e (principalPart S.B)) :=
      ⟨Equiv.refl _, by simpa using reflTransGen_matrixMutation_symm he⟩
    obtain ⟨T', hT', h2⟩ := (seedEquiv T).exists_mutationEquiv_of_sameExchangeType h1
    obtain ⟨T₁, hT₁, rfl⟩ := hT'.exists_ofOther
    refine ⟨S, T₁, .refl _, hT₁, e, fun i j => ?_⟩
    exact (congrFun (congrFun h2 (e i)) (e j)).trans (by simp [principalPart])

/-- The exchange form of a mutated seed is the part in the first rows of the mutated exchange
matrix, whatever the coefficient rows below the exchange form are. -/
theorem mutateForm_agreement {I' : Type*} [DecidableEq I'] (ε : Matrix ι ι ℤ)
    (C : Matrix I' ι ℤ) (i : ι) :
    Canon.mutateForm ε i = ((Matrix.fromRows ε C).mutate i).toRows₁ := by
  ext j l
  by_cases h : j = i ∨ l = i
  · simp [Canon.mutateForm, Canon.mutateExchangeMatrix, Matrix.mutate, h]
  · have h1 := max_zero_sub_max_neg_zero (ε j i)
    have h2 := max_zero_sub_max_neg_zero (ε i l)
    simp [Canon.mutateForm, Canon.mutateExchangeMatrix, Matrix.mutate, h,
      abs_mul_add_mul_abs_ediv_two]
    linear_combination (-max (ε j i) 0) * h2 - (max (-ε i l) 0) * h1

end Published3.Links.QuantumSeed
