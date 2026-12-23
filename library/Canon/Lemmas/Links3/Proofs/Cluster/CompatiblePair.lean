import Canon.Cluster.Freezing
import Canon.Lemmas.SharedLemmasB.Proofs.BasedQuantumTorus
import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Lemmas.RingTheory.OreFractionField
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Construction
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Frame
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionHom
import Canon.Published3.Cluster.CompatibleSeed

/-!
# Toric frames and compatible pairs of quantum seeds

Toric frames are the quantum seeds without exchangeable indices, and the toric frame of a quantum
seed is the seed with all its indices frozen. The diagonal matrix chosen for a quantum seed has at
the exchangeable indices the official entries. The two quantum seeds of a compatible pair of
matrices correspond to each other under an isomorphism of their skew fields.
-/

noncomputable section

namespace Published3.Links.CompatiblePair

open Matrix Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

section Frame

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]

/-- A toric frame is the same thing as a quantum seed without exchangeable indices. -/
def frameEquiv : Canon.ToricFrame v F ι ≃ Cluster.QuantumSeed v F (∅ : Finset ι) where
  toFun T :=
    { B := fun _ j ↦ absurd j.2 (Finset.notMem_empty _)
      Λ := T.Λ
      M := T.M
      principal_skew := fun i ↦ absurd i.2 (Finset.notMem_empty _)
      Λ_skew := T.Λ_skew
      compatible := ⟨1, fun _ ↦ one_pos, by
        ext i j
        exact absurd j.2 (Finset.notMem_empty _)⟩
      M_mul := T.M_mul
      M_linearIndependent := T.linearIndependent_M
      M_fractions := fun x ↦ by
        obtain ⟨a, ha, b, hb, h⟩ := T.exists_fraction x
        exact ⟨b, hb, a, ha, h⟩ }
  invFun S :=
    { Λ := S.Λ
      M := S.M
      Λ_skew := S.Λ_skew
      M_mul := S.M_mul
      linearIndependent_M := S.M_linearIndependent
      exists_fraction := fun x ↦ by
        obtain ⟨a, ha, b, hb, h⟩ := S.M_fractions x
        exact ⟨b, hb, a, ha, h⟩ }
  left_inv _ := rfl
  right_inv S := by
    ext i j
    · exact absurd j.2 (Finset.notMem_empty _)
    · rfl
    · rfl

/-- The toric frame of a quantum seed is the seed with all its indices frozen. -/
theorem frameEquiv_toricFrame (S : Canon.QuantumSeed v F ex) :
    frameEquiv S.toricFrame =
      (QuantumSeed.seedEquiv S).freeze ∅ (Finset.empty_subset ex) := by
  ext i j
  · exact absurd j.2 (Finset.notMem_empty _)
  · rfl
  · rfl

/-- The diagonal matrix chosen for a quantum seed has at an exchangeable index the entry of its
compatible pair of matrices. -/
theorem compatDiag_eq (S : Canon.QuantumSeed v F ex) (j : ex) :
    S.compatDiag j = Published3.QuantumSeed.compatDiagonal S.B S.Λ j :=
  ((S.compatible.choose_spec.2 j j).trans (if_pos rfl)).symm

end Frame

/-- A pair of matrices is compatible exactly when the second matrix is skew-symmetric and the
product is a positive diagonal matrix on the columns of the exchangeable indices. -/
theorem isCompatiblePair_iff (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) :
    Published3.QuantumSeed.IsCompatiblePair B Λ ↔ (∀ i j, Λ i j = -Λ j i) ∧
      ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ ∀ (i : ι) (j : ex), (Λ * B) i j = if i = j then d i else 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨d, hd, h⟩ j ↦ ⟨?_, fun i hij ↦ ?_⟩⟩
  · refine ⟨fun i ↦ if hi : i ∈ ex then (Λ * B) i ⟨i, hi⟩ else 1, fun i ↦ ?_, fun i j ↦ ?_⟩
    · beta_reduce
      split_ifs with hi
      exacts [(h ⟨i, hi⟩).1, one_pos]
    · split_ifs with hij
      · subst hij
        simp
      · exact (h j).2 i hij
  · exact (hd j).trans_eq ((h j j).trans (if_pos rfl)).symm
  · exact (h i j).trans (if_neg hij)

section Seed

open Skein

variable {k : Type*} [CommRing k] [IsDomain k]

omit [DecidableEq ι] in
/-- The two quantum tori of a matrix are isomorphic, monomials going to monomials. -/
private def torusEquiv (v : kˣ) (Λ : Matrix ι ι ℤ) :
    Canon.BasedQuantumTorus v Λ ≃ₐ[k] QuantumTorus k v (TorusModel.form Λ) :=
  AlgEquiv.ofAlgHom
    (Canon.BasedQuantumTorus.lift (QuantumTorus.e v _) QuantumTorus.e_zero fun a b ↦ by
      rw [QuantumTorus.e_mul_e, TorusModel.form_apply])
    (QuantumTorus.lift (Canon.BasedQuantumTorus.monomial v _)
      (fun a b ↦ by rw [Canon.BasedQuantumTorus.monomial_mul_monomial, TorusModel.form_apply])
      (Canon.BasedQuantumTorus.monomial_zero v _))
    (QuantumTorus.algHom_ext fun a ↦ (congrArg _ (QuantumTorus.lift_e _ _ _ a)).trans
      (Canon.BasedQuantumTorus.lift_monomial _ _ _ a))
    (Canon.BasedQuantumTorus.algHom_ext fun a ↦
      (congrArg _ (Canon.BasedQuantumTorus.lift_monomial _ _ _ a)).trans
        (QuantumTorus.lift_e _ _ _ a))

/-- The two quantum seeds of a compatible pair have the same matrices, and exactly one isomorphism
of their skew fields carries the frame of one to that of the other. -/
theorem ofCompatiblePair_agreement (v : kˣ) (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)
    (hB : ∀ i j : ex, B i j = -B j i) (h : Published3.QuantumSeed.IsCompatiblePair B Λ) :
    let S := Canon.QuantumSeed.ofCompatible v B Λ hB h.1 ((isCompatiblePair_iff B Λ).1 h).2
    let S' := Published3.QuantumSeed.ofCompatiblePair v B Λ hB h
    S.B = S'.B ∧ S.Λ = S'.Λ ∧
      ∃! φ : Canon.BasedQuantumTorus.FractionRing v Λ ≃ₐ[k]
        QuantumTorus.FractionField k v (TorusModel.form Λ), ∀ a, φ (S.M a) = S'.M a := by
  have h₀ (a : ι → ℤ) : OreLocalization.congrAlgEquiv (torusEquiv v Λ)
      (Canon.BasedQuantumTorus.toFractionRing v Λ (Canon.BasedQuantumTorus.monomial v Λ a)) =
        TorusModel.monomial v Λ a :=
    (OreLocalization.congrAlgEquiv_numeratorHom (torusEquiv v Λ) _).trans
      (congrArg (QuantumTorus.toFractionField v _)
        (Canon.BasedQuantumTorus.lift_monomial _ _ _ a))
  refine ⟨rfl, rfl, OreLocalization.congrAlgEquiv (torusEquiv v Λ), h₀, fun φ hφ ↦ ?_⟩
  refine AlgEquiv.coe_toAlgHom_injective (Canon.BasedQuantumTorus.fractionAlgHom_ext fun a ↦ ?_)
  exact (hφ a).trans (h₀ a).symm

end Seed

end Published3.Links.CompatiblePair

end
