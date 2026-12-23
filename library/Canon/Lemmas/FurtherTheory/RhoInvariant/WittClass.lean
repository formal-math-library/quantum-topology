/-
The equivariant signature as a homomorphism from a Witt group.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing

/-!
# The signature of a Witt class

Let `K` be the skew field of fractions of `ℂ[Γ]`, for a PTFA group `Γ`.  A non-singular hermitian
form over `K` has, in a suitable basis, a hermitian matrix over `ℂ[Γ]` with independent rows.  Its
`L²`-signature is unchanged by a change of the basis over `K`, additive for orthogonal sums and
zero if the form vanishes on half of a basis: it is a homomorphism from the Witt group of `K`.  The
intersection form of a compact 4-manifold, modulo its radical, is such a form, and its value is the
signature of the manifold.

## Main results

* `FurtherTheory.Rho.exists_wittHomomorphism`: the homomorphism and its value for manifolds.
-/

open AlgebraicTopology GroupRing Function
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology.Rho

noncomputable section

namespace FurtherTheory.Rho

variable {Γ : Type} [Group Γ]

/-- A maximal family with independent rows has a non-singular Gram matrix. -/
theorem vecMul_gram_eq_zero [NoZeroDivisors (MonoidAlgebra ℂ Γ)] {α : Type*}
    {B : α → α → MonoidAlgebra ℂ Γ} (hB : ∀ x y, B x y = adjointElement (B y x)) {k : ℕ}
    {y : Fin k → α} (hy : RowsIndependent B y) (hs : IsSpanning B y)
    {c : Fin k → MonoidAlgebra ℂ Γ} (hc : ∀ j, ∑ i, c i * B (y i) (y j) = 0) : c = 0 := by
  refine hy c fun w => ?_
  obtain ⟨r, hr, d, hd⟩ := hs w
  let _ := groupStarRing Γ
  have h1 : ∀ i, B (y i) w * adjointElement r = ∑ j, B (y i) (y j) * adjointElement (d j) := by
    intro i
    have h := congrArg adjointElement (hd (y i))
    rw [adjointElement_mul, ← hB, ← adjointAddHom_apply (∑ j, _), map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [adjointAddHom_apply, adjointElement_mul, ← hB]
  refine (mul_eq_zero.1 (?_ : _ * adjointElement r = 0)).resolve_right fun h0 =>
    hr (star_eq_zero.1 h0)
  rw [Finset.sum_mul]
  simp only [mul_assoc, h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, hc, zero_mul]

/-- **The homomorphism of the Witt group.** -/
theorem exists_wittHomomorphism (hΓ : Group.IsPolyTorsionFreeAbelian Γ) :
    ∃ σ : ∀ k : ℕ, Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) → ℝ,
      (∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = adjointElement (A j i)) → IsL2Signature A (σ k A)) ∧
      (∀ (k : ℕ) (A P : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = adjointElement (A j i)) → (∀ x, Matrix.vecMul x P = 0 → x = 0) →
          σ k (P * A * Matrix.of fun i j => adjointElement (P j i)) = σ k A) ∧
      (∀ (k l : ℕ) (A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ))
        (B : Matrix (Fin l) (Fin l) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = adjointElement (A j i)) → (∀ i j, B i j = adjointElement (B j i)) →
          σ (k + l) ((Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv) =
            σ k A + σ l B) ∧
      (∀ (k : ℕ) (A : Matrix (Fin (k + k)) (Fin (k + k)) (MonoidAlgebra ℂ Γ)),
        (∀ i j, A i j = adjointElement (A j i)) → (∀ x, Matrix.vecMul x A = 0 → x = 0) →
          (∀ i j : Fin k, A (Fin.castAdd k i) (Fin.castAdd k j) = 0) → σ (k + k) A = 0) ∧
      ∀ (V : Type) [TopologicalSpace V] [CompactSpace V], IsTopologicalManifold 4 V →
        ∀ (a : singularCochain V Γ 1) (z : singularChain V 4), IsGroupCocycle a →
          singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3 →
            ∃ (k : ℕ) (φ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2),
              (∀ i, φ i ∈ equivariantCocycles a (boundary 4 V)) ∧
              (∀ x, Matrix.vecMul x
                (Matrix.of fun i j => equivariantPairing a z (φ i) (φ j)) = 0 → x = 0) ∧
              (∀ ψ ∈ equivariantCocycles a (boundary 4 V), ∃ r ≠ (0 : MonoidAlgebra ℂ Γ),
                ∃ d : Fin k → MonoidAlgebra ℂ Γ, ∀ χ ∈ equivariantCocycles a (boundary 4 V),
                  r * equivariantPairing a z ψ χ = ∑ i, d i * equivariantPairing a z (φ i) χ) ∧
              IsEquivariantL2Signature a z
                (σ k (Matrix.of fun i j => equivariantPairing a z (φ i) (φ j))) := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  let σ : ∀ k : ℕ, Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ) → ℝ := fun k A =>
    Classical.epsilon (IsL2Signature A)
  have hσ : ∀ {k : ℕ} {A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)},
      (∀ i j, A i j = adjointElement (A j i)) → IsL2Signature A (σ k A) := fun hA =>
    Classical.epsilon_spec (exists_isL2Signature hA)
  refine ⟨σ, fun _ _ hA => hσ hA, fun k A P hA hP => ?_, fun k l A B hA hB => ?_, fun k A hA hA' h0 => ?_,
    fun V _ _ hV a z ha hz => ?_⟩
  · have h := isL2Signature_congr (hσ hA) P (regularOperator_injective hF P hP)
    exact isL2Signature_unique (hσ h.1) h
  · have h := isL2Signature_fromBlocks finSumFinEquiv (hσ hA) (hσ hB)
    exact isL2Signature_unique (hσ h.1) h
  · refine isL2Signature_unique (hσ hA) (isL2Signature_zero_of_vanishes_on_half hA
      (s := Finset.univ.map (Fin.castAddEmb k)) (fun i hi j hj => ?_) ?_
      (regularOperator_injective hF A hA'))
    · obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨j', -, rfl⟩ := Finset.mem_map.1 hj
      exact h0 i' j'
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, two_mul]
  · have := hV.t2Space
    have := hV.1
    let _ := TopologicalSpace.metrizableSpaceMetric V
    have hB := cocyclePairing_symm (S := boundary 4 V) ha hz
    obtain ⟨K, hK⟩ := exists_rank_bound hV hF ha hz
    obtain ⟨k, -, y, -, hy, -, hmax⟩ :=
      exists_maximal_extension hK (Nat.zero_le K) Fin.elim0 fun c _ => funext fun i => i.elim0
    have hs : IsSpanning (cocyclePairing a z (boundary 4 V)) y := fun w =>
      exists_mul_eq_sum hy (hmax w)
    refine ⟨k, fun i => (y i).1, fun i => (y i).2, fun x hx => ?_, fun ψ hψ => ?_, ?_⟩
    · exact vecMul_gram_eq_zero hB hy hs fun j => congrFun hx j
    · obtain ⟨r, hr, d, hd⟩ := hs ⟨ψ, hψ⟩
      exact ⟨r, hr, d, fun χ hχ => hd ⟨χ, hχ⟩⟩
    · exact (isEquivariantL2Signature_iff hV hΓ ha hz hB).2 ⟨k, y, hs, hσ fun i j => hB _ _⟩

end FurtherTheory.Rho

end
