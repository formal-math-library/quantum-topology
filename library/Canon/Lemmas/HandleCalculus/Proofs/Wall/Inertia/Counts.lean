/-
Numbers of squares of a closed four-manifold, corrected by its first Betti number.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Squares
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Counts of a closed four-manifold

The counts of a closed four-manifold are the numbers of positive and negative squares of its
intersection form, each less the first Betti number.  Surgery on a circle raises both by one,
whether or not the circle is torsion in homology, so they compare manifolds that become simply
connected by equally many surgeries.

## Main definitions

* `HandleCalculus.Wall.HasCounts`: the two counts.

## Main results

* `HandleCalculus.Wall.HasCounts.unique`: the counts are determined by the manifold.
* `HandleCalculus.Wall.HasDiagForm.hasSquares`: the squares of a diagonal form.
* `HandleCalculus.Wall.HasDiagForm.hasCounts`: the counts of a diagonal form.
-/

open Set Function Manifold AlgebraicTopology SingularHomology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Wall

/-- The first homology is finitely generated and the numbers of positive and negative squares of
the intersection form, each less the first Betti number, are `P` and `N`. -/
def HasCounts (W : ClosedFour) (P N : ℤ) : Prop :=
  Module.Finite ℤ (integralH1 W.carrier) ∧ ∃ (Q : LinearMap.BilinForm ℤ (H₂ W.carrier)) (p q : ℕ),
    IsHomologyIntersectionForm W.orientation Q ∧ HasSquares Q p q ∧
      P = p - Module.finrank ℤ (integralH1 W.carrier) ∧
      N = q - Module.finrank ℤ (integralH1 W.carrier)

variable {W : ClosedFour} {P N P' N' : ℤ} {p q : ℕ}

/-- The counts are unique. -/
theorem HasCounts.unique (h : HasCounts W P N) (h' : HasCounts W P' N') : P = P' ∧ N = N' := by
  obtain ⟨-, Q, p, q, hQ, hs, rfl, rfl⟩ := h
  obtain ⟨-, Q', p', q', hQ', hs', rfl, rfl⟩ := h'
  obtain rfl : Q = Q' := (existsUnique_form W.orientation).unique hQ hQ'
  obtain ⟨rfl, rfl⟩ := hs.unique hs'
  exact ⟨rfl, rfl⟩

/-- One half of `HasDiagForm.hasSquares`. -/
private theorem isGreatest_of_diagonal {H : Type*} [AddCommGroup H] [Module ℤ H]
    {Q : LinearMap.BilinForm ℤ H} (φ : H ≃ₗ[ℤ] (Fin p → ℤ) × (Fin q → ℤ))
    (hφ : ∀ x, Q x x = (φ x).1 ⬝ᵥ (φ x).1 - (φ x).2 ⬝ᵥ (φ x).2) :
    IsGreatest {n | ∃ v : Fin n → H, IsPositiveFamily Q v} p := by
  refine ⟨⟨fun i => φ.symm (Pi.single i 1, 0), fun c hc => ?_⟩, ?_⟩
  · have e : φ (Fintype.linearCombination ℤ (fun i => φ.symm (Pi.single i 1, 0)) c) = (c, 0) := by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · ext j
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    have h0 : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)
    rw [hφ, e]
    simpa using lt_of_le_of_ne h0 fun h => hc (dotProduct_self_eq_zero.1 h.symm)
  · rintro n ⟨v, hv⟩
    let f : (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ) :=
      LinearMap.fst ℤ (Fin p → ℤ) (Fin q → ℤ) ∘ₗ φ.toLinearMap ∘ₗ Fintype.linearCombination ℤ v
    have hf : Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hne
      have h := hv c hne
      rw [hφ, show (φ (Fintype.linearCombination ℤ v c)).1 = 0 from hc] at h
      simp only [zero_dotProduct, zero_sub, Left.neg_pos_iff] at h
      exact absurd h (not_lt.2 (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- A diagonal form has its numbers of squares. -/
theorem HasDiagForm.hasSquares (h : HasDiagForm W p q) :
    ∃ Q : LinearMap.BilinForm ℤ (H₂ W.carrier),
      IsHomologyIntersectionForm W.orientation Q ∧ HasSquares Q p q := by
  obtain ⟨Q, φ, hQ, hφ⟩ := h
  refine ⟨Q, hQ, isGreatest_of_diagonal φ fun x => hφ x x, ?_⟩
  exact isGreatest_of_diagonal (φ.trans (LinearEquiv.prodComm ℤ _ _)) fun x => by
    simp [hφ]

/-- The counts of a simply connected manifold with diagonal form are its numbers of squares. -/
theorem HasDiagForm.hasCounts [SimplyConnectedSpace W.carrier] (h : HasDiagForm W p q) :
    HasCounts W p q := by
  have : Subsingleton (integralH1 W.carrier) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  obtain ⟨Q, hQ, hs⟩ := h.hasSquares
  refine ⟨inferInstance, Q, p, q, hQ, hs, ?_, ?_⟩ <;>
    simp [Module.finrank_zero_of_subsingleton]

end HandleCalculus.Wall
