/-
The generator in a finite volume as a convergent sum of pieces.
-/
import Canon.Lemmas.LatticeDynamics.Generator

/-!
# The pieces of a finite-volume generator

* `LatticeDynamics.exists_hasSum_pieces`: the averaged evolution of a finite-range sum of terms is
  the sum over centres and radii of local self-adjoint pieces bounded by `pieceBound`.
-/

open MeasureTheory Finset

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- **The generator as a sum of pieces.** -/
theorem exists_hasSum_pieces (R Q : ℕ) {M : ℝ} (hM : 0 ≤ M) {W : ℝ → ℝ} (hW : Integrable W) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A},
      IsLocalNet P → ∀ {ι : Type*} [Fintype ι] (S : ι → Finset V) (anchor : ι → V) (h a : ι → A)
      (Λ : Finset V), (∀ i, anchor i ∈ S i) → (∀ i, S i ⊆ Λ) → (∀ i, S i ⊆ G.ball (anchor i) R) →
      (∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i, h i ∈ P (S i)) → (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) →
      (∀ i, a i ∈ P (S i)) → (∀ i, IsSelfAdjoint (a i)) → (∀ i, ‖a i‖ ≤ M) →
      ∃ Ψ : Λ → ℕ → A, (∀ x n, IsSelfAdjoint (Ψ x n) ∧ ‖Ψ x n‖ ≤ C * pieceBound W v n ∧
          Ψ x n ∈ P (Λ ∩ G.ball x n)) ∧
        HasSum (fun p : Λ × ℕ => Ψ p.1 p.2) (smearedEvolution W (∑ i, h i) (∑ i, a i)) := by
  classical
  obtain ⟨v, C, hv, hC, hpiece⟩ := exists_norm_generatorPiece_le G R Q hM hW
  refine ⟨v, C, hv, hC, ?_⟩
  intro A _ P hP ι _ S anchor h a Λ hancS hSΛ hS hQ hmem hsa hnorm hamem hasa hanorm
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ Λ, Λ ⊆ G.ball x N :=
    ⟨Λ.sup fun x => Λ.sup (G.dist x), fun x hx z hz => (G.mem_ball _ _ _).2
      ((le_sup (f := G.dist x) hz).trans (le_sup (f := fun x => Λ.sup (G.dist x)) hx))⟩
  have hHsa : IsSelfAdjoint (∑ i, h i) := by simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  refine ⟨fun x n => if n ≤ N then generatorPiece G hP W Λ anchor (∑ i, h i) a x.1 n else 0,
    fun x n => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨isSelfAdjoint_generatorPiece G hHsa hasa _ _,
        hpiece hP S anchor h a Λ hS hQ hmem hsa hnorm hamem hanorm _ _,
        generatorPiece_mem G hW hHsa (sum_mem fun i _ => hP.mono (hSΛ i) (hmem i))
          (fun i => hP.mono (hSΛ i) (hamem i)) _ _⟩
    · exact ⟨IsSelfAdjoint.zero _,
        norm_zero.trans_le (mul_nonneg hC.le (pieceBound_nonneg W v n)), zero_mem _⟩
  · rw [← sum_generatorPiece G (hP := hP) hW hHsa (a := a) (fun i => hSΛ i (hancS i)) hN]
    have hsum : ∑ x ∈ Λ, ∑ n ∈ range (N + 1), generatorPiece G hP W Λ anchor (∑ i, h i) a x n =
        ∑ p ∈ (univ : Finset Λ) ×ˢ range (N + 1),
          if p.2 ≤ N then generatorPiece G hP W Λ anchor (∑ i, h i) a p.1.1 p.2 else 0 := by
      rw [sum_product, sum_coe_sort Λ fun x => ∑ n ∈ range (N + 1),
        if n ≤ N then generatorPiece G hP W Λ anchor (∑ i, h i) a x n else 0]
      exact sum_congr rfl fun x _ => sum_congr rfl fun n hn => by
        rw [if_pos (Nat.lt_succ_iff.1 (mem_range.1 hn))]
    rw [hsum]
    exact hasSum_sum_of_ne_finset_zero fun p hp => if_neg fun hle =>
      hp (mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.lt_succ_of_le hle)⟩)

end LatticeDynamics
