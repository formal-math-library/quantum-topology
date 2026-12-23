/-
Cycles of odd length are no principal graphs.
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.Invariants
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# Cycles of odd length are no principal graphs

The vertices of a principal graph have a parity, which changes along every edge. So a cycle of odd
length is the principal graph of no standard invariant.

## Main results

* `FurtherTheorems.IndexFour.hasInvariants_affineDynkinA_two_mul`
-/

open PointedGraph Subfactor VonNeumannAlgebra

universe v w

namespace FurtherTheorems.IndexFour

/-- The parity of the vertices of a principal graph changes along every edge. -/
theorem exists_parity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {V : Type*} {Γ : PointedGraph V} (h : IsPrincipalGraph N M Γ) :
    ∃ p : V → ZMod 2, ∀ a b, Γ.adj a b ≠ 0 → p b = p a + 1 := by
  obtain ⟨B, _, _, _, _, T, e, tr, hT⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top h.1 h.2.1 h.2.2.1 h.2.2.2.1
  obtain ⟨f, -, hf⟩ := (SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hT Γ).1 h
  refine ⟨fun a => ((f a).1 : ZMod 2), fun a b hab => ?_⟩
  rw [← hf] at hab
  by_cases h1 : (f b).1 = (f a).1 + 1
  · exact (congrArg Nat.cast h1).trans (Nat.cast_succ _)
  by_cases h2 : (f a).1 = (f b).1 + 1
  · refine CharTwo.add_eq_iff_eq_add.1 ?_
    exact ((congrArg Nat.cast h2).trans (Nat.cast_succ _)).symm
  · exact absurd ((if_neg h1).trans (if_neg h2)) hab

/-- A cycle of odd length is the principal graph of no standard invariant. -/
theorem hasInvariants_affineDynkinA_two_mul (n : ℕ) :
    HasInvariants.{v, w} (affineDynkinA (2 * n)) 0 := by
  refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun K _ _ _ P Q W Δ _ _ hΔ ⟨f, hf⟩ => ?_⟩
  obtain ⟨p, hp⟩ := exists_parity hΔ
  have h1 : ∀ a : Fin (2 * n + 1), p (f.symm (a + 1)) = p (f.symm a) + 1 := fun a =>
    hp _ _ fun h0 => by
      rw [← hf, f.apply_symm_apply, f.apply_symm_apply] at h0
      simp [affineDynkinA] at h0
  have h2 : ∀ k : ℕ, p (f.symm (k • 1)) = p (f.symm 0) + k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, h1, ih, Nat.cast_succ, add_assoc]
  have h3 := h2 (Fintype.card (Fin (2 * n + 1)))
  rw [card_nsmul_eq_zero, left_eq_add, Fintype.card_fin] at h3
  have h4 : (2 : ZMod 2) = 0 := rfl
  simp [h4] at h3

end FurtherTheorems.IndexFour
