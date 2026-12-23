/-
Closed problems with another last unknown and two blocks of equations exchanged.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlacedLists

/-!
# Another last unknown on the closed disc

The last unknown of a problem on the closed disc is exchanged for a combination of the unknowns, and
two blocks of the equations change places.  The sign changes by the parity of the blocks and by the
sign of the coefficient of the old last unknown.

## Main results

* `KnotContact.EndProblem.HasClosedSign.exchange`: the sign, when this coefficient is negative.
-/

open FloerAnalysis.Orientation List SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **Another last unknown**, with a negative coefficient of the old one, and two blocks of
equations exchanged. -/
theorem EndProblem.HasClosedSign.exchange {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {n : ℕ} {ψ : Fin n → ℂ → Vec} {φ φ' S : ℂ → Vec} {a b c : List ((ℂ → Vec) → ℝ)} {σ : ℤˣ}
    (h : (ofLists F B (ofFn ψ ++ [φ]) (a ++ b ++ c)).HasClosedSign σ) (hB : B ∈ closedPotentials)
    (hS : ContDiffOn ℝ ∞ S upperHalf ∧ (∀ z ∉ upperHalf, S z = 0) ∧
      (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → S z = 0) ∧ ∀ s : ℝ, S s ∈ (F s).range)
    (hq : ∀ q ∈ a ++ b ++ c, q S = 0 ∧ q 0 = 0) {d : Fin n → ℝ} {d₀ : ℝ} (hd₀ : d₀ < 0)
    (hφ : φ' = ∑ j, d j • ψ j + d₀ • φ + dbarOperator (Fin.elim0 : Fin 0 → ℝ) B S) :
    (ofLists F B (ofFn ψ ++ [φ']) (a ++ c ++ b)).HasClosedSign
      (-((-1) ^ (b.length * c.length) * σ)) := by
  have hl (φ : ℂ → Vec) (L : List ((ℂ → Vec) → ℝ)) : ofLists F B (ofFn ψ ++ [φ]) L =
      ⟨F, B, n + 1, Fin.snoc ψ φ, L.length, L.get⟩ := by
    rw [← ofLists_ofFn, ofFn_succ', ofFn_get]
    simp
  have h0 : (a ++ c ++ b).length = (a ++ b ++ c).length := by simp; lia
  have h' : (a ++ b ++ c).length = a.length + b.length + c.length := by simp; lia
  let q : Equiv.Perm (Fin (a ++ b ++ c).length) :=
    (finCongr h').symm.permCongr (blockRotation a.length b.length c.length)
  have hq' : Equiv.Perm.sign (((finCongr h0).trans q).trans (finCongr h0.symm)) =
      (-1) ^ (b.length * c.length) := by
    rw [show ((finCongr h0).trans q).trans (finCongr h0.symm) = (finCongr h0).symm.permCongr q from
      rfl, Equiv.Perm.sign_permCongr]
    exact (Equiv.Perm.sign_permCongr _ _).trans (Units.ext (by
      rw [sign_blockRotation]
      push_cast
      rw [mul_comm]))
  rw [hl] at h ⊢
  have key := h.of_matrix (E' := ⟨F, B, n + 1, Fin.snoc ψ φ', (a ++ c ++ b).length,
    (a ++ c ++ b).get⟩) (τ := -1) hB rfl (fun _ _ => rfl) (Equiv.refl _) ((finCongr h0).trans q) h0
    (A := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).updateCol (Fin.last n) (Fin.snoc d d₀)) ?_
    (S := Fin.snoc (fun _ => (0 : ℂ → Vec)) S) ?_ ?_ ?_ ?_ fun _ => rfl
  · rw [hq'] at key
    convert key using 1
    rw [mul_neg_one, neg_mul, mul_comm]
  · rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simpa using hd₀
  · refine Fin.lastCases (by simpa using hS) fun j => ?_
    simp only [Fin.snoc_castSucc]
    exact ⟨contDiffOn_const, fun _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩, fun s => (F s).range.zero_mem⟩
  · intro i j
    obtain ⟨h1, h2⟩ := hq _ (List.get_mem (a ++ b ++ c) i)
    exact Fin.lastCases (by simpa using h1) (fun j => by simpa using h2) j
  · refine Fin.lastCases ?_ fun j => ?_
    · simp [Fin.sum_univ_castSucc, hφ]
    · simp only [Equiv.refl_symm, Equiv.refl_apply, Fin.snoc_castSucc,
        Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne]
      rw [Fintype.sum_eq_single j.castSucc fun i hi => by rw [Matrix.one_apply_ne hi, zero_smul],
        Matrix.one_apply_eq, one_smul, Fin.snoc_castSucc, dbarOperator_zero, add_zero]
  · exact fun i ξ => congrFun (get_append_swap a c b h0 h' i) ξ

end KnotContact

end
