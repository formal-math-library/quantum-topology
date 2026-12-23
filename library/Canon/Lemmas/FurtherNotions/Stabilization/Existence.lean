/-
Symmetry types in dimension at least three have one stabilization.
-/
import Canon.Lemmas.FurtherNotions.Stabilization.CompactTurns
import Canon.Lemmas.FurtherNotions.Stabilization.Extension
import Canon.Lemmas.FurtherNotions.Stabilization.OrthogonalRepresentation
import Canon.Lemmas.SymmetryType.SpinCover.Existence

/-!
# Existence and uniqueness of stabilizations

A symmetry type in dimension `n ≥ 3` has a stabilization (Freed–Hopkins, Theorem 2.19), and only one
up to isomorphism: a compact group over `O(n + k + 1)` is determined by the elements that fix the
first coordinate vector.

* `FurtherNotions.nonempty_stabilization`: existence.
* `FurtherNotions.exists_stabilization_isomorphism`: uniqueness.
-/

open Matrix SymmetryType

universe u

namespace FurtherNotions

/-- Freed–Hopkins, Theorem 2.19: a symmetry type in dimension `n ≥ 3` has a stabilization. -/
theorem nonempty_stabilization {n : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) (hn : 3 ≤ n) : Nonempty S.Stabilization := by
  have := S.isTopologicalGroup
  have := S.compactSpace
  obtain ⟨N, f, hf, hfi⟩ := S.exists_faithful
  obtain ⟨M, η, hη, hηi⟩ := exists_orthogonal_faithful hf hfi
  obtain ⟨T, hTπ, hT⟩ := exists_turnSystem hη hηi S.continuous_ρ S.specialOrthogonal_le
  exact nonempty_stabilization_of_turnSystem S hn T hTπ hT η hη hηi

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

/-- **A symmetry type in dimension `n ≥ 3` has one stabilization** up to isomorphism: the groups of
two stabilizations are isomorphic over the orthogonal groups, compatibly with the inclusions and with
the given group. -/
theorem exists_stabilization_isomorphism (hn : 3 ≤ n) (T T' : S.Stabilization) :
    ∃ e : ∀ k, T.group k ≃ₜ* T'.group k, (∀ k g, T'.ρ k (e k g) = T.ρ k g) ∧
      (∀ k g, e (k + 1) (T.incl k g) = T'.incl k (e k g)) ∧ ∀ h, e 0 (T.equiv h) = T'.equiv h := by
  have turns : ∀ (T : S.Stabilization) k, T2Space (T.group k) ∧
      ∃ U : TurnSystem (n + k) (T.group k), U.π = T.ρ k ∧
        Continuous fun p : {q : (Fin (n + k) → ℝ) × (Fin (n + k) → ℝ) //
          IsOrthoPair q.1 q.2} × ℝ => U.turn p.1.1.1 p.1.1.2 p.2 := fun T k => by
    obtain ⟨N, f, hf, hfi⟩ := T.exists_faithful k
    obtain ⟨M, η, hη, hηi⟩ := exists_orthogonal_faithful hf hfi
    exact ⟨.of_injective_continuous hηi hη,
      exists_turnSystem hη hηi (T.continuous_ρ k) (T.specialOrthogonal_le k)⟩
  have homeo : ∀ {k} (e : T.group k ≃* T'.group k), Continuous e →
      ∃ e' : T.group k ≃ₜ* T'.group k, ∀ g, e' g = e g := fun {k} e he => by
    have := (turns T' k).1
    exact ⟨⟨e, he, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) he⟩,
      fun _ => rfl⟩
  have step : ∀ k (e : {e : T.group k ≃ₜ* T'.group k // ∀ g, T'.ρ k (e g) = T.ρ k g}),
      ∃ e' : {e : T.group (k + 1) ≃ₜ* T'.group (k + 1) // ∀ g, T'.ρ (k + 1) (e g) = T.ρ (k + 1) g},
        ∀ g, e'.1 (T.incl k g) = T'.incl k (e.1 g) := fun k ⟨e, he⟩ => by
    obtain ⟨_, U, hU, hUc⟩ := turns T (k + 1)
    obtain ⟨_, U', hU', hUc'⟩ := turns T' (k + 1)
    have hj : IsStabilizer (m := n + k) U.π (T.ρ k) (T.incl k) :=
      ⟨hU ▸ T.ρ_incl k, hU ▸ T.existsUnique_incl_eq k⟩
    have hj' : IsStabilizer (m := n + k) U'.π (T.ρ k)
        ((T'.incl k).comp (e : T.group k →* T'.group k)) := by
      refine ⟨fun x => ?_, fun g A h => ?_⟩
      · rw [hU', ← he x]
        exact T'.ρ_incl k (e x)
      · obtain ⟨y, ⟨hy, hA⟩, hu⟩ := T'.existsUnique_incl_eq k g A (hU' ▸ h)
        refine ⟨e.symm y, ⟨?_, ?_⟩, fun x hx => ?_⟩
        · show T'.incl k (e (e.symm y)) = g
          rw [e.apply_symm_apply, hy]
        · rw [← he, e.apply_symm_apply, hA]
        · rw [← hu (e x) ⟨hx.1, (he x).trans hx.2⟩, e.symm_apply_apply]
    obtain ⟨E, hE, hEπ, hEj⟩ := exists_extension (m := n + k) (by omega) hUc hUc' hj hj'
      (T.continuous_incl k) ((T'.continuous_incl k).comp e.continuous)
    obtain ⟨E', hE'⟩ := homeo E hE
    exact ⟨⟨E', fun g => by rw [hE', ← hU, ← hU', hEπ]⟩, fun g => (hE' _).trans (hEj g)⟩
  choose next hnext using step
  have := (turns T 0).1
  have := S.compactSpace
  obtain ⟨e₀, he₀⟩ := homeo (T.equiv.symm.trans T'.equiv) (T'.continuous_equiv.comp
    (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := T.equiv.toEquiv) T.continuous_equiv))
  have h₀ : ∀ g, T'.ρ 0 (e₀ g) = T.ρ 0 g := fun g => by
    obtain ⟨h, rfl⟩ := T.equiv.surjective g
    rw [he₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, T.ρ_equiv, T'.ρ_equiv]
  let E : ∀ k, {e : T.group k ≃ₜ* T'.group k // ∀ g, T'.ρ k (e g) = T.ρ k g} := fun k =>
    Nat.rec ⟨e₀, h₀⟩ next k
  exact ⟨fun k => (E k).1, fun k => (E k).2, fun k => hnext k (E k), fun h => by
    show e₀ _ = _
    rw [he₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]⟩

end FurtherNotions
