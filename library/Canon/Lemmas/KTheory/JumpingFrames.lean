/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ProjectiveSections
import Mathlib.Topology.Connected.Clopen

/-!
# Frames that jump

A change of frames of the trivial twisting that is the identity off a set and conjugation by a
unitary operator on it respects all actions.  On a connected space it is not continuous, and some
section is no section in the changed frames.
-/

noncomputable section

namespace KTheory

variable {G X H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- Over a connected compact space with an invariant subset there is a change of frames of the
trivial twisting that respects the group and the unitary operators, but in which some section is
none. -/
theorem exists_jumpingFrames [PreconnectedSpace X] [CompactSpace X] {S : Set X} (h₀ : S.Nonempty)
    (h₁ : S ≠ Set.univ) (hS : ∀ (g : G) x, g • x ∈ S ↔ x ∈ S) {w : unitary (H →L[ℂ] H)}
    (hw : ¬ ∃ z : ℂ, (w : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) :
    ∃ J : (trivialProjectiveRep G H).Frames X → (trivialProjectiveRep G H).Frames X,
      (∀ q, (trivialTwisting G X H).proj (J q) = (trivialTwisting G X H).proj q) ∧
      (∀ (g : G) q, J (g • q) = g • J q) ∧
      (∀ q v, J ((trivialTwisting G X H).act q v) = (trivialTwisting G X H).act (J q) v) ∧
      ∃ b : (trivialTwisting G X H).sectionAlgebra, ∀ c : (trivialTwisting G X H).sectionAlgebra,
        ∃ q, c.1 (J q) ≠ b.1 q := by
  classical
  obtain ⟨T, hT, hTw⟩ : ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ T * w ≠ w * T := by
    by_contra! h
    exact hw (exists_eq_smul_one_of_forall_mul_comm _ h)
  have e₁ : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  have e₂ : star (w : H →L[ℂ] H) * w = 1 := Unitary.star_mul_self_of_mem w.2
  have hne : T ≠ w * T * star (w : H →L[ℂ] H) := fun h => hTw (by
    conv_lhs => rw [h]
    rw [mul_assoc, e₂, mul_one])
  refine ⟨fun q => (q.1, if q.1 ∈ S then q.2.conj w else q.2), fun _ => rfl, fun g q => ?_,
    fun q v => ?_, ⟨_, (trivialProjectiveRep G H).function_mem_sectionAlgebra _ (f₀ := fun _ => T)
      continuous_const (fun _ => hT) fun _ _ =>
        ⟨Set.univ, isCompact_univ, fun x hx => (hx trivial).elim⟩⟩, fun c => ?_⟩
  · have h : ∀ ψ : Frame H, ψ.conj ((trivialProjectiveRep G H).1 g) = ψ :=
      (trivialProjectiveRep G H).conj_one
    change (g • q.1, if g • q.1 ∈ S then (q.2.conj _).conj w else q.2.conj _) =
      (g • q.1, Frame.conj _ _)
    simp only [h, hS]
  · change (q.1, if q.1 ∈ S then (q.2.act v).conj w else q.2.act v) =
      (q.1, (if q.1 ∈ S then q.2.conj w else q.2).act v)
    split_ifs <;> rfl
  · by_contra! h
    have hc : Continuous fun x : X => c.1 (x, Frame.one) :=
      c.2.1.comp (continuous_id.prodMk continuous_const)
    have h₂ : ∀ x ∉ S, c.1 (x, Frame.one) = T := fun x hx => by
      have := h (x, Frame.one)
      rwa [if_neg hx] at this
    have h₃ : ∀ x ∈ S, c.1 (x, Frame.one) = w * T * star (w : H →L[ℂ] H) := fun x hx => by
      have h' := h (x, Frame.one.conj (star w))
      have e : (Frame.one.conj (star w)).conj w = (Frame.one : Frame H) :=
        Subtype.ext (funext fun A => by
          simp only [Frame.conj_apply, Frame.one_apply, Unitary.coe_star, star_star]
          calc (w : H →L[ℂ] H) * (star (w : H →L[ℂ] H) * A * w) * star (w : H →L[ℂ] H)
              = w * star (w : H →L[ℂ] H) * A * (w * star (w : H →L[ℂ] H)) := by
                simp only [mul_assoc]
            _ = A := by rw [e₁, one_mul, mul_one])
      rw [if_pos hx, e] at h'
      exact h'.trans (by simp [Frame.conj_apply, Frame.one_apply])
    have hS' : IsClopen S := by
      constructor
      · have : S = (fun x : X => c.1 (x, Frame.one)) ⁻¹' {w * T * star (w : H →L[ℂ] H)} :=
          Set.ext fun x => ⟨h₃ x, fun hx => by_contra fun hx' => hne ((h₂ x hx').symm.trans hx)⟩
        rw [this]
        exact isClosed_singleton.preimage hc
      · have : Sᶜ = (fun x : X => c.1 (x, Frame.one)) ⁻¹' {T} :=
          Set.ext fun x => ⟨h₂ x, fun hx hx' => hne (hx.symm.trans (h₃ x hx'))⟩
        rw [← isClosed_compl_iff, this]
        exact isClosed_singleton.preimage hc
    exact h₁ (hS'.eq_univ h₀)

end KTheory

end
