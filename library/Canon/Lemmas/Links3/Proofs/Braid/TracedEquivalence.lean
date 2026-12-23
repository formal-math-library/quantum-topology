import Canon.Braid.Stabilisation
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Traced.Congruence

/-!
# Equivalence of traced braids without open strands

A traced braid with `p` open strands is a braid whose other strands are closed up.  When no strand
is open it is a closed braid, and its equivalence is Markov equivalence.

## Main definitions

* `Published3.Links.TracedEquivalence.sigmaEquiv`: braids with any number of strands in the two
  presentations.

## Main results

* `Published3.Links.TracedEquivalence.equiv_zero_iff_markovEquiv`
-/

open Canon Canon.TracedBraid

namespace Published3.Links.TracedEquivalence

variable {n : ℕ}

/-- Braids with any number of strands in the two presentations. -/
def sigmaEquiv : (Σ n, Braid.BraidGroup n) ≃ Σ n, Canon.BraidGroup n :=
  Equiv.sigmaCongrRight fun n => (Bridge.Braid.groupEquiv n).toEquiv

/-- Adding a straight strand on the right is the same in the two presentations. -/
theorem groupEquiv_inclSucc (β : Braid.BraidGroup n) :
    Bridge.Braid.groupEquiv (n + 1) (Braid.BraidGroup.inclSucc n β) =
      widen (Bridge.Braid.groupEquiv n β) := by
  refine DFunLike.congr_fun (Braid.BraidGroup.hom_ext
    (φ := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp (Braid.BraidGroup.inclSucc n))
    (ψ := widen.comp (Bridge.Braid.groupEquiv n).toMonoidHom) fun i => ?_) β
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Bridge.Braid.groupEquiv_σ, widen,
    BraidGroup.inclusion_σ, Braid.BraidGroup.inclSucc, Braid.BraidGroup.lift_σ]

/-- When no strand is open, conjugate braids are equivalent. -/
theorem equiv_zero_conj (α β : Canon.BraidGroup n) :
    TracedBraid.Equiv 0 ⟨n, β⟩ ⟨n, α⁻¹ * β * α⟩ := by
  induction α using induction_gen generalizing β with
  | one => exact .mk_congr (by simp)
  | gen_mul i α hi ih =>
    refine (equiv_conj' i (Nat.zero_le i) β).symm.trans ((ih _).trans (.mk_congr ?_))
    group
  | inv_gen_mul i α hi ih =>
    refine (equiv_conj i (Nat.zero_le i) β).symm.trans ((ih _).trans (.mk_congr ?_))
    group

/-- A Markov move is an equivalence of traced braids without open strands. -/
theorem equiv_zero_of_markovMove {x y : Σ n, Braid.BraidGroup n} (h : Braid.MarkovMove x y) :
    TracedBraid.Equiv 0 (sigmaEquiv x) (sigmaEquiv y) := by
  have stab : ∀ {x y}, Braid.IsStabilisation x y →
      TracedBraid.Equiv 0 (sigmaEquiv x) (sigmaEquiv y) := by
    rintro ⟨n, β⟩ y ⟨i, hi, hy⟩
    dsimp only at i hi hy
    have hg : gen (n + 1) (n - 1) = Canon.BraidGroup.σ (n := n + 1) i :=
      (gen_of_lt (by omega)).trans (congrArg _ (Fin.ext (by simp; omega)))
    have key : ∀ o, TracedBraid.Equiv 0 ⟨n, Bridge.Braid.groupEquiv n β⟩
        ⟨n + 1, widen (Bridge.Braid.groupEquiv n β) * letter (n + 1) (n - 1) o⟩ := fun o => by
      simpa using (equiv_stab (Nat.zero_le n) (by omega) (Bridge.Braid.groupEquiv n β) 1 o).symm
    rcases hy with rfl | rfl
    · refine (key true).trans (.mk_congr ?_)
      show _ = Bridge.Braid.groupEquiv (n + 1) _
      rw [map_mul, groupEquiv_inclSucc, Bridge.Braid.groupEquiv_σ, ← hg]
      rfl
    · refine (key false).trans (.mk_congr ?_)
      show _ = Bridge.Braid.groupEquiv (n + 1) _
      rw [map_mul, map_inv, groupEquiv_inclSucc, Bridge.Braid.groupEquiv_σ, ← hg]
      rfl
  rcases h with ⟨α, rfl⟩ | h | h
  · refine (equiv_zero_conj (Bridge.Braid.groupEquiv x.1 α) _).trans (.mk_congr ?_)
    show _ = Bridge.Braid.groupEquiv x.1 _
    rw [map_mul, map_mul, map_inv]
    rfl
  · exact stab h
  · exact (stab h).symm

/-- The Markov moves of the two presentations correspond. -/
theorem markovMove_symm {x y : Σ n, Canon.BraidGroup n} (h : Canon.BraidGroup.MarkovMove x y) :
    Braid.MarkovMove (sigmaEquiv.symm x) (sigmaEquiv.symm y) := by
  have stab : ∀ {n : ℕ} (hn : 0 < n) (β : Canon.BraidGroup n) (positive : Bool),
      Braid.IsStabilisation (sigmaEquiv.symm ⟨n, β⟩)
        (sigmaEquiv.symm ⟨n + 1, Canon.BraidGroup.stabilization hn β positive⟩) := by
    intro n hn β positive
    have hw : (Bridge.Braid.groupEquiv (n + 1)).symm (Canon.BraidGroup.inclusion n.le_succ β) =
        Braid.BraidGroup.inclSucc n ((Bridge.Braid.groupEquiv n).symm β) := by
      rw [MulEquiv.symm_apply_eq, groupEquiv_inclSucc, MulEquiv.apply_symm_apply]
      rfl
    refine ⟨⟨n - 1, by show n - 1 < n; omega⟩, by show n - 1 + 1 = n; omega, ?_⟩
    cases positive
    · refine Or.inr (Sigma.ext rfl (heq_of_eq ?_))
      show (Bridge.Braid.groupEquiv (n + 1)).symm (Canon.BraidGroup.inclusion n.le_succ β *
        (Canon.BraidGroup.σ _)⁻¹) = _
      rw [map_mul, map_inv, hw, Bridge.Braid.groupEquiv_symm_σ]
      rfl
    · refine Or.inl (Sigma.ext rfl (heq_of_eq ?_))
      show (Bridge.Braid.groupEquiv (n + 1)).symm (Canon.BraidGroup.inclusion n.le_succ β *
        Canon.BraidGroup.σ _) = _
      rw [map_mul, hw, Bridge.Braid.groupEquiv_symm_σ]
      rfl
  cases h with
  | @conjugation n α β =>
    refine Or.inl ⟨(Bridge.Braid.groupEquiv n).symm α, Sigma.ext rfl (heq_of_eq ?_)⟩
    show (Bridge.Braid.groupEquiv n).symm (α⁻¹ * β * α) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  | stabilization hn β positive => exact Or.inr (Or.inl (stab hn β positive))
  | destabilization hn β positive => exact Or.inr (Or.inr (stab hn β positive))

/-- **Closed braids.** Traced braids without open strands are equivalent exactly when they are
Markov equivalent. -/
theorem equiv_zero_iff_markovEquiv (x y : Σ n, Braid.BraidGroup n) :
    TracedBraid.Equiv 0 (sigmaEquiv x) (sigmaEquiv y) ↔ Braid.MarkovEquiv x y := by
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen Canon.BraidGroup.MarkovMove a b →
        Braid.MarkovEquiv (sigmaEquiv.symm a) (sigmaEquiv.symm b) := fun a b h => by
      induction h with
      | rel a b h => exact .rel _ _ (markovMove_symm h)
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using key _ _ h.markov
  · intro h
    induction h with
    | rel x y h => exact equiv_zero_of_markovMove h
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'

end Published3.Links.TracedEquivalence
