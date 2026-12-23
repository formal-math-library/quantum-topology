import Canon.Braid.Stabilisation
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Braid.Markov

/-!
# Markov equivalence in two versions

The isomorphisms `Bridge.Braid.groupEquiv n` of the two versions of the braid groups, one for each
number `n` of strands, carry the Markov moves of `Braid.MarkovMove` to those of
`Canon.BraidGroup.MarkovMove`, so they preserve and reflect Markov equivalence.

## Main results

* `Published2.Links.Braid.markovMove_iff`: the single moves agree.
* `Published2.Links.Braid.markovEquivalent_iff`: Markov equivalence agrees.
-/

namespace Published2.Links.Braid

/-- The isomorphisms of the two versions of the braid groups for all numbers of strands together,
as a bijection between the braids with any number of strands. -/
def sigmaEquiv : (Σ n, _root_.Braid.BraidGroup n) ≃ Σ n, Canon.BraidGroup n :=
  Equiv.sigmaCongrRight fun n => (Bridge.Braid.groupEquiv n).toEquiv

/-- The isomorphism of the braid groups commutes with the addition of a straight last strand. -/
theorem groupEquiv_inclSucc {n : ℕ} (β : _root_.Braid.BraidGroup n) :
    Bridge.Braid.groupEquiv (n + 1) (_root_.Braid.BraidGroup.inclSucc n β) =
      Canon.BraidGroup.inclusion n.le_succ (Bridge.Braid.groupEquiv n β) := by
  refine DFunLike.congr_fun (_root_.Braid.BraidGroup.hom_ext
    (φ := (Bridge.Braid.groupEquiv (n + 1)).toMonoidHom.comp (_root_.Braid.BraidGroup.inclSucc n))
    (ψ := (Canon.BraidGroup.inclusion n.le_succ).comp (Bridge.Braid.groupEquiv n).toMonoidHom)
    fun i => ?_) β
  simp [_root_.Braid.BraidGroup.inclSucc]

/-- The stabilisation of a braid on at least one strand by the last generator (`positive` is true)
or its inverse (`positive` is false), in the first version of the braid groups. -/
private def stab {n : ℕ} (hn : 0 < n) (β : _root_.Braid.BraidGroup n) (positive : Bool) :
    Σ n, _root_.Braid.BraidGroup n :=
  ⟨n + 1, _root_.Braid.BraidGroup.inclSucc n β *
    cond positive (_root_.Braid.BraidGroup.σ ⟨n - 1, by omega⟩)
      (_root_.Braid.BraidGroup.σ ⟨n - 1, by omega⟩)⁻¹⟩

/-- The bijection carries stabilisations to stabilisations of the same sign. -/
private theorem sigmaEquiv_stab {n : ℕ} (hn : 0 < n) (β : _root_.Braid.BraidGroup n)
    (positive : Bool) :
    sigmaEquiv (stab hn β positive) =
      ⟨n + 1, Canon.BraidGroup.stabilization hn (Bridge.Braid.groupEquiv n β) positive⟩ := by
  refine congrArg (Sigma.mk (n + 1)) ?_
  show Bridge.Braid.groupEquiv (n + 1) (_ * _) = _
  rw [map_mul, groupEquiv_inclSucc, Canon.BraidGroup.stabilization]
  cases positive
  · exact congrArg _ ((map_inv _ _).trans (congrArg _ (Bridge.Braid.groupEquiv_σ _)))
  · exact congrArg _ (Bridge.Braid.groupEquiv_σ _)

/-- The stabilisations of a braid in the first version, with the sign as a parameter. -/
private theorem isStabilisation_iff {n : ℕ} (β : _root_.Braid.BraidGroup n)
    (y : Σ n, _root_.Braid.BraidGroup n) :
    _root_.Braid.IsStabilisation ⟨n, β⟩ y ↔ ∃ (hn : 0 < n) (s : Bool), y = stab hn β s := by
  constructor
  · rintro ⟨i, hi, h⟩
    have e : i = (⟨n - 1, Nat.sub_lt i.pos Nat.one_pos⟩ : Fin n) :=
      Fin.ext (Nat.eq_sub_of_add_eq hi)
    rw [e] at h
    exact ⟨i.pos, h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩⟩
  · rintro ⟨hn, s, h⟩
    refine ⟨(⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n), Nat.sub_add_cancel hn, ?_⟩
    cases s
    · exact Or.inr h
    · exact Or.inl h

/-- **The Markov moves agree.** One Markov move turns a braid into another in the sense of
`Braid.MarkovMove` exactly when one turns the corresponding braids into one another in the sense of
`Canon.BraidGroup.MarkovMove`. -/
theorem markovMove_iff (x y : Σ n, _root_.Braid.BraidGroup n) :
    Canon.BraidGroup.MarkovMove (sigmaEquiv x) (sigmaEquiv y) ↔ _root_.Braid.MarkovMove x y := by
  constructor
  · intro h
    generalize hx : sigmaEquiv x = x', hy : sigmaEquiv y = y' at h
    obtain rfl := (Equiv.eq_symm_apply _).2 hx
    obtain rfl := (Equiv.eq_symm_apply _).2 hy
    cases h with
    | @conjugation n α β =>
      refine Or.inl ⟨(Bridge.Braid.groupEquiv n).symm α, congrArg (Sigma.mk n) ?_⟩
      show (Bridge.Braid.groupEquiv n).symm (α⁻¹ * β * α) = _
      rw [map_mul, map_mul, map_inv]
      rfl
    | @stabilization n hn β s =>
      refine Or.inr (Or.inl ((isStabilisation_iff _ _).2 ⟨hn, s, ?_⟩))
      rw [Equiv.symm_apply_eq, sigmaEquiv_stab]
      exact congrArg (fun γ => (⟨n + 1, Canon.BraidGroup.stabilization hn γ s⟩ :
        Σ n, Canon.BraidGroup n)) ((Bridge.Braid.groupEquiv n).apply_symm_apply β).symm
    | @destabilization n hn β s =>
      refine Or.inr (Or.inr ((isStabilisation_iff _ _).2 ⟨hn, s, ?_⟩))
      rw [Equiv.symm_apply_eq, sigmaEquiv_stab]
      exact congrArg (fun γ => (⟨n + 1, Canon.BraidGroup.stabilization hn γ s⟩ :
        Σ n, Canon.BraidGroup n)) ((Bridge.Braid.groupEquiv n).apply_symm_apply β).symm
  · obtain ⟨n, β⟩ := x
    obtain ⟨m, γ⟩ := y
    rintro (⟨α, h⟩ | h | h)
    · rw [h]
      have e : sigmaEquiv ⟨n, α⁻¹ * β * α⟩ = ⟨n, (Bridge.Braid.groupEquiv n α)⁻¹ *
          Bridge.Braid.groupEquiv n β * Bridge.Braid.groupEquiv n α⟩ :=
        congrArg (Sigma.mk n) (by simp)
      rw [e]
      exact .conjugation _ _
    · obtain ⟨hn, s, h⟩ := (isStabilisation_iff _ _).1 h
      rw [h, sigmaEquiv_stab]
      exact .stabilization hn _ s
    · obtain ⟨hn, s, h⟩ := (isStabilisation_iff _ _).1 h
      rw [h, sigmaEquiv_stab]
      exact .destabilization hn _ s

/-- **Markov equivalence agrees.** Two braids, on possibly different numbers of strands, are Markov
equivalent in the sense of `Braid.MarkovEquiv` exactly when the braids that the isomorphisms of the
two versions of the braid groups assign to them are Markov equivalent in the sense of
`Canon.BraidGroup.MarkovEquivalent`. -/
theorem markovEquivalent_iff {m n : ℕ} (β : _root_.Braid.BraidGroup m)
    (γ : _root_.Braid.BraidGroup n) :
    Canon.BraidGroup.MarkovEquivalent (Bridge.Braid.groupEquiv m β) (Bridge.Braid.groupEquiv n γ) ↔
      _root_.Braid.MarkovEquiv ⟨m, β⟩ ⟨n, γ⟩ := by
  constructor
  · intro h
    have key : ∀ x y, Relation.EqvGen Canon.BraidGroup.MarkovMove x y →
        _root_.Braid.MarkovEquiv (sigmaEquiv.symm x) (sigmaEquiv.symm y) := fun x y h => by
      induction h with
      | rel x y h =>
        refine .rel _ _ ((markovMove_iff _ _).1 ?_)
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
    have h' := key _ _ h
    rwa [show (⟨m, Bridge.Braid.groupEquiv m β⟩ : Σ n, Canon.BraidGroup n) = sigmaEquiv ⟨m, β⟩ from
      rfl, show (⟨n, Bridge.Braid.groupEquiv n γ⟩ : Σ n, Canon.BraidGroup n) = sigmaEquiv ⟨n, γ⟩ from
      rfl, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  · intro h
    have key : ∀ x y, _root_.Braid.MarkovEquiv x y →
        Relation.EqvGen Canon.BraidGroup.MarkovMove (sigmaEquiv x) (sigmaEquiv y) := fun x y h => by
      induction h with
      | rel x y h => exact .rel _ _ ((markovMove_iff _ _).2 h)
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
    exact key _ _ h

end Published2.Links.Braid
