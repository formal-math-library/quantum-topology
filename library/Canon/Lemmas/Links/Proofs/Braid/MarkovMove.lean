import Canon.Lemmas.BraidGroup.Markov
import Canon.Lemmas.Links.Proofs.Braid.Words
import Canon.Other.Proofs.Braid.Markov

/-!
# Markov moves in two presentations of the braid group

Markov moves are defined in the library as `BraidGroup.MarkovMove`, for the braid group of the
Coxeter matrix of type `A`, and as `Canon.BraidGroup.MarkovMove`, for the braid group of Artin's
presentation. The isomorphisms `Published.Links.Braid.coxeterEquiv`, which keep the generators,
give a bijection between the braids of the two kinds with any number of strands. It carries the
Markov moves of one kind onto those of the other.

## Main definitions

* `Published.Links.Braid.sigmaEquiv`: the bijection between the braids with any number of strands.

## Main results

* `Published.Links.Braid.markovMove_iff`: the Markov moves correspond.
-/

namespace Published.Links.Braid

/-- The braids `BraidGroup n` with any number `n` of strands are in bijection with the braids
`Canon.BraidGroup n`, by the isomorphisms `coxeterEquiv` that keep the generators. -/
def sigmaEquiv : (Σ n, _root_.BraidGroup n) ≃ Σ n, Canon.BraidGroup n :=
  Equiv.sigmaCongrRight fun n => (coxeterEquiv n).toEquiv

/-- The bijection `sigmaEquiv` keeps the number of strands and is `coxeterEquiv` for each
number of strands. -/
@[simp]
theorem sigmaEquiv_mk {n : ℕ} (β : _root_.BraidGroup n) :
    sigmaEquiv ⟨n, β⟩ = ⟨n, coxeterEquiv n β⟩ := rfl

/-- The isomorphisms `coxeterEquiv` match the two ways to add a straight strand on the right. -/
theorem coxeterEquiv_addStrand {n : ℕ} (β : _root_.BraidGroup (n + 1)) :
    coxeterEquiv (n + 2) (_root_.BraidGroup.addStrand n β) =
      Canon.BraidGroup.inclusion (n + 1).le_succ (coxeterEquiv (n + 1) β) :=
  DFunLike.congr_fun (PresentedGroup.ext
    (φ := (coxeterEquiv (n + 2)).toMonoidHom.comp (_root_.BraidGroup.addStrand n))
    (ψ := (Canon.BraidGroup.inclusion (n + 1).le_succ).comp (coxeterEquiv (n + 1)).toMonoidHom)
    fun i => by
      change coxeterEquiv (n + 2) (_root_.BraidGroup.addStrand n (_root_.BraidGroup.sigma i)) =
        Canon.BraidGroup.inclusion (n + 1).le_succ
          (coxeterEquiv (n + 1) (_root_.BraidGroup.sigma i))
      rw [_root_.BraidGroup.addStrand_sigma, coxeterEquiv_sigma, coxeterEquiv_sigma,
        Canon.BraidGroup.inclusion_σ]
      rfl) β

/-- The isomorphisms `coxeterEquiv` match the two stabilisations of a braid: that with the exponent
`1` is the positive one, and that with the exponent `-1` is the other. -/
theorem coxeterEquiv_stabilization {n : ℕ} (β : _root_.BraidGroup (n + 1)) (ε : ℤˣ) :
    coxeterEquiv (n + 2) (_root_.BraidGroup.addStrand n β *
        _root_.BraidGroup.sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)) =
      Canon.BraidGroup.stabilization n.succ_pos (coxeterEquiv (n + 1) β) (decide (ε = 1)) := by
  rw [map_mul, coxeterEquiv_addStrand, map_zpow, coxeterEquiv_sigma]
  obtain rfl | rfl := Int.units_eq_one_or ε
  · simp [Canon.BraidGroup.stabilization, Fin.last]
  · simp [Canon.BraidGroup.stabilization, Fin.last]

/-- The Markov moves `BraidGroup.MarkovMove` are the Markov moves `Canon.BraidGroup.MarkovMove`:
the bijection `sigmaEquiv` between the braids of the two kinds, which keeps the generators and the
number of strands, carries one relation onto the other. -/
theorem markovMove_iff {x y : Σ n, _root_.BraidGroup n} :
    Canon.BraidGroup.MarkovMove (sigmaEquiv x) (sigmaEquiv y) ↔
      _root_.BraidGroup.MarkovMove x y := by
  constructor
  · have stab {n : ℕ} (hn : 0 < n) (β : Canon.BraidGroup n) (s : Bool) :
        _root_.BraidGroup.MarkovMove (sigmaEquiv.symm ⟨n, β⟩)
          (sigmaEquiv.symm ⟨n + 1, Canon.BraidGroup.stabilization hn β s⟩) := by
      obtain _ | n := n
      · exact absurd hn (lt_irrefl 0)
      have h := _root_.BraidGroup.MarkovMove.stab ((coxeterEquiv (n + 1)).symm β)
        (if s then 1 else -1)
      have e := coxeterEquiv_stabilization ((coxeterEquiv (n + 1)).symm β) (if s then 1 else -1)
      rw [← MulEquiv.eq_symm_apply, MulEquiv.apply_symm_apply,
        show decide ((if s then 1 else -1 : ℤˣ) = 1) = s by cases s <;> decide] at e
      rwa [e] at h
    intro h
    rw [← sigmaEquiv.symm_apply_apply x, ← sigmaEquiv.symm_apply_apply y]
    generalize sigmaEquiv x = u, sigmaEquiv y = v at h
    cases h with
    | @conjugation n α β =>
      have h := _root_.BraidGroup.MarkovMove.conj ((coxeterEquiv n).symm α)⁻¹
        ((coxeterEquiv n).symm β)
      rwa [inv_inv, ← map_inv, ← map_mul, ← map_mul] at h
    | stabilization hn β s => exact stab hn β s
    | destabilization hn β s => exact (stab hn β s).symm
  · intro h
    cases h with
    | @conj n a b =>
      simpa using Canon.BraidGroup.MarkovMove.conjugation (coxeterEquiv n a)⁻¹ (coxeterEquiv n b)
    | @stab n b ε =>
      rw [sigmaEquiv_mk, sigmaEquiv_mk, coxeterEquiv_stabilization]
      exact .stabilization n.succ_pos _ _
    | @destab n b ε =>
      rw [sigmaEquiv_mk, sigmaEquiv_mk, coxeterEquiv_stabilization]
      exact .destabilization n.succ_pos _ _

end Published.Links.Braid
