/-
Kuperberg's contraction and value of a crossing code.
-/
import Canon.Bridge.Proofs.Kuperberg.CodeValue
import Canon.Lemmas.Kuperberg.Duality
import Canon.Published3.Kuperberg.KuperbergValue

/-!
# Kuperberg's contraction and value

The proofs contract the regular traces of a Hopf algebra and of its dual along lists of crossings
and boolean signs.  For the lists and signs of an official crossing code this is the official
contraction, in every basis, and the quotients by the powers of the dimension agree for a diagram
with as many circles of each kind as its genus.

## Main results

* `Published3.Links.KuperbergContraction.kuperbergContraction_eq`
* `Published3.Links.KuperbergContraction.kuperbergValue_eq`
-/

open Module

namespace Published3.Links.KuperbergContraction

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] {g n : ℕ}

/-- The trace of the left multiplication in the dual algebra is the value at one element. -/
theorem dualLeftTrace_eq :
    dualLeftTrace k H = Canon.InvolutoryHopf.characterIntegral k H := by
  refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  refine (Module.apply_evalEquiv_symm_apply k H φ _).trans ?_
  exact Canon.InvolutoryHopf.regularTrace_dualHopf (Canon.DualHopf.toDual.symm φ)

/-- **Kuperberg's contraction.**  The contraction of the proofs, in any basis of the Hopf algebra,
is the official one for the lists and signs of a crossing code. -/
theorem kuperbergContraction_eq {ι : Type*} [Fintype ι] (b : Basis ι k H)
    (C : CrossingCode g g (Fin n)) :
    Canon.kuperbergContraction k H b C.upper C.lower (fun p => decide (C.sign p = 1)) =
      C.kuperbergContraction k H := by
  classical
  have hl : ∀ x, (List.ofFn C.lower).flatten.count x = 1 := fun x => by
    obtain ⟨i, hi⟩ := C.exists_lower x
    exact List.count_eq_one_of_mem C.nodup_lower
      (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩)
  have hu : ∀ x, (List.ofFn C.upper).flatten.count x = 1 := fun x => by
    obtain ⟨i, hi⟩ := C.exists_upper x
    exact List.count_eq_one_of_mem C.nodup_upper
      (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩)
  rw [CrossingCode.kuperbergContraction, dualLeftTrace_eq,
    Kuperberg.codeValue_eq_of_basis (finBasis k H) b _ _ _ _ _ hl hu]
  exact (Kuperberg.codeValue_eq_circleContraction b C.lower C.upper C.sign).symm

/-- **Kuperberg's value.**  The value of the proofs for the lists and signs of a crossing code with
`g` circles of each kind is the official one on a surface of genus `g`. -/
theorem kuperbergValue_eq (C : CrossingCode g g (Fin n)) :
    Canon.kuperbergValue k H C.upper C.lower (fun p => decide (C.sign p = 1)) =
      C.kuperbergValue k H g := by
  rw [Canon.kuperbergValue, kuperbergContraction_eq, CrossingCode.kuperbergValue, sub_self,
    zero_sub, zpow_neg, zpow_natCast]

end Published3.Links.KuperbergContraction
