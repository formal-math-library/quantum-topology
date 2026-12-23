/-
The vector representation of quantum `sl₃` of the proofs is the official defining representation.
-/
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Lemmas.QuantumInvariant.Sl3Module
import Canon.QuantumGroup.QuantumDModule.SlN

/-!
# The vector representation of quantum `sl₃`

`QuantumInvariant.vectorRep` is the three-dimensional representation of the quantum group of type
`A₂` whose group-like generators are indexed by the root lattice.  The official defining
representation `QuantumGroup.SlN.definingRep` is one of the quantum group of `sl_N` in its simply
connected form, with a group-like generator for every weight.  The first quantum group is a
subalgebra of the second for `N = 3`, and the first representation is the restriction of the second.

## Main results

* `Published2.Links.SlThree.inclusion`: the inclusion of the quantum groups.
* `Published2.Links.SlThree.definingRep_inclusion`: the restriction of the defining representation.
-/

open QuantumGroup CartanDatum

noncomputable section

namespace Published2.Links.SlThree

section Parameter

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {q q' : kˣ}

/-- The quantum groups at two equal parameters are the same algebra. -/
def paramEquiv (h : q = q') : Uq k q R ≃ₐ[k] Uq k q' R :=
  h ▸ AlgEquiv.refl

/-- The generators `E_i`, `F_i` and `K_μ` do not change if the parameter is written in another
way. -/
theorem paramEquiv_generators (h : q = q') :
    (∀ i, paramEquiv R h (Uq.E k q R i) = Uq.E k q' R i) ∧
      (∀ i, paramEquiv R h (Uq.F k q R i) = Uq.F k q' R i) ∧
        ∀ μ, paramEquiv R h (Uq.K k q R μ) = Uq.K k q' R μ := by
  subst h
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Parameter

variable {K : Type*} [Field K] (s : Kˣ)

/-- The determinant of the Cartan matrix of type `A₂` is `3`, so both quantum groups have the
parameter `s ^ 3`. -/
theorem param_eq : s ^ (typeA 2).index = s ^ (2 + 1) := by
  rw [QuantumInvariant.index_typeA_two]
  rfl

/-- The quantum group of type `A₂` with group-like generators `K_μ` for the elements `μ` of the root
lattice is a subalgebra of the quantum group of `sl₃` in its simply connected form. -/
def inclusion : Uq K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) →ₐ[K]
    SlN.Algebra 2 (s ^ (2 + 1)) :=
  (Uq.ofRootLattice (s ^ (2 + 1)) (typeA 2).weightDatum).comp
    (paramEquiv _ (param_eq s)).toAlgHom

/-- The inclusion is injective. -/
theorem inclusion_injective : Function.Injective (inclusion s) := by
  have h : Function.Injective (Uq.ofRootLattice (k := K) (s ^ (2 + 1)) (typeA 2).weightDatum) :=
    Uq.ofRootLattice_injective (Uq.rootSum_weightLattice_injective_of_det_ne_zero _ (by decide))
  exact h.comp (paramEquiv (k := K) (RootDatum.rootLattice (typeA 2)) (param_eq s)).injective

/-- The inclusion sends `E_i` to `E_i`, `F_i` to `F_i` and `K_i` to the group-like generator of the
simple root `α_i`. -/
theorem inclusion_generators (i : Fin 2) :
    inclusion s (Uq.E K _ _ i) = simplyConnectedQuantumGroup.E _ K _ i ∧
      inclusion s (Uq.F K _ _ i) = simplyConnectedQuantumGroup.F _ K _ i ∧
        inclusion s (Uq.K K _ _ (Finsupp.single i 1)) =
          simplyConnectedQuantumGroup.K _ K _ fun j => (typeA 2).cartan j i := by
  have h := paramEquiv_generators (k := K) (RootDatum.rootLattice (typeA 2)) (param_eq s)
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg _ (h.1 i)).trans (Uq.ofRootLattice_E _ _ i)
  · exact (congrArg _ (h.2.1 i)).trans (Uq.ofRootLattice_F _ _ i)
  · exact (congrArg _ (h.2.2 _)).trans (Uq.ofRootLattice_K_single _ K _ i)

/-- For `s ^ 6 ≠ 1` the parameter `t = s ^ 3` has `t ^ 2 ≠ 1`. -/
theorem param_sq_ne_one {s : Kˣ} (hs : (s : K) ^ 6 ≠ 1) : (s ^ (2 + 1)) ^ 2 ≠ 1 := fun h =>
  hs (by rw [← Units.val_pow_eq_pow_val, ← Units.val_one, ← h, ← pow_mul])

/-- **The vector representation of quantum `sl₃` of the proofs is the restriction of the official
defining representation** to the quantum group with torus the root lattice. -/
theorem definingRep_inclusion (hs : (s : K) ^ 6 ≠ 1)
    (u : Uq K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2))) (x : Fin 3 → K) :
    (SlN.definingRep 2 s (param_sq_ne_one hs)).ρ (inclusion s u) x =
      (QuantumInvariant.vectorRep s hs u).mulVec x := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have h : (SlN.definingHom 2 s (param_sq_ne_one hs)).comp (inclusion s) =
      QuantumInvariant.vectorRep s hs := by
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
    all_goals
      rw [AlgHom.comp_apply]
      unfold SlN.definingHom TypeAVector.rep
    · rw [(inclusion_generators s i).1, QuantumInvariant.vectorRep_E, simplyConnectedQuantumGroup.E,
        Uq.lift_E]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [TypeAVector.E, Sl3Vector.E]
    · rw [(inclusion_generators s i).2.1, QuantumInvariant.vectorRep_F,
        simplyConnectedQuantumGroup.F, Uq.lift_F]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [TypeAVector.F, Sl3Vector.F]
    · rw [(inclusion_generators s i).2.2, QuantumInvariant.vectorRep_K_single,
        simplyConnectedQuantumGroup.K, Uq.lift_K, QuantumInvariant.index_typeA_two]
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [TypeAVector.torus, Sl3Vector.K, TypeAVector.weightExp, Fin.sum_univ_two, hc]
  rw [← h]
  rfl

end Published2.Links.SlThree

end
