/-
Modules over quantum affine algebras as actions by currents.
-/
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumAffine.Injective
import Canon.Published2.QuantumLoop.LWeight

/-!
# Modules over a quantum affine algebra as actions by currents

A module over a quantum affine algebra on which `c^{1/2}` is the identity is an action by currents
in the proofs. Under this change of language the notions of the proofs about actions are the
official ones about modules.

## Main statements

* `Published2.Links.QuantumLoop.lSpace_eq_lWeightSpace`: the ℓ-weight spaces.
* `Published2.Links.QuantumLoop.singularVectors_eq`: the singular vectors.
* `Published2.Links.QuantumLoop.isStable_iff`: stable subspaces and submodules.
* `Published2.Links.QuantumLoop.restrict_eq`: the action on a submodule.
* `Published2.Links.QuantumLoop.prod_eq`: the action on a product of two modules.
-/

open Module QuantumAffine QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumLoop

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
  (hc : ∀ v : V, cHalf C q 1 • v = v) (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0)

/-- The eigenvalues of the Cartan modes, indexed as in the proofs, as an official family. -/
def officialEigenvalue (p : CartanIndex I → ℂ) (s : ℤˣ) (i : I) (n : ℕ) : ℂ :=
  p (if s = 1 then .inl (i, n) else .inr (i, n))

/-- An official ℓ-weight space lies in the joint generalised eigenspace of the proofs. -/
theorem lWeightSpace_le_lSpace (p : CartanIndex I → ℂ) :
    Published2.QuantumLoop.lWeightSpace C q V (officialEigenvalue p) ≤
      (loopAction C q V hc hq).lSpace p := by
  refine iSup_le fun k => le_iInf ?_
  rintro (⟨i, n⟩ | ⟨i, n⟩)
  · refine iInf_le_of_le (1 : ℤˣ) (iInf_le_of_le i (iInf_le_of_le n ?_))
    exact (End.genEigenspace _ _).monotone le_top
  · refine iInf_le_of_le (-1 : ℤˣ) (iInf_le_of_le i (iInf_le_of_le n ?_))
    exact (End.genEigenspace _ _).monotone le_top

/-- In finite dimension the joint generalised eigenspaces of the proofs are the official ℓ-weight
spaces. -/
theorem lSpace_eq_lWeightSpace [FiniteDimensional ℂ V] (p : CartanIndex I → ℂ) :
    (loopAction C q V hc hq).lSpace p =
      Published2.QuantumLoop.lWeightSpace C q V (officialEigenvalue p) := by
  refine le_antisymm ?_ (lWeightSpace_le_lSpace hc hq p)
  refine le_iSup_of_le (finrank ℂ V) (le_iInf fun s => le_iInf fun i => le_iInf fun n => ?_)
  refine le_trans (b := (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))).maxGenEigenspace
    (officialEigenvalue p s i n)) ?_ (End.genEigenspace_le_genEigenspace_finrank _ _ ⊤)
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact iInf_le_of_le (.inl (i, n)) le_rfl
  · exact iInf_le_of_le (.inr (i, n)) le_rfl

/-- The vectors that all raising currents kill are the official singular vectors. -/
theorem singularVectors_eq : (loopAction C q V hc hq).singularVectors =
    Published2.QuantumLoop.singularVectors C q V :=
  iInf_prod

/-- A subspace is stable under the action by currents exactly if it is a submodule. -/
theorem isStable_iff (N : Submodule ℂ V) : (loopAction C q V hc hq).IsStable N ↔
    ∃ N' : Submodule (QuantumAffine C q) V, N'.restrictScalars ℂ = N := by
  constructor
  · intro h
    exact ⟨{ N with smul_mem' := fun a v hv => smul_mem_of_isStable hc hq h a v hv }, rfl⟩
  · rintro ⟨N, rfl⟩
    refine ⟨fun i n v hv => N.smul_mem _ hv, fun i n v hv => N.smul_mem _ hv, ?_⟩
    rintro (⟨i, n⟩ | ⟨i, n⟩) v hv
    · exact N.smul_mem _ hv
    · exact N.smul_mem _ hv

/-- Two actions with the same operators are equal. -/
theorem loopAction_ext {K J U : Type*} [Field K] [AddCommGroup U] [Module K U] {D : J → J → ℤ}
    {d : J → ℕ} {r : Kˣ} {A B : LoopAction D d r U} (h : A.xPlus = B.xPlus)
    (h' : A.xMinus = B.xMinus) (h'' : A.cartan = B.cartan) : A = B := by
  cases A
  cases B
  cases h
  cases h'
  cases h''
  rfl

/-- The action by currents on a submodule is the restriction of that on the module. -/
theorem restrict_eq (N : Submodule (QuantumAffine C q) V) :
    LoopAction.restrict ((isStable_iff hc hq _).2 ⟨N, rfl⟩) =
      loopAction C q N (fun v => Subtype.ext (hc v)) hq :=
  loopAction_ext rfl rfl (funext fun x => by rcases x <;> rfl)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W] (hc' : ∀ w : W, cHalf C q 1 • w = w)

/-- The action by currents on a product of two modules is that of the proofs. -/
theorem prod_eq : (loopAction C q V hc hq).prod (loopAction C q W hc' hq)
    (isFull_loopAction hc hq) (isFull_loopAction hc' hq) =
      loopAction C q (V × W) (fun v => Prod.ext (hc v.1) (hc' v.2)) hq :=
  loopAction_ext rfl rfl (funext fun x => by rcases x <;> rfl)

end Published2.Links.QuantumLoop
