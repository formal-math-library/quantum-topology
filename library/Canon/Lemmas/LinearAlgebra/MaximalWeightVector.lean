/-
Vectors of maximal weight for families of operators on a finite-dimensional space.
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.Filter.Finite

/-!
# Vectors of maximal weight

A finite-dimensional vector space over an algebraically closed field that is the sum of joint
eigenspaces of some operators, indexed by weights, contains a common eigenvector of any commuting
family preserving these spaces that is killed by every operator raising the weight.

## Main statements

* `LinearMap.exists_mem_ne_zero_forall_apply_eq_smul`: commuting operators preserving a nonzero
  subspace have a common eigenvector in it.
* `LinearMap.finite_setOf_iInf_eigenspace_ne_bot`: only finitely many weights occur.
* `LinearMap.exists_maximal_weight_vector`: the common eigenvector of maximal weight.
-/

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Pairwise commuting operators that preserve a nonzero subspace of a finite-dimensional space
over an algebraically closed field have a common eigenvector in it. -/
theorem exists_mem_ne_zero_forall_apply_eq_smul [IsAlgClosed K] {κ : Type*}
    (H : κ → Module.End K V) (W : Submodule K V) (hW : W ≠ ⊥)
    (hcomm : ∀ a b, ∀ v ∈ W, H a (H b v) = H b (H a v)) (hmaps : ∀ a, ∀ v ∈ W, H a v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ a, ∃ c : K, H a v = c • v := by
  by_cases hsc : ∀ a, ∃ c : K, ∀ v ∈ W, H a v = c • v
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, hv0, fun a => (hsc a).imp fun c hc => hc v hv⟩
  · push Not at hsc
    obtain ⟨a, ha⟩ := hsc
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((H a).restrict (hmaps a))
    obtain ⟨u, hu, hu0⟩ := hc.exists_hasEigenvector
    have hua : H a u = c • (u : V) := by
      simpa using congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hu)
    let W' : Submodule K V := W ⊓ (H a).eigenspace c
    have hW' : W' ≠ ⊥ := fun h => by
      have hmem : (u : V) ∈ W' := ⟨u.2, Module.End.mem_eigenspace_iff.2 hua⟩
      rw [h] at hmem
      exact hu0 (Subtype.ext (by simpa using hmem))
    have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h => by
      obtain ⟨v, hv, hvne⟩ := ha c
      rw [← h] at hv
      exact hvne (Module.End.mem_eigenspace_iff.1 hv.2)
    have hdec : Module.finrank K W' < Module.finrank K W := Submodule.finrank_lt_finrank_of_lt hlt
    have hmaps' : ∀ b, ∀ v ∈ W', H b v ∈ W' := fun b v hv => by
      refine ⟨hmaps b v hv.1, Module.End.mem_eigenspace_iff.2 ?_⟩
      rw [hcomm a b v hv.1, Module.End.mem_eigenspace_iff.1 hv.2, map_smul]
    obtain ⟨v, hv, h⟩ := exists_mem_ne_zero_forall_apply_eq_smul H W' hW'
      (fun b b' v hv => hcomm b b' v hv.1) hmaps'
    exact ⟨v, hv.1, h⟩
  termination_by Module.finrank K W

/-- For finitely many operators and eigenvalues depending injectively on integer exponents, only
finitely many exponents have a nonzero joint eigenspace. -/
theorem finite_setOf_iInf_eigenspace_ne_bot {ι : Type*} [Finite ι] (T : ι → Module.End K V)
    (c : ι → ℤ → K) (hc : ∀ i, Function.Injective (c i)) :
    {μ : ι → ℤ | (⨅ i, (T i).eigenspace (c i (μ i))) ≠ ⊥}.Finite := by
  have hfin : ∀ i, {m : ℤ | (T i).eigenspace (c i m) ≠ ⊥}.Finite := fun i =>
    Set.Finite.of_finite_image ((Module.End.finite_hasEigenvalue (T i)).subset
      (by
        rintro _ ⟨m, hm, rfl⟩
        exact Module.End.hasEigenvalue_iff.2 hm))
      (hc i).injOn
  refine (Set.Finite.pi hfin).subset fun μ hμ i _ => fun h => hμ ?_
  exact eq_bot_iff.2 ((iInf_le _ i).trans h.le)

/-- **Vector of maximal weight.**  If the weight spaces `W μ` span a nonzero finite-dimensional
space, finitely many of them are nonzero, the operators `X s` send `W μ` into weight spaces of
larger weight, and the commuting operators `H a` preserve every `W μ`, then some nonzero vector of
some weight is killed by all `X s` and is an eigenvector of all `H a`. -/
theorem exists_maximal_weight_vector [IsAlgClosed K] [Nontrivial V] {Λ R σ κ : Type*}
    [LinearOrder R] (W : Λ → Submodule K V) (hfin : {μ | W μ ≠ ⊥}.Finite) (hspan : ⨆ μ, W μ = ⊤)
    (f : Λ → R) (X : σ → Module.End K V)
    (hX : ∀ s μ, ∀ v ∈ W μ, ∃ ν, f μ < f ν ∧ X s v ∈ W ν) (H : κ → Module.End K V)
    (hH : ∀ a μ, ∀ v ∈ W μ, H a v ∈ W μ)
    (hcomm : ∀ a b μ, ∀ v ∈ W μ, H a (H b v) = H b (H a v)) :
    ∃ μ, ∃ v ∈ W μ, v ≠ 0 ∧ (∀ s, X s v = 0) ∧ ∀ a, ∃ c : K, H a v = c • v := by
  have hne : {μ | W μ ≠ ⊥}.Nonempty := by
    by_contra h
    simp only [Set.Nonempty, Set.mem_ofPred_eq, not_exists, not_not] at h
    exact (bot_ne_top (α := Submodule K V)) (by rw [← hspan]; simp [h])
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image _ f hfin hne
  obtain ⟨v, hv, hv0, he⟩ := exists_mem_ne_zero_forall_apply_eq_smul H (W μ) hμ
    (fun a b => hcomm a b μ) (fun a => hH a μ)
  refine ⟨μ, v, hv, hv0, fun s => ?_, he⟩
  obtain ⟨ν, hν, hmem⟩ := hX s μ v hv
  by_contra h0
  exact not_le.2 hν (hmax ν fun hbot => h0 (by simpa [hbot] using hmem))

end LinearMap
