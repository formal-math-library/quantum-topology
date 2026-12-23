import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Basic

/-!
# Graded simple modules and split graded algebras

A graded module is graded simple when it is not zero and its only homogeneous submodules are
zero and itself. A graded algebra over a field `k` is split when every degree-preserving
endomorphism of every graded simple module is the multiplication by a scalar of `k`.

## Main definitions

* `GradedModuleCatB.IsHomogeneous M N`: the submodule `N` of `M` is spanned by homogeneous
  elements.
* `GradedModuleCatB.IsSimple M`: the graded module `M` is graded simple.
* `GradedModuleCatB.IsSplit k 𝒜`: the graded simple modules of `𝒜` have only scalar
  endomorphisms.
-/

universe u v w

open CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A submodule `N` of a graded module `M` is homogeneous when every element of `N` is a sum
of homogeneous elements of `M` that lie in `N`. -/
def IsHomogeneous (M : GradedModuleCatB 𝒜) (N : Submodule A M) : Prop :=
  ∀ x ∈ N, x ∈ AddSubgroup.closure {y : M | y ∈ N ∧ ∃ n, y ∈ M.deg n}

/-- A graded module is graded simple when it is not zero and its only homogeneous submodules
are zero and itself. -/
def IsSimple (M : GradedModuleCatB 𝒜) : Prop :=
  (∃ x : M, x ≠ 0) ∧ ∀ N : Submodule A M, M.IsHomogeneous N → N = ⊥ ∨ N = ⊤

/-- A graded algebra over a field `k` is split when every degree-preserving endomorphism of
every graded simple module is the multiplication by a scalar of `k`. -/
def IsSplit (k : Type v) [Field k] [Algebra k A] (𝒜 : ℤ → σ) [GradedRing 𝒜] : Prop :=
  ∀ L : GradedModuleCatB 𝒜, L.IsSimple →
    ∀ f : L ⟶ L, ∃ c : k, ∀ x : L, f.1 x = algebraMap k A c • x

variable {M : GradedModuleCatB 𝒜}

theorem isHomogeneous_bot : M.IsHomogeneous ⊥ := fun x hx => by
  rw [(Submodule.mem_bot A).1 hx]
  exact zero_mem _

end GradedModuleCatB
