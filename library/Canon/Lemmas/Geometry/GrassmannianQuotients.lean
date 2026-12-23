/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.RingTheory.Grassmannian

/-!
# Grassmannians of subspaces and of quotients

Mathlib's Grassmannian consists of the submodules whose quotient has a given rank.  For a vector
space of finite dimension these are the subspaces of the complementary dimension.

## Main results

* `Grassmannian.exists_equiv_quotients`: the bijection of both Grassmannians.
-/

open Module (finrank finrank_eq_rank rankAtStalk_eq_finrank_of_free)

/-- The subspaces of dimension `n` of a vector space of dimension `n + m` are those whose quotient
has dimension `m`: the points of Mathlib's Grassmannian of quotients. -/
theorem Grassmannian.exists_equiv_quotients {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {n m : ℕ} (h : finrank K V = n + m) :
    ∃ e : Grassmannian K V n ≃ Module.Grassmannian K V m, ∀ W, (e W).toSubmodule = W.1 := by
  have key (W : Submodule K V) : Module.rank K W = n ↔ finrank K (V ⧸ W) = m := by
    have := W.finrank_quotient_add_finrank
    rw [← finrank_eq_rank, Nat.cast_inj]
    omega
  have hr (W : Submodule K V) (p) : Module.rankAtStalk (R := K) (V ⧸ W) p = finrank K (V ⧸ W) :=
    congrFun rankAtStalk_eq_finrank_of_free p
  exact ⟨{
    toFun := fun W => ⟨W.1, inferInstance, inferInstance, fun p =>
      (hr _ p).trans ((key W.1).1 W.2)⟩
    invFun := fun W => ⟨W.toSubmodule, (key _).2 ((hr _ ⊥).symm.trans (W.rankAtStalk_eq ⊥))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }, fun _ => rfl⟩
