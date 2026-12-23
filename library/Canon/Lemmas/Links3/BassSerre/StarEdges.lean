/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Actions on a star

A group that acts on a set acts on the star with this set of leaves and fixes its centre.

## Main definitions

* `Published3.BassSerre.starEquiv`: the edges at the centre of a star are its leaves.
* `Published3.BassSerre.starStabilizerEquiv`: the stabiliser of the centre is the whole group.
-/

namespace Published3.BassSerre

open MulAction

/-- The neighbours of the centre of a star are its leaves. -/
def starEquiv (α : Type*) : (SimpleGraph.starGraph (none : Option α)).neighborSet none ≃ α where
  toFun a := a.1.get (Option.isSome_iff_ne_none.2 (SimpleGraph.starGraph_adj_center_iff.1 a.2).symm)
  invFun p := ⟨some p, by simp⟩
  left_inv a := by simp
  right_inv _ := rfl

variable (G α : Type*) [Group G] [MulAction G α]

/-- The group fixes the centre of the star. -/
def starStabilizerEquiv : stabilizer G (none : Option α) ≃* G :=
  (MulEquiv.subgroupCongr ((Subgroup.eq_top_iff' _).2 fun _ => rfl)).trans Subgroup.topEquiv

variable {G α}

/-- The action on the edges at the centre is that on the leaves. -/
theorem smul_eq_iff_smul_starEquiv_eq (k : stabilizer G (none : Option α))
    (a b : (SimpleGraph.starGraph (none : Option α)).neighborSet none) : k • (a : Option α) = b ↔
      starStabilizerEquiv G α k • starEquiv α a = starEquiv α b := by
  obtain ⟨p, rfl⟩ := (starEquiv α).symm.surjective a
  obtain ⟨q, rfl⟩ := (starEquiv α).symm.surjective b
  exact Option.some_inj (a := k.1 • p) (b := q)

end Published3.BassSerre
