/-
Roots of relators whose quotient has no torsion.
-/
import Canon.Lemmas.GroupTheory.TreeAction.OneRelator
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Roots of relators whose quotient has no torsion

A group acts on a tree, freely on the edges, with locally indicable stabilisers of the vertices,
and `w` fixes no vertex.  A primitive root of `w` keeps its exact order modulo `w`, as the
conjugates of the root are free on their cosets.  So if the quotient by `w` has no torsion, then
`w` is no proper power.

## Main results

* `TreeSpelling.Axis.dvd_of_pow_mem_normalClosure`: the order of a primitive element modulo a
  power of it.
* `TreeAction.IsFreeOnEdges.exponent_le_one`: `w` is no proper power.

This file contains lemmas and auxiliary definitions only.
-/

open MulAction TreeSpelling

universe u v

namespace TreeSpelling.Axis

variable {G E V : Type*} [Group G] [MulAction G E] [MulAction G V] {T : FreeTree G E V} {s : G}

/-- A power of a primitive element is in the normal closure of another only if the exponent is a
multiple. -/
theorem dvd_of_pow_mem_normalClosure (A : Axis T s) (hA : A.Primitive)
    (hloc : ∀ v : V, IsLocallyIndicable ↥(stabilizer G v)) {a b : ℕ}
    (h : s ^ a ∈ Subgroup.normalClosure ({s ^ b} : Set G)) : b ∣ a := by
  obtain ⟨σ, hσ, -⟩ := A.existsUnique_hom_normalClosure hA hloc
    (fun _ : G => Multiplicative.ofAdd (1 : ZMod b)) fun x y => by simp
  have hs : ∀ m : ℕ, ∀ x, x * s ^ m * x⁻¹ ∈ Subgroup.normalClosure ({s} : Set G) := fun m x => by
    rw [← conj_pow]
    exact pow_mem (conj_mem_normalClosure s x) m
  have hval : ∀ m : ℕ, ∀ x, σ ⟨_, hs m x⟩ = Multiplicative.ofAdd (m : ZMod b) := fun m x => by
    rw [show (⟨_, hs m x⟩ : ↥(Subgroup.normalClosure ({s} : Set G))) =
      ⟨_, conj_mem_normalClosure s x⟩ ^ m from Subtype.ext (by simp [conj_pow]), map_pow, hσ]
    simp [← ofAdd_nsmul]
  have hker : Subgroup.normalClosure ({s ^ b} : Set G) ≤ σ.ker.map (Subgroup.subtype _) := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨c, hc, hg⟩ := Group.mem_conjugatesOfSet_iff.1 hg
    obtain ⟨x, rfl⟩ := isConj_iff.1 hg
    obtain rfl : c = s ^ b := hc
    exact ⟨⟨_, hs b x⟩, MonoidHom.mem_ker.2 (by simp [hval]), rfl⟩
  obtain ⟨z, hz, hza⟩ := hker h
  have hza' : z = ⟨_, hs a 1⟩ := Subtype.ext (by simpa using hza)
  have := hval a 1
  rw [← hza', MonoidHom.mem_ker.1 hz] at this
  exact (ZMod.natCast_eq_zero_iff a b).1 (congrArg Multiplicative.toAdd this).symm

end TreeSpelling.Axis

namespace TreeAction

/-- **No proper power.** An element that moves every vertex and whose quotient has no torsion is no
proper power. -/
theorem IsFreeOnEdges.exponent_le_one {G : Type u} [Group G] {V : Type v} [MulAction G V]
    {T : SimpleGraph V} (hT : IsFreeOnEdges G T)
    (hloc : ∀ x : V, IsLocallyIndicable (stabilizer G x)) {w : G} (hw : ∀ x : V, w • x ≠ x)
    {Q : Type*} [Group Q] (π : G →* Q) (hπ : π.ker = Subgroup.normalClosure ({w} : Set G))
    (htf : ∀ g : G, IsOfFinOrder (π g) → π g = 1) (r : G) (k : ℕ) (hwr : w = r ^ k) : k ≤ 1 := by
  by_contra! hk
  have hr : ∀ x : V, r • x ≠ x := fun x hx => hw x <| by
    rw [hwr]; exact mem_stabilizer_iff.1 (pow_mem (mem_stabilizer_iff.2 hx) k)
  have hπr : r ∈ Subgroup.normalClosure ({w} : Set G) := by
    rw [← hπ, MonoidHom.mem_ker]
    refine htf r (isOfFinOrder_iff_pow_eq_one.2 ⟨k, by omega, ?_⟩)
    rw [← map_pow, ← hwr]
    exact MonoidHom.mem_ker.1 (hπ ▸ Subgroup.subset_normalClosure rfl)
  obtain ⟨x⟩ := hT.isTree.connected.nonempty
  obtain ⟨E, _, ⟨F⟩⟩ :=
    exists_freeTree T hT.isTree hT.adj hT.smul_ne_of_smul_eq hT.eq_one_of_smul_eq
  obtain ⟨A⟩ := F.exists_axis hr x
  obtain ⟨s, B, m, hm, hrs, -, hB⟩ := A.exists_primitive
  rw [hwr, hrs, ← pow_mul] at hπr
  have := Nat.le_of_dvd hm (B.dvd_of_pow_mem_normalClosure hB hloc hπr)
  exact absurd this (not_le.2 (lt_mul_of_one_lt_right hm hk))

end TreeAction
