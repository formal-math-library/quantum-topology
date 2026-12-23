/-
Orbits of the vertices and edges of the tree of an extended Coxeter group.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Tree

/-!
# Orbits in the tree of an extended Coxeter group

The orbits of vertices and of oriented edges of the development of a tree decomposition under the
extended group correspond to those of the tree under the acting group, with representatives in
the sheet of the neutral element; when the tree has no inversions, neither has the development.

## Main results

* `CoxeterExtension.exists_developmentHom_cell_one`,
  `CoxeterExtension.exists_developmentHom_of_adj`: representatives.
* `CoxeterExtension.exists_developmentHom_eq_iff`,
  `CoxeterExtension.exists_developmentHom_pair_eq_iff`: translates.
* `CoxeterExtension.developmentHom_not_inversion`: no inversions.
-/

universe u v w

noncomputable section

namespace CoxeterExtension

open Development

variable {F : Type u} {V : Type w} {D : SimpleGraph F} {S : V → Set F} {T : SimpleGraph V}
  {G : Type v} [Group G] [MulAction G F] [MulAction G V] (hD : IsInvariant G D)
  (hS : ∀ (g : G) {v : V} {x : F}, x ∈ S v → g • x ∈ S (g • v))

/-- A Coxeter element carries a coset at the neutral element to its own coset. -/
theorem developmentHom_inl_cell_one (c : D.coxeterMatrix.Group) (v : V) :
    developmentHom hD hS (SemidirectProduct.inl c) (cell 1 v : Development D S) = cell c v := by
  simp [developmentHom_cell]

/-- An element of the acting group moves the cosets at the neutral element as it moves the
vertices of the tree. -/
theorem developmentHom_incl_cell_one (g : G) (v : V) :
    developmentHom hD hS (incl hD g) (cell 1 v : Development D S) = cell 1 (g • v) := by
  simp [developmentHom_cell, incl]

/-- Every vertex is a translate of one in the sheet of the neutral element, over a given family
of representatives of the vertices of the tree. -/
theorem exists_developmentHom_cell_one {I : Type*} (ι : I → V)
    (horb : ∀ v, ∃ g : G, ∃ i, g • ι i = v) (a : Development D S) :
    ∃ z i, developmentHom hD hS z (cell 1 (ι i)) = a := by
  refine Quotient.inductionOn a fun ⟨c, v⟩ => ?_
  obtain ⟨g, i, rfl⟩ := horb v
  refine ⟨SemidirectProduct.inl c * incl hD g, i, ?_⟩
  rw [map_mul, Equiv.Perm.mul_apply, developmentHom_incl_cell_one, developmentHom_inl_cell_one]
  rfl

/-- Every oriented edge is a translate of one in the sheet of the neutral element. -/
theorem exists_developmentHom_of_adj {a b : Development D S}
    (hab : (development D S T).Adj a b) :
    ∃ z u v, T.Adj u v ∧ developmentHom hD hS z (cell 1 u) = a ∧
      developmentHom hD hS z (cell 1 v) = b := by
  obtain ⟨c, u, v, huv, rfl, rfl⟩ := hab
  exact ⟨SemidirectProduct.inl c, u, v, huv, developmentHom_inl_cell_one hD hS c u,
    developmentHom_inl_cell_one hD hS c v⟩

/-- Translates in the development lie over translates in the tree. -/
theorem smul_eq_of_developmentHom_eq {z : Ext hD} {c d : D.coxeterMatrix.Group} {u v : V}
    (h : developmentHom hD hS z (cell c u : Development D S) = cell d v) : z.right • u = v := by
  rw [developmentHom_cell] at h
  exact (cell_eq_cell.1 h).1

/-- Two vertices of the sheet of the neutral element are translates exactly when they are in the
tree. -/
theorem exists_developmentHom_eq_iff (u v : V) :
    (∃ z, developmentHom hD hS z (cell 1 u : Development D S) = cell 1 v) ↔
      ∃ g : G, g • u = v :=
  ⟨fun ⟨z, h⟩ => ⟨z.right, smul_eq_of_developmentHom_eq hD hS h⟩,
    fun ⟨g, h⟩ => ⟨incl hD g, by rw [developmentHom_incl_cell_one, h]⟩⟩

/-- Two oriented edges of the sheet of the neutral element are translates exactly when they are in
the tree. -/
theorem exists_developmentHom_pair_eq_iff (u v u' v' : V) :
    (∃ z, developmentHom hD hS z (cell 1 u : Development D S) = cell 1 u' ∧
        developmentHom hD hS z (cell 1 v : Development D S) = cell 1 v') ↔
      ∃ g : G, g • u = u' ∧ g • v = v' :=
  ⟨fun ⟨z, h, h'⟩ => ⟨z.right, smul_eq_of_developmentHom_eq hD hS h,
      smul_eq_of_developmentHom_eq hD hS h'⟩,
    fun ⟨g, h, h'⟩ => ⟨incl hD g, by rw [developmentHom_incl_cell_one, h],
      by rw [developmentHom_incl_cell_one, h']⟩⟩

/-- Without inversions of the tree there are none of the development. -/
theorem developmentHom_not_inversion
    (hT : ∀ (g : G) {u v : V}, T.Adj u v → ¬ (g • u = v ∧ g • v = u)) (z : Ext hD)
    {a b : Development D S} (hab : (development D S T).Adj a b) :
    ¬ (developmentHom hD hS z a = b ∧ developmentHom hD hS z b = a) := by
  obtain ⟨c, u, v, huv, rfl, rfl⟩ := hab
  exact fun h => hT z.right huv ⟨smul_eq_of_developmentHom_eq hD hS h.1,
    smul_eq_of_developmentHom_eq hD hS h.2⟩

end CoxeterExtension

end
