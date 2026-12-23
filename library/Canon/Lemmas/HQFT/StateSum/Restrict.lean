/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Reps
import Canon.Lemmas.StateSum.Graded.Restrict

/-!
# The state sum of representatives on a finite label model

A positional state sum with the weights of representatives, in which the labels of every edge
have degrees in a finite set, is the positional state sum of the finite label model over this
set (`HQFT.StateSum.Reps.positionalSum_eq_model`).
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w w' v₁ u₁

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
  {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}

/-- A positional sum of the representatives with degrees in `F` is the sum of their label
model over `F`. -/
theorem Reps.positionalSum_eq_model (hfin : K.faces.Finite) {Q : Set V} {de : V → V → R.Label → k}
    {wt : V → V → V → ℕ → k}
    (hde : ∀ (x : K.OrdEdge) (j : R.Label), de x.1.1 x.1.2 j ≠ 0 → j.1 ∈ F)
    (hwt : ∀ t : K.OrdTriangle, (∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i ≠ 0 → i < N) ∨
      ∃ σ : K.OrdTetrahedron, (∀ i, σ.toFun i ∉ Q) ∧
        (t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)) :
    _root_.StateSum.positionalSum R.gp R.gn Q de wt K P =
      _root_.StateSum.positionalSum (R.model hN).gp (R.model hN).gn Q
        (fun x y j => de x y (R.incl F j)) (fun x y z i => wt x y z i) K P := by
  refine _root_.StateSum.positionalSum_eq_comp hfin (R.incl_injective F) Fin.val_injective
    (fun _ _ _ _ _ _ _ _ _ _ => (R.model_gp hN _ _ _ _ _ _ _ _ _ _).symm)
    (fun _ _ _ _ _ _ _ _ _ _ => (R.model_gn hN _ _ _ _ _ _ _ _ _ _).symm)
    (fun x j hj => R.exists_incl_eq F (hde x j hj)) (fun a b c d f g i₀ i₁ i₂ i₃ hne => ?_)
    (fun t => (hwt t).imp_left fun h i hi => ⟨⟨i, h i hi⟩, rfl⟩)
  simp only [Fin.range_val, Set.mem_Iio]
  by_contra hlt
  simp only [not_and_or, not_lt] at hlt
  have hr : R.rank (R.incl F d) (R.incl F f) (R.incl F c) ≤ i₀ ∨
      R.rank (R.incl F d) (R.incl F g) (R.incl F b) ≤ i₁ ∨
      R.rank (R.incl F f) (R.incl F g) (R.incl F a) ≤ i₂ ∨
      R.rank (R.incl F c) (R.incl F b) (R.incl F a) ≤ i₃ :=
    hlt.imp (hN d f c).trans
      (Or.imp (hN d g b).trans (Or.imp (hN f g a).trans (hN c b a).trans))
  exact hne.elim (fun h => h (R.gp_eq_zero_of_rank_le hr)) fun h => h (R.gn_eq_zero_of_rank_le hr)

end HQFT.StateSum
