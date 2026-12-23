import Canon.Lemmas.InfinityCat.DerivedRectification.InvertibleEdge

/-!
# Edges between chain complexes in their differential graded nerve

An edge is a chain map between the reindexed complexes, and homotopic chain maps bound a
triangle with an identity.

## Main definitions

* `InfinityCat.DGNerve.chainEdge φ`: the edge of a chain map.

## Main results

* `InfinityCat.DGNerve.exists_eq_chainEdge`, `InfinityCat.DGNerve.exists_triangle_of_homotopy`
-/

universe v u

open CategoryTheory Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory DerivedRectification

variable {A : Type u} [Category.{v} A] [Abelian A] {a b : ChainComplex A ℤ}

/-- The edge of a chain map. -/
def chainEdge (φ : reindexUp A a ⟶ reindexUp A b) : Simplex ℤ (ChainComplex A ℤ) 1 :=
  (nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋1⦌) (ComposableArrows.mk₁
    (⟨(Cochain.ofHom φ : Cochain _ _ 0), LinearMap.mem_ker.2 (δ_ofHom φ)⟩ :
      (ZeroCycles.mk a : ZeroCycles ℤ (ChainComplex A ℤ)) ⟶ ZeroCycles.mk b))

/-- The value of the edge of a chain map. -/
theorem chainEdge_f (φ : reindexUp A a ⟶ reindexUp A b) :
    (chainEdge φ).f 0 0 1 Fin.elim0 isChain_zero_one = (Cochain.ofHom φ : Cochain _ _ 0) :=
  rfl

/-- Every edge is the edge of a chain map. -/
theorem exists_eq_chainEdge (x : Simplex ℤ (ChainComplex A ℤ) 1) (ha : x.obj 0 = a)
    (hb : x.obj 1 = b) : ∃ φ : reindexUp A a ⟶ reindexUp A b, x = chainEdge φ := by
  subst ha hb
  refine ⟨Cocycle.homOf (Cocycle.mk (x.edgeCycle 0 1 (Fin.zero_le _)).1 1 (by omega)
    (LinearMap.mem_ker.1 (x.edgeCycle 0 1 (Fin.zero_le _)).2)), simplex_one_ext ?_ ?_⟩
  · funext i
    match i with
    | 0 => rfl
    | 1 => rfl
  · rw [chainEdge_f, Cocycle.cochain_ofHom_homOf_eq_coe]
    exact HEq.rfl

/-- The degenerate edge is the edge of the identity. -/
theorem σ_zero_eq_chainEdge (x : Simplex ℤ (ChainComplex A ℤ) 0) :
    (dgNerve ℤ (ChainComplex A ℤ)).σ 0 x = chainEdge (𝟙 (reindexUp A (x.obj 0))) := by
  refine simplex_one_ext ?_ (heq_of_eq (x.f_self 0 _ _))
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- Homotopic chain maps bound a triangle with an identity. -/
theorem exists_triangle_of_homotopy {φ ψ : reindexUp A a ⟶ reindexUp A b} (h : Homotopy φ ψ) :
    ∃ t : Simplex ℤ (ChainComplex A ℤ) 2,
      (dgNerve ℤ (ChainComplex A ℤ)).δ 2 t = chainEdge φ ∧
      (dgNerve ℤ (ChainComplex A ℤ)).δ 0 t = chainEdge (𝟙 (reindexUp A b)) ∧
      (dgNerve ℤ (ChainComplex A ℤ)).δ 1 t = chainEdge ψ ∧
      t.obj = triangleObj a b b := by
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ h
  have hz' : δ (-1) 0 z = Cochain.ofHom (φ ≫ 𝟙 _) - Cochain.ofHom ψ := by
    rw [Category.comp_id, hz, add_sub_cancel_right]
  refine ⟨triangle φ (𝟙 _) ψ z hz', ?_, ?_, ?_, rfl⟩ <;>
  · refine simplex_one_ext ?_ HEq.rfl
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl

end InfinityCat.DGNerve

end
