/-
The unit of a monad on an infinity-category, at an object.
-/
import Canon.InfinityCat.Monad
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift

/-!
# Units of monads

The value of the endofunctor of a monad at an object receives an edge from that object: the
value of the algebra on the degeneracy `[1] → [0]`.

## Main results

* `InfinityCat.Monadicity.nonempty_edge_unit`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Monadicity

noncomputable section

/-- The inverse of the map between the two nerves of `Δᵒᵖ`. -/
def toSmallNerve : NDelta.{u} 1 ⟶ nerve SmallDeltaOp.{u} where
  app _ := ↾fun s => s ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- A component of the map of a family is its value. -/
theorem Family.family_simplex {K : SSet.{u}} {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {b : K ⟶ nerve I} (φ : Family b F) {k : SimplexCategory} (a : K.obj (op k)) :
    (φ.simplex a).family k (𝟙 k) = φ.val k a := by
  refine (φ.component_eq a (𝟙 k) (a' := a) ?_ rfl).symm.trans (map_eqToHom_heq F rfl _).eq
  rw [op_id, K.map_id]
  rfl

/-- The map of an endofunctor at a vertex is its value. -/
theorem homVertexEquiv_symm_app_vertex {C : SSet.{u}} (f : EndofunctorSimplex C (op ⦋0⦌))
    (x : C _⦋0⦌) : ((homVertexEquiv C C).symm f).app _ x = f.eval x := by
  refine congrArg (fun q => f.app q x) ?_
  exact Quiver.Hom.unop_inj (SimplexCategory.hom_zero_zero _)

/-- The value at `[1]` of a compatible family of endofunctors receives an edge from the identity. -/
theorem nonempty_edge_of_family {C : SSet.{u}}
    (φ : Family toSmallNerve.{u} (compositionDiagram C)) (x : C _⦋0⦌) :
    Nonempty (Edge x (((homVertexEquiv C C).symm
      (φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩)).app _ x)) := by
  let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.σ (0 : Fin 1))).edge
  have h₁ := congrFun (φ.compat (SimplexCategory.δ (1 : Fin 2)) a) ⟨0, Nat.one_pos⟩
  have h₀ := congrFun (φ.compat (SimplexCategory.δ (0 : Fin 2)) a) ⟨0, Nat.one_pos⟩
  have e₀ : φ.val ⦋0⦌ ((NDelta.{u} 1).δ 0 a) ≍ φ.val ⦋0⦌ (NDelta.corolla 1) := by
    rw [show (NDelta.{u} 1).δ 0 a = NDelta.corolla 1 from ComposableArrows.ext₀ rfl]
  refine ⟨Edge.mk (EndofunctorSimplex.eval (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) (C.σ 0 x)) ?_ ?_⟩
  · refine (EndofunctorSimplex.map_eval (SimplexCategory.δ (1 : Fin 2)).op
      (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) (C.σ 0 x)).trans ?_
    have hU : EndofunctorSimplex.restrict (SimplexCategory.δ (1 : Fin 2)).op
        (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) = 1 :=
      h₁.symm.trans (MonoidNerve.segProd_self _ _)
    rw [hU]
    exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) x
  · refine (EndofunctorSimplex.map_eval (SimplexCategory.δ (0 : Fin 2)).op
      (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) (C.σ 0 x)).trans ?_
    have hU : EndofunctorSimplex.restrict (SimplexCategory.δ (0 : Fin 2)).op
        (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) = φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩ :=
      h₀.symm.trans (congrFun ((map_eqToHom_heq (compositionDiagram C) rfl _).eq.trans
        (eq_of_heq e₀)) _)
    rw [hU, homVertexEquiv_symm_app_vertex]
    refine congrArg (EndofunctorSimplex.eval _) ?_
    exact δ_comp_σ_self_apply (i := (0 : Fin 1)) x

/-- **Every monad has a unit:** an edge from each object to the value there. -/
theorem nonempty_edge_unit {C : SSet.{u}} (T : (monads C) _⦋0⦌) (x : C _⦋0⦌) :
    Nonempty (Edge x ((monadEndofunctor C T).app _ x)) := by
  let s := (homVertexEquiv _ _).symm T.1
  have hs : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C) s :=
    (vertex_mem_fullSubcomplex_iff _).1 T.2.2
  have hb : s ≫ Export.relativeNerve.proj (compositionDiagram C) = toSmallNerve := by
    have h : SmallDeltaOp.toNDelta.{u} ≫ toSmallNerve = 𝟙 _ :=
      NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    refine Eq.trans ?_ ((congrArg (· ≫ toSmallNerve) hs.1).trans (Category.id_comp _))
    rw [Category.assoc, compositionMonoidal, Category.assoc, h, Category.comp_id]
  obtain ⟨φ, hφ⟩ : ∃ φ : Family toSmallNerve.{u} (compositionDiagram C), φ.toHom = s :=
    ⟨_, Family.toHom_ofHom s hb⟩
  let val : ∀ t : Export.RelativeNerveSimplex (compositionDiagram C) ⦋0⦌,
      (t.chain.obj (Fin.last 0)).len = 1 → (C ⟶ C) := fun t ht =>
    (homVertexEquiv C C).symm
      (t.family ⦋0⦌ (𝟙 _) (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one ht.symm)))
  have key : ∀ t t', t = t' → ∀ ht ht', val t ht = val t' ht' := by
    rintro t t' rfl _ _
    rfl
  let v := (algebraForget (compositionMonoidal C)).app _ T
  have hv : v.1 = φ.simplex (NDelta.corolla 1) :=
    ((congrArg _ ((homVertexEquiv _ _).apply_symm_apply T.1).symm).trans
      (evalVertex_homVertexEquiv s (NDelta.corolla 1))).trans
      (congrArg (fun G : NDelta.{u} 1 ⟶ compositionTotal C => G.app _ (NDelta.corolla 1)) hφ.symm)
  have he : monadEndofunctor C T =
      (homVertexEquiv C C).symm (φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩) := by
    unfold monadEndofunctor endofunctorOfVertex
    refine (key v.1 (φ.simplex (NDelta.corolla 1)) hv (len_eq_one_of_mem v _) rfl).trans ?_
    exact congrArg (fun U => (homVertexEquiv C C).symm (U ⟨0, Nat.one_pos⟩))
      (φ.family_simplex (NDelta.corolla 1))
  rw [he]
  exact nonempty_edge_of_family φ x

end

end InfinityCat.Monadicity
