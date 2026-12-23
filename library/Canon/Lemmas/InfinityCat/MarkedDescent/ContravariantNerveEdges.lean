import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveInitial

/-!
# The edges of sections of contravariant relative nerves

A section of the projection of the contravariant relative nerve of `P` with chosen vertices sends
an arrow `θ : i ⟶ j` to an edge of `P i` from the vertex at `i` to the restriction along `θ` of
the vertex at `j`.

## Main results

* `InfinityCat.relativeContravariantNerve.exists_edge_of_section`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.relativeContravariantNerve

variable {I : Type u} [SmallCategory I] {P : Iᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}

/-- An arrow goes to an edge from the vertex at its source to the restriction of that at its
target, over its image. -/
theorem exists_edge_of_section {φ : nerve I ⟶ relativeContravariantNerve P}
    (hφ : φ ≫ proj P = 𝟙 _) (x : ∀ i, (P.obj (op i)) _⦋0⦌)
    (hx : ∀ i, φ.app (op ⦋0⦌) (nerveEquiv.symm i) = (inclusion P i).app _ (x i))
    (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) {i j : I} (θ : i ⟶ j) :
    ∃ e : SSet.Edge (x i) ((P.map θ.op).app _ (x j)),
      (ε.app (op i)).app _ e.edge =
        (φ ≫ desc ε).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) := by
  let a₁ : (nerve I).obj (op ⦋1⦌) := ComposableArrows.mk₁ θ
  let s : ContravariantNerveSimplex P ⦋1⦌ := φ.app (op ⦋1⦌) a₁
  have hs : s.chain = ComposableArrows.mk₁ θ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋1⦌)) a₁ :)
  have h₀ : s.chain.obj 0 = i := Functor.congr_obj hs 0
  -- the restriction of the value to a vertex
  have key : ∀ (ψ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) (a : I)
      (_ : (ComposableArrows.mk₁ θ).obj (ψ.toOrderHom 0) = a),
      ∀ h : (show ContravariantNerveSimplex P ⦋0⦌ from (inclusion P a).app _ (x a)).chain.obj 0 =
          (ComposableArrows.mk₁ θ).obj (ψ.toOrderHom 0),
        (P.map ((ComposableArrows.mk₁ θ).map
            (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))).op).app _
          (firstValue (show ContravariantNerveSimplex P ⦋0⦌ from (inclusion P a).app _ (x a)) h) =
        (P.obj (op i)).map ψ.op (firstValue s h₀) := by
    intro ψ a ha h
    refine map_firstValue (ComposableArrows.mk₁ θ) (𝟙 ⦋1⦌) ψ s _ hs ?_ h
    refine (hx a).symm.trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply φ ψ.op (ComposableArrows.mk₁ θ))
    refine congrArg (φ.app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
    exact ha.symm
  refine ⟨SSet.Edge.mk (firstValue s h₀) ?_ ?_, ?_⟩
  · refine (key (SimplexCategory.δ 1) i rfl rfl).symm.trans ?_
    refine (congrArg _ (firstValue_inclusion i (x i) rfl)).trans ?_
    change (P.map (𝟙 i).op).app _ ((P.map (𝟙 i).op).app _ (x i)) = x i
    rw [op_id, P.map_id]
    rfl
  · refine (key (SimplexCategory.δ 0) j rfl rfl).symm.trans ?_
    refine (congrArg _ (firstValue_inclusion j (x j) rfl)).trans ?_
    change (P.map θ.op).app _ ((P.map (𝟙 j).op).app _ (x j)) = (P.map θ.op).app _ (x j)
    rw [op_id, P.map_id]
    rfl
  · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (ε.naturality (eqToHom h₀.symm).op) (op ⦋1⦌)) _).trans ?_)
    rfl

end InfinityCat.relativeContravariantNerve
