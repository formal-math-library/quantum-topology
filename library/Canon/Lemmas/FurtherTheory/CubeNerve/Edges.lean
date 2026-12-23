/-
Edges of the families of unions of cubes.
-/
import Canon.Lemmas.ChainFactorization.NerveEdges
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Edges of the families of unions of cubes

The morphisms of families of unions of cubes are the edges of the operadic nerve, and these are the
edges of the families of unions of cubes among the framed manifolds.  A morphism of unions of cubes
is determined by its map of points.

## Main results

* `FurtherTheory.CubeEdges.hom_ext`: rectilinear embeddings with the same map of points are equal.
* `FurtherTheory.CubeEdges.edge_injective`: distinct morphisms have distinct edges.
* `FurtherTheory.CubeEdges.nerveIso_inv_app_edge`: the edge of a morphism, seen in the framed
  manifolds, comes back to the edge of the morphism.
-/

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.CubeEdges

variable {n : ℕ}

/-- Rectilinear embeddings of unions of cubes with the same map of points are equal. -/
theorem hom_ext {a b : CubeObj n} {f g : a ⟶ b} (h : ∀ p, f.1.map p = g.1.map p) : f = g :=
  Subtype.ext (Emb1.eq_of_isRect_of_map_eq f.2 g.2 (ContinuousMap.ext h))

/-- Chains of length one are equal only if their morphisms are. -/
theorem eq_of_mk₁_eq {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg (fun F : ComposableArrows C 1 =>
    (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ : Σ A B : C, A ⟶ B)) h)

/-- Distinct morphisms of families of unions of cubes have distinct edges. -/
theorem edge_injective {X Y : CubeObj.Families n} {F G : X ⟶ Y}
    (h : OperadicNerve.edge F = OperadicNerve.edge G) : F = G :=
  eq_of_mk₁_eq (CoherentNerve.ofNerve_app_injective (CubeObj.Families n) (op ⦋1⦌) h)

/-- The edge of a morphism in the coherent nerve of the rectilinear morphisms. -/
theorem nerveIso_hom_app_edge {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    (CubeObj.nerveIso n).hom.app _ (OperadicNerve.edge F) =
      (CoherentNerve.ofNerve (RectFam.{1} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (CubeObj.toRectHom F)) := by
  refine (mapOfEnriched_app_edge (CubeObj.functor n) F).trans ?_
  rw [CubeObj.underlying_functor_map]
  rfl

/-- The edge of a rectilinear morphism among the framed manifolds comes back to it. -/
theorem rectNerveIso_inv_app_edge {a b : RectFam.{1} n} (f : a ⟶ b)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌)) :
    RectFam.nerveIso.inv.app _ ⟨_, hm⟩ =
      (CoherentNerve.ofNerve (RectFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  have h : RectFam.nerveIso.hom.app _
      ((CoherentNerve.ofNerve (RectFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        ⟨_, hm⟩ := Subtype.ext (RectFam.nerveMap_app_edge f)
  rw [← h]
  exact ConcreteCategory.congr_hom (RectFam.nerveIso.hom_inv_id_app (op ⦋1⦌)) _

/-- The edge of a morphism of families of unions of cubes among the framed manifolds comes back to
the edge of the morphism. -/
theorem nerveIso_inv_app_edge {X Y : CubeObj.Families n} (F : X ⟶ Y)
    (hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌)) :
    (CubeObj.nerveIso n).inv.app _ (RectFam.nerveIso.inv.app _ ⟨_, hm⟩) = OperadicNerve.edge F := by
  rw [rectNerveIso_inv_app_edge (CubeObj.toRectHom F) hm, ← nerveIso_hom_app_edge]
  exact ConcreteCategory.congr_hom ((CubeObj.nerveIso n).hom_inv_id_app (op ⦋1⦌)) _

/-- Every morphism of families of unions of cubes gives such an edge. -/
theorem edge_mem {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (CubeObj.toRectHom F).1) ∈
      (cubeFamilies.{1} n).obj (op ⦋1⦌) :=
  RectFam.nerveMap_app_edge (CubeObj.toRectHom F) ▸ RectFam.nerveMap_app_mem _ _

end FurtherTheory.CubeEdges

end
