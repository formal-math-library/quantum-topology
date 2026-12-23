/-
Graphs in a disjoint union of two bordisms to the empty surface span.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Connected
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Spanning

/-!
# Graphs in two bordisms to the empty surface

The ribbon graphs in a connected bordism from a surface to the empty one span the linear forms on
its space in a Reshetikhin-Turaev theory.  Two graphs in two such bordisms form a graph in their
union, whose form is the product of theirs; so the graphs in the union span the forms on the space
of the union.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_union_eq`: graphs in two bordisms form one in the union.
* `FurtherTheorems.GeneralisedOrbifolds.span_graphMaps_union`: the graphs in the union span.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.DecoratedCobordism DefectTQFT
open FurtherTheory.GraphTheory SkeinStructure.GraphBasis
open AlgebraicTopology (singularCohomologyB)
open scoped TensorProduct
open DGGPR.Spanning (injective_inl injective_inr)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Graphs in two bordisms** make a graph in their union, with the product of their classes. -/
theorem exists_union_eq {S T : GraphCob C}
    (M : DecoratedCobordism S.surface (DecoratedSurface.empty : DecoratedSurface C))
    (N : DecoratedCobordism T.surface (DecoratedSurface.empty : DecoratedSurface C))
    (W : BordismB (S.surface.sum T.surface).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface)
    (hW : ((BordismB.Hom.mk M.toBordismB :
        S.surface.surface ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2)) ⊗ₘ
      (BordismB.Hom.mk N.toBordismB : T.surface.surface ⟶
        𝟙_ (BordismB.ClosedOrientedManifold 2))) ≫ (λ_ (𝟙_ (BordismB.ClosedOrientedManifold 2))).hom
        = BordismB.Hom.mk W) :
    ∃ (G : CobordismGraph (S := S.surface.sum T.surface) (S' := DecoratedSurface.empty) W) (b : ℤ),
      (GraphCob.homMk (S := S) (T := 𝟙_ (GraphCob C)) M ⊗ₘ
        GraphCob.homMk (S := T) (T := 𝟙_ (GraphCob C)) N) ≫ (λ_ (𝟙_ (GraphCob C))).hom =
      GraphCob.homMk (S := S ⊗ T) (T := 𝟙_ (GraphCob C)) ⟨W, G, b⟩ := by
  obtain ⟨G, hG⟩ := exists_isDiffeomorphic_of_mk_eq ((sumCob M N).relabelOut
    (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C))) (W := W)
    ((BordismB.Hom.mk_comp_ofDiffeo _ _ _).symm.trans hW)
  refine ⟨G, _, Eq.trans ?_ (GraphCob.homMk_congr hG)⟩
  rw [GraphCob.homMk_tensor (S := S) (T := 𝟙_ (GraphCob C)) (S' := T) (T' := 𝟙_ (GraphCob C))
    (isDisjointUnion_sumCob M N)]
  exact homMk_comp_ofIso (R := S ⊗ T) (S := 𝟙_ (GraphCob C) ⊗ 𝟙_ (GraphCob C))
    (T := 𝟙_ (GraphCob C)) _ _

end Graphs

/-- Products of maps that span the maps of two pairs of spaces span the maps of the products. -/
theorem span_tensorHom_eq_top {k : Type v} [Field k] {P Q P' Q' : ModuleCat.{v} k}
    [Module.Finite k P] [Module.Finite k P'] {I J : Type*} {a : I → (P ⟶ Q)} {b : J → (P' ⟶ Q')}
    (ha : Submodule.span k (Set.range a) = ⊤) (hb : Submodule.span k (Set.range b) = ⊤) :
    Submodule.span k (Set.range fun p : I × J => a p.1 ⊗ₘ b p.2) = ⊤ := by
  let e : (P ⟶ Q) ⊗[k] (P' ⟶ Q') ≃ₗ[k] (P ⊗ P' ⟶ Q ⊗ Q') :=
    (TensorProduct.congr ModuleCat.homLinearEquiv ModuleCat.homLinearEquiv).trans
      ((homTensorHomEquiv k P P' Q Q').trans
        (ModuleCat.homLinearEquiv (S := k) (M := P ⊗ P') (N := Q ⊗ Q')).symm)
  have he x y : e (x ⊗ₜ y) = x ⊗ₘ y := ModuleCat.hom_ext (homTensorHomEquiv_apply _)
  have h := congrArg (Submodule.map e.toLinearMap)
    (TensorProduct.map₂_mk_top_top_eq_top k (P ⟶ Q) (P' ⟶ Q'))
  rw [← ha, ← hb, Submodule.map₂_span_span, Submodule.map_span, Submodule.map_top,
    LinearEquiv.range] at h
  rw [← h]
  congr 1
  ext x
  simp [Set.mem_image2, he]

/-- A functor with a multiplication, on a product of morphisms followed by a morphism. -/
private theorem inv_comp_tensor_comp {𝒞 V : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* V]
    [MonoidalCategory V] {F : 𝒞 ⥤ V} {μ : ∀ X Y : 𝒞, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)}
    (hμ : ∀ {X Y X' Y' : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ F.map (f ⊗ₘ g))
    {X Y X' Y' Z : 𝒞} (f : X ⟶ Y) (g : X' ⟶ Y') (h : Y ⊗ Y' ⟶ Z) :
    ((μ X X').inv ≫ (F.map f ⊗ₘ F.map g)) ≫ (μ Y Y').hom ≫ F.map h = F.map ((f ⊗ₘ g) ≫ h) := by
  rw [Category.assoc, reassoc_of% hμ, Iso.inv_hom_id_assoc, F.map_comp]

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  (Z : RTTheory k θ r) [IsAlgClosed k] (hθ : TensorCat.IsModular k θ)
  (hr : r ^ 2 = TensorCat.premodularDim k θ)

include hθ hr

/-- **The graphs in a union of two connected bordisms to the empty surface span.** -/
theorem span_graphMaps_union {S T : DecoratedSurface C}
    {b₁ : S.surface ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2)}
    {b₂ : T.surface ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2)} (h₁ : BordismB.Hom.IsConnected b₁)
    (h₂ : BordismB.Hom.IsConnected b₂)
    {W : BordismB (S.sum T).surface (DecoratedSurface.empty : DecoratedSurface C).surface}
    (hW : (b₁ ⊗ₘ b₂) ≫ (λ_ (𝟙_ (BordismB.ClosedOrientedManifold 2))).hom = BordismB.Hom.mk W)
    (n : ℤ) :
    Submodule.span k (Set.range fun G : CobordismGraph (S := S.sum T)
      (S' := DecoratedSurface.empty) W =>
        Z.map (⟨W, G, n⟩ : DecoratedCobordism (S.sum T) DecoratedSurface.empty)) = ⊤ := by
  obtain ⟨B₁, rfl, _⟩ := h₁
  obtain ⟨B₂, rfl, _⟩ := h₂
  have := RT.finite_obj_of_isModular hθ hr Z S
  have := RT.finite_obj_of_isModular hθ hr Z T
  have h := span_tensorHom_eq_top (span_graphMaps_eq_top hθ hr Z
    (S := S) (S' := DecoratedSurface.empty) B₁ 0) (span_graphMaps_eq_top hθ hr Z
      (S := T) (S' := DecoratedSurface.empty) B₂ 0)
  let F := graphFunctor Z.isGraphTQFT.1
  let e : (Z.obj S ⊗ Z.obj T ⟶ Z.obj DecoratedSurface.empty ⊗ Z.obj DecoratedSurface.empty) ≃ₗ[k]
      (Z.obj (S.sum T) ⟶ Z.obj DecoratedSurface.empty) :=
    Linear.homCongr k (Z.μ S T) ((Z.μ _ _).trans (F.mapIso (λ_ (𝟙_ (GraphCob C)))))
  replace h := congrArg (Submodule.map e.toLinearMap) h
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h
  refine eq_top_iff.2 (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨_, ⟨⟨G₁, G₂⟩, rfl⟩, rfl⟩
  obtain ⟨G, b, hG⟩ := exists_union_eq (S := ⟨S⟩) (T := ⟨T⟩) ⟨B₁, G₁, 0⟩ ⟨B₂, G₂, 0⟩ W hW
  obtain ⟨c, hc⟩ := exists_map_eq_smul Z
    (⟨W, G, b⟩ : DecoratedCobordism (S.sum T) DecoratedSurface.empty) n
  have e₀ := inv_comp_tensor_comp (F := F) (μ := fun S T => Z.μ S.surface T.surface)
    (graphFunctor_map_tensor Z.isGraphTQFT.1)
    (GraphCob.homMk (S := ⟨S⟩) (T := 𝟙_ (GraphCob C)) ⟨B₁, G₁, 0⟩)
    (GraphCob.homMk (S := ⟨T⟩) (T := 𝟙_ (GraphCob C)) ⟨B₂, G₂, 0⟩) (λ_ (𝟙_ (GraphCob C))).hom
  exact Set.mem_of_eq_of_mem (e₀.trans ((congrArg F.map hG).trans hc))
    (Submodule.smul_mem _ c (Submodule.subset_span ⟨G, rfl⟩))

/-- The same for all Lagrangians and marked points of a union of surfaces without first
cohomology. -/
theorem span_graphMaps_union_of_subsingleton {P Q : BordismB.ClosedOrientedManifold 2}
    [Subsingleton (singularCohomologyB ℝ P.carrier ℝ 1)]
    [Subsingleton (singularCohomologyB ℝ Q.carrier ℝ 1)]
    {b₁ : P ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2)}
    {b₂ : Q ⟶ 𝟙_ (BordismB.ClosedOrientedManifold 2)}
    (h₁ : BordismB.Hom.IsConnected b₁) (h₂ : BordismB.Hom.IsConnected b₂)
    {W : BordismB (P.sum Q) (BordismB.ClosedOrientedManifold.empty 2)}
    (hW : (b₁ ⊗ₘ b₂) ≫ (λ_ (𝟙_ (BordismB.ClosedOrientedManifold 2))).hom = BordismB.Hom.mk W)
    {L₀ : Submodule ℝ (singularCohomologyB ℝ (BordismB.ClosedOrientedManifold.empty 2).carrier ℝ 1)}
    {hL₀ : (BordismB.ClosedOrientedManifold.empty 2).IsLagrangianB L₀}
    {m₀ : Set (MarkedPoint C (BordismB.ClosedOrientedManifold.empty 2))} {hm₀ : m₀.Finite}
    {hi₀ : Set.InjOn MarkedPoint.pt m₀}
    {L : Submodule ℝ (singularCohomologyB ℝ (P.sum Q).carrier ℝ 1)}
    {hL : (P.sum Q).IsLagrangianB L} {m : Set (MarkedPoint C (P.sum Q))} {hm : m.Finite}
    {hi : Set.InjOn MarkedPoint.pt m} (n : ℤ) :
    Submodule.span k (Set.range fun G : CobordismGraph
      (S := ⟨⟨P.sum Q, L, hL⟩, m, hm, hi⟩)
      (S' := ⟨⟨BordismB.ClosedOrientedManifold.empty 2, L₀, hL₀⟩, m₀, hm₀, hi₀⟩) W =>
        Z.map (⟨W, G, n⟩ : DecoratedCobordism ⟨⟨P.sum Q, L, hL⟩, m, hm, hi⟩
          ⟨⟨BordismB.ClosedOrientedManifold.empty 2, L₀, hL₀⟩, m₀, hm₀, hi₀⟩)) = ⊤ := by
  have := singularCohomologyB.subsingleton_of_isEmpty
    (X := (BordismB.ClosedOrientedManifold.empty 2).carrier) ℝ ℝ 1
  obtain rfl : L₀ = ⊥ := Subsingleton.elim _ _
  obtain rfl : m₀ = ∅ := Set.eq_empty_of_forall_notMem fun p => isEmptyElim p.pt
  obtain ⟨L₁, hL₁⟩ := P.exists_isLagrangianB
  obtain ⟨L₂, hL₂⟩ := Q.exists_isLagrangianB
  obtain rfl : L = BordismB.sumLagrangian L₁ L₂ :=
    have : Subsingleton (singularCohomologyB ℝ (P.sum Q).carrier ℝ 1) :=
      (BordismB.bijective_prod_map_sumInl_map_sumInr P Q).1.subsingleton
    Subsingleton.elim _ _
  obtain ⟨A, B, rfl⟩ : ∃ A B, m = MarkedPoint.inl '' A ∪ MarkedPoint.inr '' B := by
    refine ⟨MarkedPoint.inl ⁻¹' m, MarkedPoint.inr ⁻¹' m, ?_⟩
    rw [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
      ← Set.inter_union_distrib_left, eq_comm, Set.inter_eq_left]
    rintro ⟨p | p, b, v, hv, x⟩ -
    exacts [Or.inl ⟨⟨p, b, v, hv, x⟩, rfl⟩, Or.inr ⟨⟨p, b, v, hv, x⟩, rfl⟩]
  exact span_graphMaps_union Z hθ hr
    (S := ⟨⟨P, L₁, hL₁⟩, A, (hm.subset Set.subset_union_left).of_finite_image injective_inl.injOn,
      fun p hp q hq h => injective_inl
        (hi (Or.inl ⟨p, hp, rfl⟩) (Or.inl ⟨q, hq, rfl⟩) (congrArg Sum.inl h))⟩)
    (T := ⟨⟨Q, L₂, hL₂⟩, B, (hm.subset Set.subset_union_right).of_finite_image injective_inr.injOn,
      fun p hp q hq h => injective_inr
        (hi (Or.inr ⟨p, hp, rfl⟩) (Or.inr ⟨q, hq, rfl⟩) (congrArg Sum.inr h))⟩) h₁ h₂ hW n

end Theory

end FurtherTheorems.GeneralisedOrbifolds

end
