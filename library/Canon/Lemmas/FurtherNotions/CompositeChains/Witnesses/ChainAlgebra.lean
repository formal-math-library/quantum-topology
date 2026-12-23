import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Lemmas.FurtherNotions.CompositeChains.Witnesses.PushedCocone
import Canon.Models.FoundationalLemmas.RelativeTensor.ChainAlgebra

/-!
# Algebras of composition of chains over all objects over `I`

In the types with the cartesian product, the algebra of composition of chains of a family `v` of
objects of a category is defined on all objects over `I`, not only on the cellular ones.

## Main definitions and results

* `FurtherNotions.CompositeChains.overAlg`: the algebra over the objects over `I`.
* `FurtherNotions.CompositeChains.isDeltaAlg_overAlg`: it is an algebra.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat FoundationalLemmas.Chain

noncomputable section

namespace FurtherNotions.CompositeChains

variable {K : Type} [Category.{0} K] {I : Fin 1 → SimplexCategory} (v : Fin ((I 0).len + 1) → K)

/-- The composition of chains on the objects over `I`, into the types with products. -/
def overAlg : NDelta.over.{1} I ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  pullback.lift (nerveMap (functor v)) (NDelta.overProj I) rfl

/-- The algebra of chains, followed by the projection to families, is the nerve of the
composition of chains. -/
theorem overAlg_fst : overAlg v ≫ pullback.fst _ _ = nerveMap (functor v) :=
  pullback.lift_fst _ _ _

/-- The algebra of chains over the cellular objects is the restriction of the algebra over all
objects over `I`. -/
theorem nerveMap_comp_overAlg :
    nerveMap (DeltaN.cellular.{1} I).ι.op ≫ overAlg v = alg v := by
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (overAlg_fst v)).trans
      (alg_fst v).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (isDeltaAlg_alg v).1.symm)

/-- Every morphism of cellular objects over `I` is coCartesian over the base. -/
theorem isCoCartesianEdge_cellOverProj {x y : (DeltaN.CellOver.{1} I)ᵒᵖ} (f : x ⟶ y) :
    IsCoCartesianEdge (NDelta.cellOverProj I) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff
    ((DeltaN.cellular.{1} I).ι ⋙ Over.forget _).op f).2 fun z g w hw => ?_
  obtain ⟨h, ⟨h₁, h₂⟩, h₃⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (Over.forget _).op _).1
    (isCoCartesianEdge_nerveMap_over_forget_op _ ((DeltaN.cellular.{1} I).ι.op.map f))
    ((DeltaN.cellular.{1} I).ι.op.map g) w hw
  refine ⟨(ObjectProperty.homMk h.unop : z.unop ⟶ y.unop).op, ⟨h₁, ?_⟩, fun k hk => ?_⟩
  · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop h₂))
  · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop
      (h₃ ((DeltaN.cellular.{1} I).ι.op.map k)
        ⟨hk.1, congrArg (DeltaN.cellular.{1} I).ι.op.map hk.2⟩)))

/-- The composition of chains on an inert morphism is coCartesian: it is the composition of
chains of the algebra over the cellular objects over its target. -/
theorem isCoCartesianEdge_functor_map {L L' : DeltaN.{1} 1} {g : L' ⟶ L} (hg : DeltaN.IsInert g)
    (x : L ⟶ DeltaN.of I) : IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁
      ((functor v).map (Over.homMk g : Over.mk (g ≫ x) ⟶ Over.mk x).op)) := by
  let f : op (⟨Over.mk (𝟙 L), DeltaMonoidalSanity.isCellular_of_isInert fun _ i =>
      (Nat.zero_add _).symm⟩ : DeltaN.CellOver.{1} L.shape) ⟶
      op ⟨Over.mk g, DeltaMonoidalSanity.isCellular_of_isInert hg⟩ :=
    (ObjectProperty.homMk (Over.homMk g : Over.mk g ⟶ Over.mk (𝟙 L))).op
  let v' : Fin ((L.shape 0).len + 1) → K := fun i => v ((x 0).toOrderHom i)
  have h := isCoCartesianEdge_app_of_isPullback TypeProd.index
    (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1))
    TypeProd.isCoCartesianFibration_proj
    ((isDeltaAlg_alg v').2 (ComposableArrows.mk₁ f) (isCoCartesianEdge_cellOverProj f) hg)
  have h1 : (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _
      ((alg v').app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((functor v').map ((DeltaN.cellular.{1} L.shape).ι.op.map f)) :=
    (congrArg (fun φ : NDelta.cellOver.{1} L.shape ⟶ nerve TypeProd =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (alg_fst v')).trans (nerveMap_app_mk₁ _ f)
  rw [h1] at h
  exact h

/-- The composition of chains is an algebra over the objects over `I`. -/
theorem isDeltaAlg_overAlg :
    IsDeltaAlg (NDelta.overProj I) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
      (overAlg v) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ hin => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  apply IsCoCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1))
  have h1 : (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _
      ((overAlg v).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((functor v).map f) :=
    (congrArg (fun φ : NDelta.over.{1} I ⟶ nerve TypeProd =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (overAlg_fst v)).trans (nerveMap_app_mk₁ _ f)
  rw [h1]
  have key : ∀ (L L' : DeltaN.{1} 1) (x : L ⟶ DeltaN.of I) (y : L' ⟶ DeltaN.of I) (g : L' ⟶ L)
      (w : g ≫ x = y), DeltaN.IsInert g → IsCoCartesianEdge TypeProd.proj
        (ComposableArrows.mk₁ ((functor v).map (Over.homMk g w : Over.mk y ⟶ Over.mk x).op)) := by
    rintro L L' x y g rfl hg
    exact isCoCartesianEdge_functor_map v hg x
  exact key _ _ X.unop.hom Y.unop.hom f.unop.left (Over.w f.unop) hin

/-- The value of the algebra of chains at a morphism `ξ` from the corolla is the type of morphisms
between the objects at the ends of `ξ`. -/
theorem overAlg_value (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of I) :
    nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌)
      ((overAlg v).app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk ξ))))) =
      TypeProd.single.obj
        (v ((ξ 0).toOrderHom (0 : Fin 2)) ⟶ v ((ξ 0).toOrderHom (1 : Fin 2))) := by
  have h1 : (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌)
      ((overAlg v).app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk ξ)))) =
      nerveEquiv.symm ((functor v).obj (op (Over.mk ξ))) :=
    (congrArg (fun φ : NDelta.over.{1} I ⟶ nerve TypeProd =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk ξ)))) (overAlg_fst v)).trans
        (nerveMap_app_mk₀ _ _)
  refine (congrArg nerveEquiv h1).trans ((Equiv.apply_symm_apply _ _).trans ?_)
  exact congrArg (TypeProd.mk 1) (funext fun i => congrArg (fun c : Fin 1 =>
    (v ((ξ 0).toOrderHom c.castSucc) ⟶ v ((ξ 0).toOrderHom c.succ)))
      (Subsingleton.elim (α := Fin 1) (cell i) 0))

end FurtherNotions.CompositeChains
