import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.SchemeDeRhamPoints

/-!
# Points of the stack of a scheme under a map that keeps classical points

Let a map from the de Rham prestack of the stack of a scheme to that of the scheme keep the points
over ordinary algebras. After the natural map of the stack it restricts points of the scheme to
reduced quotients.

## Main results

* `LanglandsSpectral.RankOne.left_comp_points_eq_reduceElements`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Y : Prestack k}
  {η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj}

/-- The classical point under the image of a point of the scheme in the de Rham prestack is joined
over its algebra to the restriction of the point to the reduced quotient. -/
theorem exists_edge_deRhamClassicalPoint {s : Y ⟶ deRham Y} (hs : IsToDeRham s)
    (z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) :
    ∃ d : Edge ((ClosedSupport.deRhamClassicalPoint Y).app (op ⦋0⦌)
        ((Hom.points s).app _ (η.left.app (op ⦋0⦌) (nerveEquiv.symm z))))
        ((schemeOnClassicalPoints η).app (op ⦋0⦌) (nerveEquiv.symm
          (Functor.elementsMk _ ((discreteReduction k).obj z.1) ((reduceElements X).obj z).2))),
      (classicalPointsAlgebra Y.obj).app _ d.edge = (nerve (CommAlgCat.{u} k)).σ 0
        ((classicalPointsAlgebra Y.obj).app (op ⦋0⦌) ((ClosedSupport.deRhamClassicalPoint Y).app
          (op ⦋0⦌) ((Hom.points s).app _ (η.left.app (op ⦋0⦌) (nerveEquiv.symm z))))) := by
  obtain ⟨θ, hθ, H, hH, hH₀, hH₁⟩ := hs
  let P := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let w : P.Elements := P.elementsMk ((discreteReduction k).obj z.1) ((reduceElements X).obj z).2
  let f : z ⟶ w := CategoryOfElements.homMk _ _ ((toDiscreteReduction k).app z.1) rfl
  have hη : η.left ≫ Y.proj =
      nerveMap (CategoryOfElements.π P) ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w η
  let y := η.left.app (op ⦋0⦌) (nerveEquiv.symm z)
  have hy : Y.proj.app _ y =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm z.1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hη (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  obtain ⟨t⟩ := nonempty_compStruct_toDiscreteReduction hθ z.1
  obtain ⟨e₁, he₁⟩ := exists_vertical_of_compStruct Y.property rfl (Edge.id y)
    (MapEdge.component H hH₀ hH₁ y) ((nerve.edgeMk f).map η.left) t
    ((congrArg (Y.proj.app _) (Edge.id_edge y)).trans ((σ_naturality_apply Y.proj 0 y).trans
      (congrArg ((animatedAlgebras k).σ 0) hy)))
    (proj_component_image hθ hH hH₀ hH₁ hy) (proj_edgeMk_map hη f)
  let v := (ClosedSupport.deRhamClassicalPoint Y).app (op ⦋0⦌) ((Hom.points s).app _ y)
  let v' := (schemeOnClassicalPoints η).app (op ⦋0⦌) (nerveEquiv.symm w)
  have hv₁ : v.1.1 = (Hom.points s ≫
      (fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫
      fst _ _).app (op ⦋0⦌) y := rfl
  have hv₂ : v.1.2 = v'.1.2 := by
    change (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)
      ((Hom.points s ≫ (deRham Y).proj).app (op ⦋0⦌) y) = _
    rw [Hom.points_proj, hy]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ofAlgebraFunctor_reducedPiZero k)
      (op ⦋0⦌)) _).trans (ComposableArrows.ext₀ rfl)
  exact ⟨Edge.mk ⟨(e₁.edge, (nerve (CommAlgCat.{u} k)).σ 0 v.1.2),
      he₁.trans ((congrArg ((animatedAlgebras k).σ 0)
        ((congrArg (Y.proj.app _) hv₁.symm).trans v.2)).trans
          (σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 v.1.2).symm)⟩
    (Subtype.ext (Prod.ext (e₁.src_eq.trans hv₁.symm) (δ_comp_σ_succ_apply (i := 0) v.1.2)))
    (Subtype.ext (Prod.ext e₁.tgt_eq ((δ_comp_σ_self_apply (i := 0) v.1.2).trans hv₂))), rfl⟩

/-- **A map that keeps classical points restricts points of the scheme to reduced quotients.** -/
theorem left_comp_points_eq_reduceElements
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X} {φ : deRham Y ⟶ schemeDeRham X}
    (he : e ≫ nerveMap (CategoryOfElements.π _) = classicalPointsAlgebra Y.obj)
    (hse : schemeOnClassicalPoints η ≫ e = 𝟙 _)
    (hφ : Hom.points φ ≫ (fibreProduct (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
            ClosedSupport.deRhamClassicalPoint Y ≫ e) {s : Y ⟶ deRham Y} (hs : IsToDeRham s) :
    η.left ≫ Hom.points (s ≫ φ) =
      nerveMap (reduceElements X) ≫ PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k) := by
  have hX := isPullback_functorDeRham_points ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  have hb : (η.left ≫ Hom.points (s ≫ φ)) ≫ (schemeDeRham X).proj =
      (nerveMap (reduceElements X) ≫ PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) ≫
        (schemeDeRham X).proj :=
    (Category.assoc _ _ _).trans ((congrArg (η.left ≫ ·) (Hom.points_proj (s ≫ φ))).trans
      ((Over.w η).trans ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (reduceElements X) ≫ ·) (PointedPoints.toDeRham_hom _))).symm))
  refine hX.hom_ext ((ReducedPoints.isDiscreteLeftFibration_elements_small _).hom_ext ?_
    fun n => ?_) hb
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hX.w).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ animatedAlgebras.reducedPiZero k) hb).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hX.w).symm.trans (Category.assoc _ _ _).symm)))))
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective n
  obtain ⟨d, hd⟩ := exists_edge_deRhamClassicalPoint (η := η) hs z
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌))
    ((Hom.points s).app (op ⦋0⦌) (η.left.app (op ⦋0⦌) (nerveEquiv.symm z)))
  refine h₁.trans ((eq_of_edge_over_degenerate_elements (d.map e) ?_).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hse (op ⦋0⦌)) _).trans
      (ComposableArrows.ext₀ rfl)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋1⦌)) d.edge).trans (hd.trans
    (congrArg ((nerve (CommAlgCat.{u} k)).σ 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) _).symm))

end LanglandsSpectral.RankOne

end
