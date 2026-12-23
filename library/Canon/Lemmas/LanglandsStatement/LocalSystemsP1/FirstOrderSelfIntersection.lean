import Canon.Lemmas.DerivedGeometry.Postnikov.RigidifiedBijection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedConnected
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TorsorSliceLocal

/-!
# The rigidified glued map is bijective on components over `T ⊕ N[1]`

On the projective line the glued map lies along the homotopy of `exists_gluedMap` over the trivial
family on the two charts and the universal connection `c` on the overlap.  When these three maps
satisfy the conditions over the corners of the square of `T ⊕ N` at the trivial torsor, and the
families on the charts of the rigidified glued families have one component each over `T ⊕ N[1]`,
the rigidified glued map is bijective on components over `T ⊕ N[1]`.

## Main result

* `LanglandsStatement.ProjectiveLine.bijective_mapπ₀_rigidified_one`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization Opposite
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Components of the rigidified glued map over `T ⊕ N[1]`.** -/
theorem bijective_mapπ₀_rigidified_one (hQ : leftFibrations Q.hom) (z : Z.obj ⟶ Q)
    (η : classifyingPoints k H ⟶ Z.obj)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (c : Q ⟶ mappingFibration
      (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj Z.obj)
    {τ : Z.obj ⟶ (localSystems (projectiveLine k) Z).obj}
    (hτ : (mappingFibration.uncurry τ).left =
      pullback.fst Z.obj.hom (schemeDeRham (projectiveLine k)).obj.hom)
    (φ : pathFibreProduct z z ⟶ pathFibreProduct
      (mappingFibration.precomp
        (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
      (mappingFibration.precomp
        (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj))
    (hφ₁ : φ ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst z z ≫ τ ≫
      mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) Z.obj)
    (hφ₂ : φ ≫ pathFibreProduct.snd _ _ = pathFibreProduct.snd z z ≫ τ ≫
      mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) Z.obj)
    {Hc : Z.obj.left ⊗ Δ[1] ⟶
      (mappingFibration (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj Z.obj).left}
    {L : (pathFibreProduct z z).left ⊗ Δ[1] ⟶ SSet.VerticalPath
      (mappingFibration (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj Z.obj).hom}
    (h₀ : SSet.ι₀ ≫ Hc = (z ≫ c).left)
    (h₁ : SSet.ι₁ ≫ Hc = ((τ ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) Z.obj) ≫
      mappingFibration.precomp
        (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj).left)
    (hH : Hc ≫ (mappingFibration
        (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj Z.obj).hom =
      fst _ _ ≫ Z.obj.hom)
    (hL₀ : L ≫ SSet.VerticalPath.source _ = (pathFibreProduct.fst z z).left ▷ Δ[1] ≫ Hc)
    (hL₁ : L ≫ SSet.VerticalPath.target _ = (pathFibreProduct.snd z z).left ▷ Δ[1] ≫ Hc)
    (hι₀ : (SSet.ι₀ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev _ =
      pathFibreProduct.homotopy z z ≫ c.left)
    (hι₁ : (SSet.ι₁ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev _ =
      φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy _ _)
    (m : pathFibreProduct (pathFibreProduct.fst z z)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) ⟶
        pathFibreProduct
          (pathFibreProduct.fst
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
            (mappingFibration.precomp
              (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
            mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
          (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj))
    (hm₁ : m ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst _ _ ≫ φ)
    (hm₂ : m ≫ pathFibreProduct.snd _ _ = pathFibreProduct.snd _ _)
    (hm₃ : (m.left ▷ Δ[1]) ≫ pathFibreProduct.homotopy _ _ = pathFibreProduct.homotopy _ _)
    (hz : ∀ v, Function.Injective (SSet.mapπ₀ (overFibreMap z v)))
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (hc : SquareCorners (splitSquareZero k T N (0 : ℕ)) c
      ((Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) ≫ z))
    (ha : ∀ i : Fin 2, SquareCorners (splitSquareZero k T N (0 : ℕ))
      (τ ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k i)) Z.obj)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj))
    (hends : (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.fst _ _)
        (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))).Subsingleton ∧
      (Set.range (SSet.mapπ₀ (overFibreMap
        ((pathFibreProduct.fst _ _ : (pathFibreProduct
        (pathFibreProduct.fst
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj) ≫
          mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj)) ⟶ _) ≫
          pathFibreProduct.snd _ _)
        (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))).Subsingleton) :
    Function.Bijective
      (SSet.mapπ₀ (overFibreMap m (resolvedPoint (squareZeroShift k T N (1 : ℕ))))) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  have hM : ∀ M : Over (animatedAlgebras k : SSet.{u + 1}),
      leftFibrations (mappingFibration M Z.obj).hom :=
    fun _ => mappingFibration.leftFibrations_hom Z.property
  have hae : (τ ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) Z.obj) ≫
      mappingFibration.evalSection (pointSection (chartLineOne k)) Z.obj = 𝟙 Z.obj :=
    (Over.OverMorphism.ext (mappingFibration.comp_evalSection_precomp _ _ τ).symm).trans
      (comp_evalSection_of_trivial Z
        (pointSection (chartLineOne k) ≫ chartDeRhamMap (chartIncl k 0)) hτ)
  refine bijective_mapπ₀_rigidified_squareZeroShift T N Z.property hQ (hM _) (hM _) (hM _)
    (rlp_slice_torsorVertex H η Z.property hk) ?_ hae hφ₁ hφ₂ h₀ h₁ hH hL₀ hL₁ hι₀ hι₁
    hm₁ hm₂ hm₃ hc (ha 0) (ha 1) hz hends
  have hcd : mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) Z.obj ≫
      mappingFibration.precomp
        (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) Z.obj =
      mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) Z.obj ≫
        mappingFibration.precomp
          (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) Z.obj := by
    rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp', ← chartDeRhamMap_comp,
      ← chartDeRhamMap_comp, pullback.condition]
  exact (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) hcd).trans (Category.assoc _ _ _).symm)

end LanglandsStatement.ProjectiveLine

end
