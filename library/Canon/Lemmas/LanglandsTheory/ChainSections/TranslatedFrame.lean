import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Frame
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# Frame sections under translation of trivial bundles

A map of torsors that translates the coordinate by a point `a` of the group over the target takes
the section of a vector to the twist of that section by the inverse of `a`: if that twist multiplies
the vector by a function, so does the restriction.  For `SL₂` the inverse of the diagonal point with
entries `a` and `b`, of product one, is the diagonal point with the entries the other way.

## Main results

* `LanglandsTheory.DiscSections.pullback_frameSection_translate`
* `LanglandsTheory.SpecialLinearWeight.pointInverse_diagonal`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra
open ClassicalLanglands hiding associatedBundle
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LanglandsStatement
open LanglandsStatement.DiscSections (val val_smul globalHom totalMap val_pullback pullback)

namespace LanglandsTheory.DiscSections

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Coordinate

variable {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- Functions on the total space of a torsor as sections over the whole base. -/
def totalOfGlobal : globalFunctions P.tot →ₐ[k] totalSections Y.hom P.proj.left ⊤ :=
  overMap (𝟙 P.tot.left) ((Category.id_comp _).trans (Over.w P.proj).symm) le_top

/-- Functions on the base pulled back to the total space are the functions along the projection. -/
theorem totalOfGlobal_globalMap (r : globalFunctions Y) :
    totalOfGlobal P (globalMap P.proj r) = (P.proj.left.app ⊤).hom r := by
  refine (overMap_overMap (hg'' := rfl) (e'' := le_top) (Category.id_comp P.proj.left) r).trans ?_
  change (P.proj.left.appLE ⊤ (P.proj.left ⁻¹ᵁ ⊤) le_top).hom r = _
  rw [Scheme.Hom.app_eq_appLE]

/-- The functions of a map to the group come from the point that it is. -/
theorem toConv_coordinateMap
    (γ : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :
    toConv (coordinateMap P γ) =
      toConv ((totalOfGlobal P).comp ((globalPointsEquiv P.tot).symm γ).ofConv) := by
  have h := comp_globalPointsEquiv γ (toConv (toSpecSections (k := k) H))
  rw [globalPointsEquiv_toSpecSections, Category.comp_id] at h
  have e : (globalPointsEquiv P.tot).symm γ = toConv ((globalMap γ).comp (toSpecSections H)) :=
    (globalPointsEquiv P.tot).symm_apply_eq.2 h
  rw [e]
  refine ofConv_injective (AlgHom.ext fun x => ?_)
  exact (overMap_overMap (hg := Over.w γ) (hg' := (Category.id_comp _).trans (Over.w P.proj).symm)
    (hg'' := (Over.w γ).trans (Over.w P.proj).symm) (e := le_top) (e' := le_top) (e'' := le_top)
    (Category.id_comp γ.left) (toSpecSections H x)).symm

/-- A product of maps to the group has the product of their functions. -/
theorem toConv_coordinateMap_mul
    (a b : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :
    toConv (coordinateMap P (a * b)) =
      toConv (coordinateMap P a) * toConv (coordinateMap P b) := by
  rw [toConv_coordinateMap, toConv_coordinateMap, toConv_coordinateMap, map_mul]
  exact ofConv_injective (AlgHom.comp_convMul_distrib _ _ _)

/-- The functions of a point of the base pulled back. -/
theorem toConv_coordinateMap_proj (ψ : WithConv (H →ₐ[k] globalFunctions Y)) :
    toConv (coordinateMap P (P.proj ≫ globalPointsEquiv Y ψ)) =
      toConv (((totalOfGlobal P).comp (globalMap P.proj)).comp ψ.ofConv) := by
  rw [toConv_coordinateMap, comp_globalPointsEquiv, MulEquiv.symm_apply_apply]
  rfl

end Coordinate

/-- The inverse of a product is the product of the inverses in the other order. -/
theorem pointInverse_mul_rev {A : Type u} [CommRing A] [Algebra k A]
    (φ ψ : WithConv (H →ₐ[k] A)) :
    pointInverse (φ * ψ) = pointInverse ψ * pointInverse φ :=
  calc pointInverse (φ * ψ)
      = pointInverse (φ * ψ) * ((φ * ψ) * (pointInverse ψ * pointInverse φ)) := by
        rw [mul_assoc φ, ← mul_assoc ψ, mul_pointInverse, one_mul, mul_pointInverse, mul_one]
    _ = _ := by rw [← mul_assoc, pointInverse_mul, one_mul]

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  (γ : P.tot ⟶ hopfGroup k H)
  (hγ : P.act ≫ γ = fst P.tot (hopfGroup k H) ≫ γ * snd P.tot (hopfGroup k H))

/-- Restriction along a map of torsors that translates the coordinate by a point multiplies the
section of a vector by what the inverse of the point multiplies the vector by. -/
theorem pullback_frameSection_translate {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    {γ' : P'.tot ⟶ hopfGroup k H}
    (hγ' : P'.act ≫ γ' = fst P'.tot (hopfGroup k H) ≫ γ' * snd P'.tot (hopfGroup k H))
    (ψ : WithConv (H →ₐ[k]
      globalFunctions (testScheme (PuncturedDiscData.functionsFunctor.obj D'))))
    (he : e.hom ≫ γ = (P'.proj ≫ globalPointsEquiv _ ψ) * γ') (v : adjointComodule k H)
    (r : PuncturedDiscData.functionsFunctor.obj D')
    (hv : coefficientTwist (adjointComodule k H) (pointInverse ψ) (1 ⊗ₜ[k] v) =
      (show globalFunctions (testScheme (PuncturedDiscData.functionsFunctor.obj D')) from
        globalHom D' r) ⊗ₜ[k] v) :
    pullback f e (frameSection γ hγ v) = r • frameSection γ' hγ' v := by
  refine LanglandsStatement.DiscSections.ext ?_
  rw [val_pullback, val_frameSection, val_smul, val_frameSection, coefficientTwist_natural,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, comp_pointInverse]
  have h : (totalMap e).comp (coordinateMap P γ) = coordinateMap P' (e.hom ≫ γ) :=
    AlgHom.ext fun x => by
      change totalMap e (overMap γ.left ((Over.w γ).trans (Over.w P.proj).symm) le_top
          (toSpecSections H x)) =
        overMap (e.hom ≫ γ).left ((Over.w (e.hom ≫ γ)).trans (Over.w P'.proj).symm) le_top
          (toSpecSections H x)
      exact overMap_overMap (hg' := ((congrArg (_ ≫ ·) (Over.w P.proj)).trans
        (Over.w e.hom)).trans (Over.w P'.proj).symm) rfl _
  rw [show (totalMap e).comp (toConv (coordinateMap P γ)).ofConv =
    coordinateMap P' (e.hom ≫ γ) from h, he, toConv_coordinateMap_mul, pointInverse_mul_rev,
    ← coefficientTwist_mul, toConv_coordinateMap_proj, ← comp_pointInverse]
  let j := (totalOfGlobal P').comp (globalMap P'.proj)
  have hv' := congrArg (j.toLinearMap.rTensor (adjointComodule k H)) hv
  rw [coefficientTwist_natural, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one, AlgHom.toLinearMap_apply] at hv'
  refine (congrArg _ hv').trans ?_
  rw [show j (globalHom D' r) = (P'.proj.left.app ⊤).hom (globalHom D' r) from
    totalOfGlobal_globalMap P' _, ← map_smul]
  exact congrArg _ (by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])

end LanglandsTheory.DiscSections

namespace LanglandsTheory.SpecialLinearWeight

open HopfAlgebra.SpecialLinearFunctions (entry lift lift_entry algHom_ext)

variable {k : Type u} [Field k]

/-- The diagonal point with entries `a` and `b`, of product one. -/
def diagonalPoint {R : Type u} [CommRing R] [Algebra k R] (a b : R) (h : a * b = 1) :
    SpecialLinearFunctions k 2 →ₐ[k] R :=
  lift !![a, 0; 0, b] (by simp [Matrix.det_fin_two, h])

/-- Convolution of points is multiplication of matrices. -/
theorem convMul_entry {R : Type u} [CommRing R] [Algebra k R]
    (a b : WithConv (SpecialLinearFunctions k 2 →ₐ[k] R)) (i j : Fin 2) :
    (a * b).ofConv (entry k 2 i j) =
      ∑ l, a.ofConv (entry k 2 i l) * b.ofConv (entry k 2 l j) := by
  have hc : Coalgebra.comul (R := k) (entry k 2 i j) =
      ∑ l, entry k 2 i l ⊗ₜ[k] entry k 2 l j :=
    SpecialLinearFunctions.comulAlg_entry k 2 i j
  rw [AlgHom.convMul_apply, hc]
  simp

variable {R : Type u} [CommRing R] [Algebra k R] (a b : R) (h : a * b = 1)

/-- The diagonal point with the entries the other way is its inverse. -/
theorem pointInverse_diagonal :
    pointInverse (toConv (diagonalPoint (k := k) a b h)) =
      toConv (diagonalPoint b a ((mul_comm b a).trans h)) := by
  have hmul : toConv (diagonalPoint (k := k) a b h) *
      toConv (diagonalPoint b a ((mul_comm b a).trans h)) = 1 := by
    refine ofConv_injective (algHom_ext fun i j => ?_)
    rw [convMul_entry]
    change _ = algebraMap k R (SpecialLinearFunctions.counitAlg k 2 (entry k 2 i j))
    rw [SpecialLinearFunctions.counitAlg_entry]
    simp only [Fin.sum_univ_two, diagonalPoint, lift_entry]
    fin_cases i <;> fin_cases j <;> simp [h, mul_comm b a]
  calc pointInverse (toConv (diagonalPoint (k := k) a b h))
      = pointInverse (toConv (diagonalPoint a b h)) * (toConv (diagonalPoint (k := k) a b h) *
          toConv (diagonalPoint b a ((mul_comm b a).trans h))) := by rw [hmul, mul_one]
    _ = _ := by rw [← mul_assoc, pointInverse_mul, one_mul]

end LanglandsTheory.SpecialLinearWeight
