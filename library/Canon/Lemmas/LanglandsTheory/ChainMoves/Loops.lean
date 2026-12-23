import Canon.ClassicalLanglands.LoopQuotientSheaf
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic

/-!
# The loop of a move

A point of the group over a disc becomes a point with values in any algebra to which the functions
on the disc map.  Where the functions on the punctured disc are identified with `k⸨T⸩`, a move so
becomes a loop, and points coming from discs that go into `k⟦T⟧` become arcs.

## Main definitions

* `LanglandsTheory.ChainMoves.pointMap`: the point with values in an algebra of a point over a disc.

## Main results

* `LanglandsTheory.ChainMoves.exists_arc`: points over smaller discs give arcs.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsStatement
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.ChainMoves

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The point of the group given by a map of an algebra into `T` and a point over the algebra. -/
def pointMap {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T]
    (ψ : (A : Type u) →ₐ[k] T) : (testScheme A ⟶ hopfGroup k H) →* Points k H T :=
  (pointsMap k H ψ).comp
    (Spec.mapMulEquiv (R := k) (S := H) (T := A)).symm.toMonoidHom.toHomUnits

/-- Points change with the algebra through composition. -/
theorem pointMap_comp_testHom {A B : CommAlgCat.{u} k} (f : A ⟶ B) {T : Type u} [CommRing T]
    [Algebra k T] (ψ : (B : Type u) →ₐ[k] T) (a : testScheme A ⟶ hopfGroup k H) :
    pointMap ψ (testHom f ≫ a) = pointMap (ψ.comp f.hom) a := by
  obtain ⟨a, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := H) (T := A)).surjective a
  have e : testHom f ≫ Spec.mapMulEquiv (R := k) (S := H) (T := A) a =
      Spec.mapMulEquiv (R := k) (S := H) (T := B) (WithConv.toConv (f.hom.comp a.ofConv)) :=
    (algHomEquivSpec_comp f.hom a.ofConv).symm
  refine Units.ext ?_
  change WithConv.toConv (ψ.comp ((Spec.mapMulEquiv (R := k) (S := H) (T := B)).symm
      (testHom f ≫ Spec.mapMulEquiv (R := k) (S := H) (T := A) a)).ofConv) =
    WithConv.toConv ((ψ.comp f.hom).comp ((Spec.mapMulEquiv (R := k) (S := H) (T := A)).symm
      (Spec.mapMulEquiv (R := k) (S := H) (T := A) a)).ofConv)
  refine (congrArg (fun z => WithConv.toConv (ψ.comp
    ((Spec.mapMulEquiv (R := k) (S := H) (T := B)).symm z).ofConv)) e).trans ?_
  simp only [MulEquiv.symm_apply_apply]
  rfl

/-- Points compose with maps of the target. -/
theorem pointMap_comp {A : CommAlgCat.{u} k} {T T' : Type u} [CommRing T] [Algebra k T]
    [CommRing T'] [Algebra k T'] (g : T →ₐ[k] T') (φ : (A : Type u) →ₐ[k] T)
    (a : testScheme A ⟶ hopfGroup k H) :
    pointMap (g.comp φ) a = pointsMap k H g (pointMap φ a) :=
  rfl

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {C : ChainPoint.{u, w} X (hopfGroup k H)} {n N : ChainNode C.operation}
  (ψ : (PuncturedDiscData.functionsFunctor.obj (N.disc C.points) : Type u) →ₐ[k] k⸨X⸩)

/-- A point over the disc gives an arc where the disc goes into `k⟦T⟧`. -/
theorem exists_arc {h : n ≤ N}
    {φ : (PuncturedDiscData.functionsFunctor.obj (n.disc C.points) : Type u) →ₐ[k] k⟦X⟧}
    (hφ : ψ.comp (PuncturedDiscData.functionsFunctor.map
      (ChainNode.discHom C.disjoint h)).hom = (LaurentSeries.ofPowerSeriesAlgHom k k).comp φ)
    (a : Disc C n ⟶ hopfGroup k H) :
    ∃ c : ArcGroup k H k, pointMap ψ (discMap h ≫ a) = ArcGroup.toLoopGroup k H k c := by
  refine ⟨pointMap φ a, ?_⟩
  rw [pointMap_comp_testHom, hφ]
  rfl

end LanglandsTheory.ChainMoves

end
