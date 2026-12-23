import Canon.Lemmas.CategoryTheory.OrthogonalAdjunctions
import Canon.Lemmas.DerivedGeometry.LineBundle.Proofs.PointwiseRetract

/-!
# A family of line bundles with one weight at the closed points has one weight

Let sheaves on a family `C` split into weights over the sheaves `D` on its base `S`, with
restriction `E` to `S` along a section left inverse to the inclusions of the weights.  An object
of `C` that `E` takes to a line bundle and whose component of weight `j` is everything at every
rational point of `S` is pulled back from `S` and twisted by the weight `j`.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsStatement.isIso_counit_app_of_forall_point`.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {S : Prestack k} (hS : IsSymmetricMonoidal (qcohProj S)) {κ : Type w}
  {y : κ → (dgPoints S : SSet.{u + 1}) _⦋0⦌}
  {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] {D : Type u₂} [Category.{v₂} D]
  [HasZeroMorphisms D] [HasZeroMorphisms (HomotopyQCoh S hS)]

/-- **One weight at the rational points is one weight.** -/
theorem isIso_counit_app_of_forall_point (hy : ∀ i, IsAffineOpenPoint S (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) S.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    {ι : Type} {l : ι → D ⥤ C} {r : ι → C ⥤ D} (adj : ∀ i, l i ⊣ r i)
    [∀ i, IsIso (adj i).unit] [(Functor.pi' r).IsEquivalence]
    (horth : ∀ i j, i ≠ j → ∀ Y, IsZero ((r i).obj ((l j).obj Y)))
    (E : C ⥤ HomotopyQCoh S hS) [E.PreservesZeroMorphisms]
    (hE : ∀ i Y, IsZero (E.obj ((l i).obj Y)) → IsZero Y) {X : C} {N : HomotopyQCoh S hS}
    (eX : E.obj X ⊗ N ≅ 𝟙_ _)
    (hX : ∀ z, IsRationalPoint z → Nonempty (𝟙_ _ ≅ (evaluationColours hS z).obj (E.obj X)))
    {j : ι}
    (hj : ∀ (z : (dgPoints S : SSet.{u + 1}) _⦋0⦌) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (hR : (dgPoints.algebra S).app _ z = algebraVertex R), IsRationalPoint z →
      IsIso ((pointFunctor hS hR).map (E.map ((adj j).counit.app X)))) :
    IsIso ((adj j).counit.app X) := by
  refine Adjunction.isIso_counit_app_of_isIso_map adj horth E hE ?_
  obtain ⟨π, hπ⟩ := Adjunction.exists_retraction_counit_app adj X j
  exact isIso_of_retract_of_forall_point hS hy hcov hft eX hX (r := E.map π)
    (by rw [← E.map_comp, hπ, E.map_id]) hj

end LanglandsStatement

end
