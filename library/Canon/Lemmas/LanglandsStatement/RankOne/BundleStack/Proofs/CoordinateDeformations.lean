import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.Proofs.SchemeStackLocal
import Canon.Lemmas.DerivedGeometry.Postnikov.TranslatedComparison
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenParts
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.GroupStackDeformations

/-!
# Deformations of the derived Picard stack

The derived stack of a smooth group scheme and the stack of lines are Postnikov local and have
connected deformations above degree zero, and so does their product.

## Main results

* `LanglandsSpectral.InjectiveOnShift.baseProd`: products.
* `LanglandsStatement.injectiveOnShift_group_prod`
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry InfinityCat LanglandsSpectral

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {F G : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Products** of stacks with connected deformations have connected deformations. -/
theorem InjectiveOnShift.baseProd {n : ℤ} (hF : InjectiveOnShift F n) (hG : InjectiveOnShift G n) :
    InjectiveOnShift (baseProd F G) n := fun T _ _ N _ _ _ _ _ _ _ _ _ hx hx' =>
  (InfinityCat.baseProd.bijective_mapπ₀ _).1 (Prod.ext
    (hF T N _ _ _ (hx.map (InfinityCat.baseProd.fst F G)) (hx'.map (InfinityCat.baseProd.fst F G)))
    (hG T N _ _ _ (hx.map (InfinityCat.baseProd.snd F G)) (hx'.map (InfinityCat.baseProd.snd F G))))

end LanglandsSpectral

namespace LanglandsStatement

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {Z : Prestack k} {ζ : classifyingPoints k H ⟶ Z.obj} (hζ : IsClassifyingStack k H ζ)
  {W : Over (Spec (CommRingCat.of k))} [GrpObj W] {F : Prestack k}
  {η : (schemeOrdinaryPoints k).obj W ⟶ F.obj} (hη : IsUniversalMapTo IsDerivedStack η)

include hζ hη

/-- The product of the stacks of a group scheme and of torsors is Postnikov local. -/
theorem isPostnikovLocal_group_prod : IsPostnikovLocal (Prestack.prod F Z).obj :=
  have := isSeparated_of_grpObj W
  .baseProd F.property Z.property (isPostnikovLocal_schemeStack hη) (exists_classifyingData hζ).2.1

/-- **Connected deformations** of the product of the stacks of a smooth group scheme and of
torsors. -/
theorem injectiveOnShift_group_prod [AlgebraicGeometry.Smooth W.hom] (n : ℕ) :
    InjectiveOnShift (Prestack.prod F Z).obj (n + 1 : ℕ) :=
  have := isSeparated_of_grpObj W
  .baseProd (injectiveOnShift_schemeStack_of_group hη n)
    (injectiveOnShift_classifyingStack hζ (Int.natCast_nonneg _))

end LanglandsStatement

end
