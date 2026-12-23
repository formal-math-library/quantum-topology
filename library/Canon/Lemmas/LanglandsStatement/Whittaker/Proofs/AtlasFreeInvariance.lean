import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulExact
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpectrum
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasRetraction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsInvariance

/-!
# Invariance along free extensions of polynomial algebras

A free extension of a polynomial algebra is an inclusion of variables, whose spectrum is a
projection of affine spaces.  Pullback of crystals along it is therefore bijective on maps out of
the structure sheaf, and so a homotopy equivalence on mapping spaces out of it.

## Main results

* `DerivedGeometry.isHomotopyEquivalence_underlyingPullback_of_isFreeExtension`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open BunUnipotent (IsFreeExtension)
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **Pullback along a free extension of a polynomial algebra is a homotopy equivalence on maps
out of the structure sheaf.** -/
theorem isHomotopyEquivalence_underlyingPullback_of_isFreeExtension {A B : CommAlgCat.{u} k}
    {n N : ℕ} (σ : A ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) (i : A ⟶ B) (x : Fin N → B)
    (hx : IsFreeExtension i x)
    (G : (Prestack.QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))) :
      SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (Prestack.underlyingPullback
      (schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map i.op)))
      (Prestack.structureSheaf _) G) := by
  have := quasicategory_dgAlgebra k
  have := (Prestack.isStableCategory_qcoh
    (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A)))).quasicategory
  have := (Prestack.isStableCategory_qcoh
    (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B)))).quasicategory
  obtain ⟨e, he⟩ := hx.exists_iso_mvPolynomial_append σ
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.equiv inferInstance (CommAlgCat.algEquivOfIso σ).symm
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.equiv inferInstance (CommAlgCat.algEquivOfIso e).symm
  have := locallyOfFiniteType_algSpec A
  have := locallyOfFiniteType_algSpec B
  have := isSeparated_algSpec A
  have := isSeparated_algSpec B
  refine isHomotopyEquivalence_mapSpaceMap_of_bijective_map (Prestack.isStableCategory_qcoh _)
    (Prestack.isStableCategory_qcoh _) (Prestack.preservesSmallColimits_underlyingPullback_field _)
    (small_horn_two 0) (fun W => ?_) G
  refine bijective_underlyingPullback_projection (Fin.castAdd_injective n N)
    ((algSpec (CommRingCat.of k)).map σ.hom.op) ((algSpec (CommRingCat.of k)).map e.hom.op)
    (isEquivalence_toAnimated k) _ ?_ _
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, he]

end DerivedGeometry

end
