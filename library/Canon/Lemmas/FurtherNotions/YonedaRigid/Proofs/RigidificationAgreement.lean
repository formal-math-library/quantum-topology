import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Lemmas.FurtherNotions.YonedaRigid.LargeRigidification
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.FreeAgreement
import Canon.Lemmas.FurtherNotions.YonedaRigid.RealisedCategory
import Canon.Lemmas.SSet.UliftUniverse

/-!
# The Yoneda embedding through the simplicial category of a simplicial set

The simplicial category `ℭ[K]` of a small simplicial set `K` gives a map from `K` to its presheaves:
it sends `y` to the presheaf with the singular complex of the realisation of the maps `x ⟶ y` in
`ℭ[K]` as its value at `x`.  If `K` is an infinity-category, the maps naturally equivalent to this
one are exactly the Yoneda embeddings, those whose mapping spaces classify the twisted arrows.

## Main definitions and results

* `FurtherNotions.YonedaRigid.rigidEmbedding`: the map to presheaves.
* `FurtherNotions.YonedaRigid.isYonedaEmbedding_iff_rigidEmbedding`
-/

universe w

open CategoryTheory Simplicial SimplicialCategory CoherentNerve SSet
open MonoidalClosed (curry)
open InfinityCat hiding Kan
open InfinityFoundations

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {K : SSet.{w}} (R : Rigidification K)

/-- The map from `K` to its presheaves that sends `y` to the presheaf of the Kan complexes of maps
`x ⟶ y` in `ℭ[K]`. -/
def rigidEmbedding :
    uliftFunctor.{w + 1, w}.obj K ⟶ presheaves.{w} (uliftFunctor.{w + 1, w}.obj K) :=
  curry (homOn (largeUnit R ≫ mapOfEnriched (toRealised (Large R.carrier))))

/-- **The two constructions of the Yoneda embedding agree**: for an infinity-category, a map to
presheaves has adjoint a mapping-space functor if and only if it is naturally equivalent to the map
through the simplicial category `ℭ[K]`. -/
theorem isYonedaEmbedding_iff_rigidEmbedding [Quasicategory K]
    {j : uliftFunctor.{w + 1, w}.obj K ⟶ presheaves.{w} (uliftFunctor.{w + 1, w}.obj K)} :
    IsYonedaEmbedding j ↔ AreNaturallyEquivalent j (rigidEmbedding R) :=
  have hK : HasSmallSimplices.{w} K := fun _ _ => inferInstance
  isYonedaEmbedding_iff_of_isFree hK.ulift (isFree_largeUnit R) (toRealised (Large R.carrier))
    (isWeakEquivalence_toRealised_map _)

end FurtherNotions.YonedaRigid
