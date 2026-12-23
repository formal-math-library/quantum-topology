/-
The coherent nerve of surfaces in the underlying ∞-category of their operadic nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Lemmas.Links2.Proofs.OperadicNerve.Underlying

/-!
# Surfaces in the underlying ∞-category of their operadic nerve

The proof that the disks over a surface are sifted maps the homotopy coherent nerve of surfaces and
their embeddings to the underlying ∞-category of the operadic nerve of surfaces.  This map is an
isomorphism, the official one for the simplicial coloured operad of disjoint embeddings of surfaces.

## Main results

* `Published2.Links.OperadicNerve.isIso_nerveToUnderlying`
* `Published2.Links.OperadicNerve.nerveToUnderlying_comp_ι_eq`
-/

universe u

open CategoryTheory FactorizationHomology

namespace Published2.Links.OperadicNerve

/-- **The comparison map of the proofs is an isomorphism for surfaces.** -/
theorem isIso_nerveToUnderlying (s : Bool) : IsIso (Mfld2Op.nerveToUnderlying.{u} s) :=
  isIso_toUnderlying fun _ _ f => Surface.injective_forget_map f

open Published2.OperadicNerve in
/-- **The comparison map of the proofs is the official isomorphism of the simplicial operad of
disjoint embeddings of surfaces.** -/
theorem nerveToUnderlying_comp_ι_eq (s : Bool) :
    Mfld2Op.nerveToUnderlying.{u} s ≫ (InfinityCat.underlying
        (InfinityCat.OperadicNerve.proj (Surface.forget s) (Surface.continuous_comp s))).ι =
      CoherentNerve.mapOfEnriched (oneMemberFunctor (Surface.continuous_comp s)
          fun _ _ f => Surface.injective_forget_map f) ≫
        (underlyingIso (operad (Surface.forget s) (Surface.continuous_comp s))).hom ≫
          (InfinityCat.underlying (FurtherNotions.SimplicialOperad.operadicNerveProj
            (operad (Surface.forget s) (Surface.continuous_comp s)))).ι ≫
              (nerveIso (Surface.forget s) (Surface.continuous_comp s)).hom :=
  toUnderlying_comp_ι_eq _

end Published2.Links.OperadicNerve
