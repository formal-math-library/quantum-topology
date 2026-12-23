/-
The laws of monopole Floer homology follow from those of the maps of bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Diffeomorphism
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Product
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Proofs.Excision
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Proofs.TopDegree

/-!
# The laws of monopole Floer homology

## Main result

* `FurtherProofs.MonopoleKnot.Values.laws`: the laws of the groups of three-manifolds follow from
  those of the maps of bordisms.
-/

namespace FurtherProofs.MonopoleKnot

/-- **The laws of the groups** follow from those of the maps of bordisms and of `U`. -/
theorem Values.laws (V : Values) (hU : CutLaw) : Laws where
  exists_isCheckHomology := exists_isCheckHomology
  nonempty_equiv_of_diffeomorph := fun f hf _ _ _ _ => V.nonempty_equiv_of_diffeomorph hU f hf
  subsingleton_of_lt_abs := fun o _ _ _ _ => V.subsingleton_of_lt_abs o
  nonempty_equiv_int_of_product := fun o _ hS hg _ _ hη hf hp hb h _ hA =>
    V.nonempty_equiv_int_of_product hU o hS hg hη hf hp hb h
      (by rwa [structuresWith, Set.inter_self] at hA)
  excision := V.excision hU

end FurtherProofs.MonopoleKnot
