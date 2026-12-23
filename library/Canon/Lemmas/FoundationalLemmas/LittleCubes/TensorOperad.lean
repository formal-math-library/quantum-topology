import Canon.Lemmas.FoundationalLemmas.LittleCubes.ProjOperad
import Canon.Lemmas.FoundationalLemmas.LittleCubes.TensorProjection

/-!
# The coherent nerve of `tE_k^⊗` is an infinity-operad

The operad of little cubes given by their coefficients is an infinity-operad, and it is
isomorphic over pointed finite sets to the coherent nerve of `Operad.LittleCubesTensor k`.

## Main results

* `FoundationalLemmas.LittleCubes.isInfinityOperad_tensorProj`: the coherent nerve of `tE_k^⊗`
  over `N(Fin∗)` is an infinity-operad.
-/

namespace FoundationalLemmas.LittleCubes

/-- The coherent nerve of `tE_k^⊗` over `N(Fin∗)` is an infinity-operad. -/
theorem isInfinityOperad_tensorProj (k : ℕ) : SSet.IsInfinityOperad (tensorProj k) :=
  (isInfinityOperad_tensorProj_iff k).1 (isInfinityOperad_proj k)

end FoundationalLemmas.LittleCubes
