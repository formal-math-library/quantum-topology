import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.FoundationalLemmas.LittleCubesNerveComparison
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The coherent nerve of `Operad.LittleCubesTensor` as an infinity-operad

The isomorphism `FoundationalLemmas.LittleCubes.nerveIso` lies over the isomorphism of the two
nerves of pointed finite sets, so the coherent nerve of `tE_k^⊗` over `N(Fin∗)` is an
infinity-operad exactly when the operad of little cubes over `N(Fin_*)` is one.

## Main results

* `FoundationalLemmas.LittleCubes.isInfinityOperad_tensorProj_iff`: the two maps are
  infinity-operads at the same time.
-/

open CategoryTheory Simplicial InfinityCat

namespace FoundationalLemmas.LittleCubes

/-- The coherent nerve of `tE_k^⊗` over `N(Fin∗)` is an infinity-operad exactly when the operad of
little cubes over `N(Fin_*)` is one. -/
theorem isInfinityOperad_tensorProj_iff (k : ℕ) :
    InfinityCat.IsInfinityOperad (LittleCubesOperad.proj k) ↔
      SSet.IsInfinityOperad (tensorProj k) :=
  have w : (nerveIso k).hom ≫ tensorProj k = LittleCubesOperad.proj k ≫ nfinIso.hom :=
    nerveIso_hom_comp_tensorProj k
  and_congr (quasicategory_iff_innerFibrations (nerveIso k) w)
    (and_congr (inert_lift_iff (nerveIso k) w)
      (and_congr (relative_product_iff (nerveIso k) w) (segal_exists_iff (nerveIso k) w)))

end FoundationalLemmas.LittleCubes
