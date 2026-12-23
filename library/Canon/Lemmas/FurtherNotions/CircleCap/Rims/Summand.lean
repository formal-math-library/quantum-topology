/-
The chains of the surfaces with rims.
-/
import Canon.ChainFactorization.OpenCategory.Inclusion
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward
import Canon.Lemmas.ChainFactorization.DerivedExtension.Summand
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Boundary
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Gluing
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Projection

/-!
# The chains of surfaces with rims

The chains of the surfaces with given rims are a direct summand of all chains.  Gluing open surfaces
to the incoming boundaries keeps it.

## Main definitions

* `FurtherNotions.CircleCap.rimsProj`: the projection to the chains of surfaces with given rims.
* `FurtherNotions.CircleCap.rimsSummand`: the summand as a contravariant functor on open surfaces.

## Main results

* `FurtherNotions.CircleCap.rimsProj_chainClass`: the value at a surface.
* `FurtherNotions.CircleCap.boundaryChain_rimsProj`: the projection is a chain map.
* `FurtherNotions.CircleCap.rimsProj_glueChain`: gluing earlier surfaces.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open ChainFactorization.CellList (boundaryChain glueChain)

variable (K : Type w) [Field K] [CharZero K] {L : Type u} (d : ℤ) (α : OpenClosedBoundary L)
  {β : OpenClosedBoundary L} (J : Set (Fin β.numOpen)) in
/-- The projection to the chains of the surfaces with given rims. -/
def rimsProj : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β :=
  (isInvariant_hasRims (J := J)).proj K d

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α α' β : OpenClosedBoundary L}
  {J : Set (Fin β.numOpen)} {l : CellList α β}

omit [CharZero K] in
/-- The projection keeps surfaces with the given rims. -/
theorem rimsProj_chainClass (hl : l.IsNodal) (h : HasRims l J) :
    rimsProj K d α J (chainClass K d l) = chainClass K d l :=
  isInvariant_hasRims.proj_chainClass hl h

omit [CharZero K] in
/-- The projection kills the other surfaces. -/
theorem rimsProj_chainClass_of_not (hl : l.IsNodal) (h : ¬ HasRims l J) :
    rimsProj K d α J (chainClass K d l) = 0 :=
  isInvariant_hasRims.proj_chainClass_of_not hl h

omit [CharZero K] in
theorem rimsProj_rimsProj (x : SurfaceChains K d α β) :
    rimsProj K d α J (rimsProj K d α J x) = rimsProj K d α J x :=
  isInvariant_hasRims.proj_proj x

omit [CharZero K] in
theorem rimsProj_mem {m : ℤ} {x : SurfaceChains K d α β} (hx : x ∈ chainsOfDegree K d α β m) :
    rimsProj K d α J x ∈ chainsOfDegree K d α β m :=
  isInvariant_hasRims.proj_mem hx

/-- **The projection is a chain map.** -/
theorem boundaryChain_rimsProj (x : SurfaceChains K d α β) :
    boundaryChain K d α β (rimsProj K d α J x) =
      rimsProj K d α J (boundaryChain K d α β x) :=
  isInvariant_hasRims.boundaryChain_proj hasRims_contract_iff x

/-- **Gluing earlier surfaces** along open boundaries keeps the rims. -/
theorem rimsProj_glueChain (hα : α'.numClosed = 0) (x : SurfaceChains K d α α')
    (y : SurfaceChains K d α' β) :
    rimsProj K d α J (glueChain K d α α' β x (rimsProj K d α' J y)) =
      glueChain K d α α' β x (rimsProj K d α' J y) := by
  refine LinearMap.congr_fun₂ (f := (((glueChain K d α α' β).compl₂ (rimsProj K d α' J)).compr₂
    (rimsProj K d α J))) (g := (glueChain K d α α' β).compl₂ (rimsProj K d α' J))
    (surfaceChains_ext fun l hl => surfaceChains_ext fun r hr => ?_) x y
  rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
  by_cases h : HasRims r J
  · rw [rimsProj_chainClass hr h, glueChain_chainClass hl hr, glueSum_eq_chainClass K d hα]
    exact rimsProj_chainClass (hl.openGlue hα hr) (h.openGlue hα hl hr)
  · rw [rimsProj_chainClass_of_not hr h, map_zero, map_zero]

omit [CharZero K] in
/-- **The rims of a union** of chains. -/
theorem rimsProj_unionChains {β' : OpenClosedBoundary L} {α'' : OpenClosedBoundary L}
    {J' : Set (Fin β'.numOpen)} (x : SurfaceChains K d α β) (y : SurfaceChains K d α'' β') :
    rimsProj K d (α.union α'') (Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J' :
        Set (Fin (β.union β').numOpen)) (CellList.unionChains K d α β α'' β' x y) =
      CellList.unionChains K d α β α'' β' (rimsProj K d α J x) (rimsProj K d α'' J' y) := by
  refine LinearMap.congr_fun₂ (f := (CellList.unionChains K d α β α'' β').compr₂
      (rimsProj K d (α.union α'') (Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J' :
        Set (Fin (β.union β').numOpen))))
    (g := (CellList.unionChains K d α β α'' β').compl₁₂ (rimsProj K d α J) (rimsProj K d α'' J'))
    (surfaceChains_ext fun l hl => surfaceChains_ext fun r hr => ?_) x y
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, CellList.unionChains_chainClass]
  by_cases h : HasRims l J
  · by_cases h' : HasRims r J'
    · rw [rimsProj_chainClass hl h, rimsProj_chainClass hr h', CellList.unionChains_chainClass]
      exact rimsProj_chainClass (hl.disjointUnion hr) (hasRims_disjointUnion_iff.2 ⟨h, h'⟩)
    · rw [rimsProj_chainClass_of_not hr h', map_zero]
      exact rimsProj_chainClass_of_not (hl.disjointUnion hr)
        fun h => h' (hasRims_disjointUnion_iff.1 h).2
  · rw [rimsProj_chainClass_of_not hl h, map_zero, LinearMap.zero_apply]
    exact rimsProj_chainClass_of_not (hl.disjointUnion hr)
      fun h' => h (hasRims_disjointUnion_iff.1 h').1

section Summand

variable {K L : Type u} [Field K] [CharZero K] {d : ℤ} {β : OpenClosedBoundary L} (J : Set
  (Fin β.numOpen))

/-- **The chains of surfaces with given rims** as a summand of the chains of all surfaces. -/
def rimsSummand : Summand (homFunctor (openInclusion K d L) ⟨β⟩) where
  proj a := rimsProj K d a.obj.boundary J
  proj_proj := rimsProj_rimsProj
  proj_mem := rimsProj_mem
  d_proj := boundaryChain_rimsProj
  proj_act {_ a'} φ x := rimsProj_glueChain a'.property φ.hom x

end Summand

end FurtherNotions.CircleCap

end
