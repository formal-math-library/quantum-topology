/-
The functoriality of the vanishing filtration.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular
import Canon.Lemmas.FurtherNotions.WeightFiltration.Vanishing

/-!
# Semi-simplicial varieties along regular maps

A semi-simplicial variety over `Z'` is one over `Z` by a regular map `g : Z' → Z`.  So the pull-back
`g^*` on cohomology respects the vanishing filtrations.

## Main definitions

* `FurtherNotions.WeightFiltration.pushTruncation hg D`: the semi-simplicial variety `D` over `Z`.

## Main results

* `FurtherNotions.WeightFiltration.map_mem_vanishingFiltration`
-/

open AlgebraicTopology Module Module.Grassmannian

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {a b a' b' : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {m : ℕ} {g : C(Z', Z)}

/-- A truncated semi-simplicial variety over `Z'` as one over `Z`, along a regular map. -/
noncomputable def pushTruncation (hg : IsRegularPairMap Z' Z g) (D : SmoothTruncation Z' m) :
    SmoothTruncation Z m where
  obj := D.obj
  face := D.face
  isRegular_face := D.isRegular_face
  continuous_face := D.continuous_face
  face_face := D.face_face
  toBase p x := g (D.toBase p x)
  isRegular_toBase p := isRegularPairMap_comp hg (D.isRegular_toBase p)
  continuous_toBase p := g.continuous.comp (D.continuous_toBase p)
  toBase_face p hp i x := congrArg g (D.toBase_face p hp i x)

/-- The pull-back to the realisation over `Z` is that to the realisation over `Z'` after `g^*`. -/
theorem map_realisationMap_pushTruncation {k : Type} [CommRing k] (hg : IsRegularPairMap Z' Z g)
    (D : SmoothTruncation Z' m) {i : ℕ} (c : singularCohomologyB k Z k i) :
    singularCohomologyB.map k k i (pushTruncation hg D).realisationMap c =
      singularCohomologyB.map k k i D.realisationMap (singularCohomologyB.map k k i g c) := by
  have h : (pushTruncation hg D).realisationMap = g.comp D.realisationMap := by
    ext u : 1
    exact Quot.inductionOn u fun u => rfl
  exact (LinearMap.congr_fun (congrArg (singularCohomologyB.map k k i) h) c).trans
    (LinearMap.congr_fun (singularCohomologyB.map_comp k k i g D.realisationMap) c)

/-- **The vanishing filtration is functorial.** -/
theorem map_mem_vanishingFiltration [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    {hZ : IsZariskiClosedPair Z} {hZ' : IsZariskiClosedPair Z'} (hg : IsRegularPairMap Z' Z g)
    {i k : ℕ} {c : singularCohomologyB ℚ Z ℚ i} (hc : c ∈ vanishingFiltration Z hZ i k) :
    singularCohomologyB.map ℚ ℚ i g c ∈ vanishingFiltration Z' hZ' i k := by
  simp only [vanishingFiltration, Submodule.mem_iInf, LinearMap.mem_ker] at hc ⊢
  exact fun r hr D => (map_realisationMap_pushTruncation hg D c).symm.trans (hc r hr _)

end FurtherNotions.WeightFiltration
