/-
The classes that vanish on the semi-simplicial smooth projective varieties over a variety.
-/
import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.AlgebraicTopology.SingularCohomology

/-!
# The vanishing filtration of a projective variety

Let `Z` be a Zariski closed subset of a product of two Grassmannians.  The classes of `H^i(Z; ℚ)`
that vanish on the realisation of every semi-simplicial smooth projective variety over `Z` with at
most `i - k` levels form an increasing filtration in `k`.

## Main definitions

* `FurtherNotions.vanishingFiltration Z hZ i`
-/

open AlgebraicTopology Module Module.Grassmannian

namespace FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}

/-- The **vanishing filtration** of `H^i(Z; ℚ)`: its step `k` is the common kernel of the pull-backs
to the realisations of the semi-simplicial smooth projective varieties over `Z` with at most `i - k`
levels. -/
noncomputable def vanishingFiltration [FiniteDimensional ℂ V]
    (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) (_hZ : IsZariskiClosedPair Z) (i : ℕ) :
    IncreasingFiltration ℚ (singularCohomologyB ℚ Z ℚ i) where
  toFun k := ⨅ (r : ℕ) (_ : r ≤ i - k) (D : SmoothTruncation Z r),
    LinearMap.ker (singularCohomologyB.map ℚ ℚ i D.realisationMap)
  monotone k l hkl := iInf_mono fun r => iInf_mono' fun hr => ⟨le_trans hr (by omega), le_rfl⟩

end FurtherNotions
