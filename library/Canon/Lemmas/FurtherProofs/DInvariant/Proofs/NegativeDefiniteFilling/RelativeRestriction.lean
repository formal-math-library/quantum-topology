import Canon.FloerAnalysis.RelativeClass
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CassonGordon.SliceCover.TorsionCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.EndVanishing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.Forget
import Canon.Manifold.OrientedBoundary
import Canon.Manifold3.RationalHomologySphere

/-!
# Classes of a filling of a rational homology sphere

When the rational cohomology of a subspace `S` of `X` vanishes in two successive degrees, every
class of `X` in the upper degree has exactly one lift relative to `S`.  The oriented rational
homology spheres have no rational cohomology in degrees one and two, so the rational classes of
degree two of a manifold bounded by one lift uniquely relative to the boundary.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isRelativeRestrictionBijective_of_subsingleton`: the
  criterion.
*
  `FurtherProofs.DInvariant.Manifold3.IsRationalHomologySphere.subsingleton_singularCohomologyB_one`,
  `FurtherProofs.DInvariant.Manifold3.IsRationalHomologySphere.subsingleton_singularCohomologyB_two`:
  the cohomology of a rational homology sphere.
* `FurtherProofs.DInvariant.FloerAnalysis.isRelativeRestrictionBijective_boundary`: the case of a
  filling. -/

open scoped Manifold ContDiff

open CategoryTheory Set AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

/-- If the cohomology of the subspace `S` vanishes in degrees `n` and `n + 1`, the classes of
degree `n + 1` have unique lifts relative to `S`. -/
theorem isRelativeRestrictionBijective_of_subsingleton (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] {S : Set X} {n : ℕ} [Subsingleton (singularCohomologyB R ↥S R n)]
    [Subsingleton (singularCohomologyB R ↥S R (n + 1))] :
    IsRelativeRestrictionBijective R X R S (n + 1) :=
  relativeCohomology.forget_bijective_of_subsingleton R R

end FurtherProofs.DInvariant.FloerAnalysis

namespace FurtherProofs.DInvariant.Manifold3.IsRationalHomologySphere

open _root_.Manifold3

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A rational homology sphere has no rational cohomology in degree one. -/
theorem subsingleton_singularCohomologyB_one (hM : IsRationalHomologySphere (𝓡 3) M) :
    Subsingleton (singularCohomologyB ℚ M ℚ 1) := by
  obtain ⟨-, -, -, -, -, hH⟩ := hM
  have : Finite ((CassonGordon.chainHomology 1).obj (TopCat.of M)) := hH
  refine CassonGordon.subsingleton_singularCohomologyB_of_zsmul_eq_zero
    (m := (Nat.card ((CassonGordon.chainHomology 1).obj (TopCat.of M)) : ℤ))
    (by exact_mod_cast Nat.card_pos.ne') fun x => ?_
  rw [natCast_zsmul]
  exact card_nsmul_eq_zero'

/-- An oriented rational homology sphere has no rational cohomology in degree two, by Poincaré
duality. -/
theorem subsingleton_singularCohomologyB_two [IsManifold (𝓡 3) ∞ M]
    (hM : IsRationalHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M) :
    Subsingleton (singularCohomologyB ℚ M ℚ 2) := by
  have h1 := hM.subsingleton_singularCohomologyB_one
  obtain ⟨-, hT2, hcpt, -, -, -⟩ := hM
  have hO := Manifold.isOrientation_isLocalCycleAt o (n := 3) (by simp) (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint
  refine (Oriented.isPoincareDualityOn_univ hO (by norm_num : (3 : ℕ) ≠ 0))
    |>.subsingleton_singularCohomologyB hO fun q hq φ hφ => ?_
  obtain rfl : q = 1 := by omega
  have hφ' := (mem_compactSupportCocycles.1 hφ).2
  obtain ⟨γ, hγ⟩ := singularCohomologyB.mk_eq_zero_iff.1
    (h1.elim (Submodule.Quotient.mk ⟨φ, hφ'⟩ : singularCohomologyB ℚ M ℚ 1) 0)
  exact mem_compactSupportCoboundaries_succ.2
    ⟨γ, ⟨univ, isCompact_univ, subset_rfl,
      fun σ hσ => (hσ (stdSimplex.vertex 0) (mem_univ _)).elim⟩, hγ⟩

end FurtherProofs.DInvariant.Manifold3.IsRationalHomologySphere

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- The rational classes of degree two of a manifold whose oriented boundary is a rational
homology sphere have unique lifts relative to the boundary. -/
theorem isRelativeRestrictionBijective_boundary {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X}
    (hj : o.IsBoundary j oX) :
    IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2 := by
  obtain ⟨-, hemb, hrange, -, -⟩ := hj
  let e : Y ≃ₜ ↥((𝓡∂ 4).boundary X) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have := hY.subsingleton_singularCohomologyB_one
  have := hY.subsingleton_singularCohomologyB_two o
  have : Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 e.toHomotopyEquiv).toEquiv.subsingleton
  have : Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ (1 + 1)) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 e.toHomotopyEquiv).toEquiv.subsingleton
  exact isRelativeRestrictionBijective_of_subsingleton ℚ (n := 1)

end FurtherProofs.DInvariant.FloerAnalysis

end
