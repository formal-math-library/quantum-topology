/-
The class of the zero section of the resolved conifold as the class of a smooth sphere.
-/
import Canon.Lemmas.ContactCurves.SkeinScheme.Proofs.SphereSection
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldSphere
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# The class of the zero section

The class of the zero section of the resolved conifold is defined by a simplex.  It is a multiple of
the class of a smooth sphere in the zero section.

## Main results

* `FurtherProofs.OoguriVafa.exists_map_eq_zsmul`: the classes that come from a closed connected
  surface are the multiples of the class of the map.
* `FurtherProofs.OoguriVafa.apply_sphereClass_eq_zero`: additive functions that vanish on the
  smooth curves in the zero section.
-/

open AlgebraicTopology ConifoldTransition ContactCurves.SkeinScheme JHolomorphic Set SkeinCount
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

attribute [local instance] SphereSurface.charts SphereSurface.surface

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- The image of each class of a closed connected surface is a multiple of the class of the map. -/
theorem exists_map_eq_zsmul {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] [CompactSpace S] [ConnectedSpace S] (hS : (𝓡∂ 2).boundary S = ∅)
    {u : C(S, X)} {A : relativeHomology ℤ (univ : Set X) L (subset_univ _) 2}
    (hA : HasClass L u A) (y : relativeHomology ℤ (univ : Set S) ∅ (subset_univ ∅) 2) :
    ∃ k : ℤ, (relativeHomology.map ℤ u (subset_univ ∅) (subset_univ L) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom y = k • A := by
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hS
  obtain ⟨_, hL, z, hz, rfl⟩ := hasClass_iff.1 hA
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ∅ 1 y
  obtain ⟨k, w, hw⟩ := hz.exists_boundary_eq_sub_zsmul
    (eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hc hc)
  have h : HomologousRel ∅ (k • z) c := ⟨w, 0, Submodule.zero_mem _, by rw [hw, sub_zero]⟩
  refine ⟨k, ?_⟩
  rw [map_relChainClass (n := 2) u (mapsTo_empty _ _) hc, ← relChainClass_zsmul (n := 2)
    (push_mem u.continuous hL hz), ← map_zsmul]
  refine (relChainClass_eq_of_homologousRel (n := 2) ?_ (h.push u (mapsTo_empty _ _))).symm
  rw [map_zsmul, map_zsmul]
  exact Submodule.smul_mem _ _ (push_mem u.continuous hL hz)

/-- The two parametrisations of the sphere. -/
theorem sphereVector_eq_point (z : OnePoint ℂ) : sphereVector z =
    SphereSection.point (Complex.conjCLE.toHomeomorph.onePointCongr z) := by
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show lineVector z = SphereSection.pointIn false (Complex.conjCLE z)
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    ext i
    fin_cases i <;> simp [lineVector, SphereSection.pointIn, hz] <;> ring

/-- An additive function of the relative classes vanishes on the class of the zero section if it
vanishes on those of all smooth curves in the zero section. -/
theorem apply_sphereClass_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    {P : OnePoint ℂ → X} (hP : ∀ z, e (P z) = (sphereVector z, 0))
    {c : relativeHomology ℤ (univ : Set X) L (subset_univ _) 2 →+ ℝ}
    (hc : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [BorderedRiemannSurface S] [CompactSpace S] (v : S → X) (A), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v →
        (∀ q, e (v q) ∈ zeroSection) → HasClass L v A → c A = 0) :
    c ((relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ L)
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = 0 := by
  have hm : ∀ z, ((SphereSection.point z, 0) : Coord) ∈ resolvedConifold := fun z => by
    rw [← SphereSection.columns_zero]
    exact SphereSection.columns_mem (SphereSection.dotProduct_point z) 0
  choose v hv using fun z => hr.ge (hm z)
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v := fun z =>
    Manifold.contMDiffAt_of_immersion_comp he.contMDiff he.isEmbedding.isInducing
      (he.isImmersion.injective_mfderiv (by simp) _) (by
        rw [show e ∘ v = fun z => (SphereSection.point z, 0) from funext hv]
        exact SphereSection.contMDiff_point.contMDiffAt.prodMk_space contMDiffAt_const)
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass (L := L) hs.continuous
    (SphereSurface.boundary_eq_empty ▸ mapsTo_empty _ _)
  let τ : C(OnePoint ℂ, OnePoint ℂ) := (Complex.conjCLE.toHomeomorph.onePointCongr :)
  obtain rfl : P = v ∘ τ := funext fun z => he.isEmbedding.injective
    ((hP z).trans ((congrArg (·, 0) (sphereVector_eq_point z)).trans (hv _).symm))
  obtain ⟨k, hk⟩ := exists_map_eq_zsmul (u := ⟨v, hs.continuous⟩) SphereSurface.boundary_eq_empty hA
    (sphereClass τ)
  refine Eq.trans (congrArg c (Eq.trans ?_ hk)) (by
    rw [map_zsmul, hc _ v A hs (fun z => hv z ▸ ⟨hm z, rfl⟩) hA, smul_zero])
  exact (congrArg _ (map_sphereClass ⟨v, hs.continuous⟩ τ.continuous).symm).trans
    (congrArg (fun φ => φ.hom (sphereClass τ)) (relativeHomology.map_comp ℤ ⟨v, hs.continuous⟩
      (ContinuousMap.id X) (subset_univ ∅) (subset_univ ∅) (subset_univ L) (mapsTo_univ _ _)
      (mapsTo_empty _ _) (mapsTo_univ _ _) (mapsTo_empty _ _) 2)).symm

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
