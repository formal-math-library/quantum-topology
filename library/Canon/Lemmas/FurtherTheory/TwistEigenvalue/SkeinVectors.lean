/-
Operators of diffeomorphisms which extend over a 3-manifold, on the vectors of its skeins.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CylinderGluing
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.WRT.IntegralLattice
import Canon.WRT.MappingClassOperator

/-!
# Operators on the vectors of skeins

A diffeomorphism of a surface which extends over a 3-manifold moves the skeins of its inside.  The
operator of the diffeomorphism moves their vectors in the same way.

## Main results

* `FurtherTheory.TwistEigenvalue.apply_skeinVector`: the operator on the vector of a skein.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- **Operators on the vectors of skeins.**  If a diffeomorphism `f` of a surface extends over the
3-manifold `H` by `φ` and keeps the Lagrangian subspace, the operator of `f` sends the vector of a
skein of `H` to that of its image under `φ`. -/
theorem apply_skeinVector {p : ℕ} {A : ℂˣ} {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    {H : BordismB E.surface S.surface} {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hlag : S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (φ : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H.carrier)
    (hφ : H.orientation.Preserves H.orientation φ)
    (hφf : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (H.outCollar q) = H.outCollar (q.1, f q.2)) {m n : ℤ}
    {Φ Φ' : Skein.SkeinModule H.orientation ℂ A →ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
    (hΦ : IsSkeinVectorMap (⟨H, m⟩ : ExtendedBordismB E S) Φ)
    (hΦ' : IsSkeinVectorMap (⟨H, m + n⟩ : ExtendedBordismB E S) Φ')
    {T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hT : IsMappingClassOperator p A (BandedPoints.empty S) f hf n T)
    (x : Skein.SkeinModule H.orientation ℂ A) :
    T (Φ x) = Φ' (Skein.SkeinModule.map H.orientation H.orientation ℂ A φ x) := by
  have htangle : ∀ (k : ℤ) (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier),
      (BandedPoints.empty S).IsTangle (⟨H, k⟩ : ExtendedBordismB E S).toBordismB.outCollar
        (L : Set H.carrier) := fun k L => (isTangle_empty_outCollar_iff _ _).2 ⟨L, rfl⟩
  refine LinearMap.congr_fun (f := T.comp Φ) (g := Φ'.comp (Skein.SkeinModule.map H.orientation
    H.orientation ℂ A φ)) (Skein.SkeinModule.hom_ext _ ℂ A fun L => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    Skein.SkeinModule.map_mk φ.contMDiff φ.injective hφ, hΦ.2 L (htangle m L),
    hΦ'.2 _ (htangle _ _)]
  obtain ⟨-, ε, hε, hoff⟩ := htangle m L
  obtain ⟨j₁, j₂, hg, hj⟩ := exists_isGluing_mappingCylinder (L := L) hf hlag φ hφ hφf
    ⟨ε, hε, fun q hq hq' => by
      have h := (hoff q hq).1 hq'
      rw [BandedPoints.cableSet_empty] at h
      exact h⟩ m n
  have hs : (BandedPoints.empty S).slidStrands f = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0
  refine hT.2 _ _ _ _ j₁ j₂ hg ?_
  rw [hs, image_empty, union_empty, Skein.FramedLink.coe_map φ.contMDiff φ.injective hφ]
  exact hj.symm

end FurtherTheory.TwistEigenvalue
