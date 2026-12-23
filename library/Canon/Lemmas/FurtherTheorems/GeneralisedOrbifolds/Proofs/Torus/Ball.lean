/-
The ball as one tetrahedron.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Proofs.Fields
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.FreeFaces
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Torus.Signs
import Canon.Lemmas.Topology.SimplexExtension
import Canon.Lemmas.Triangulation.AffineSimplices

/-!
# The ball as one tetrahedron

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_one_tetrahedron`,
  `FurtherTheorems.GeneralisedOrbifolds.exists_one_tetrahedron_cap`: the ball is one tetrahedron, as a
  bordism to the sphere and from it.
-/

open Function Set AlgebraicTopology AbstractSimplicialComplex
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open BordismB hiding ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A manifold with given coordinates in a tetrahedron is one tetrahedron. -/
theorem exists_system_of_homeomorph {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {ι : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hι : (𝓡∂ 3).boundary M = range ι) {Θ : stdSimplex ℝ (Fin 4) ≃ₜ M}
    (hΘ : ∀ y, Θ ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩ =
      ι ((Manifold.sphereTriangulation 2).toHomeomorph y)) :
    ∃ R : TetraSystem M ((𝓡∂ 3).boundary M), R.IsGlued ∧ R.IsOriented o ∧
      freeFaces R = range (fun r : (Manifold.sphereTriangulation 2).Simplex 2 => ι ∘ r.toSingular) ∧
        R.card = 1 ∧ ∀ a, R.mate a = none := by
  obtain ⟨ε, hε⟩ :=
    TriangulationB.exists_isFundamentalCycle_signedChain (TriangulationB.ofStdSimplex Θ) o
  have hS (s s' : (TriangulationB.ofStdSimplex Θ).Simplex 3) : s = s' :=
    Subtype.ext (((Finset.card_eq_iff_eq_univ _).1 s.2.2).trans
      ((Finset.card_eq_iff_eq_univ _).1 s'.2.2).symm)
  refine ⟨_, FieldTheoryResults.RimSystem.isGlued_ofTriangulation ε hε.2.1,
    SurgeryHQFT.isOriented_ofTriangulation hε,
    (freeFaces_ofTriangulation ε hε.2.1).trans ?_, ?_, ?_⟩
  · have key (v : Fin 3 → Fin 4) (hv : Finset.univ.image v ∈ (Manifold.sphereTriangulation 2).faces)
        (q : stdSimplex ℝ (Fin 3)) : (TriangulationB.ofStdSimplex Θ).affineMap v hv.1 q =
          ι ((Manifold.sphereTriangulation 2).affineMap v hv q) :=
      hΘ ⟨stdSimplex.map v q, map_mem_realization _ v hv
        (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) q⟩
    ext f
    constructor
    · rintro ⟨t, -, rfl⟩
      obtain ⟨v, hv, hm, hf⟩ := (TriangulationB.mem_range_toSingular_iff _).1 ⟨t, rfl⟩
      have hv' : Finset.univ.image v ∈ (Manifold.sphereTriangulation 2).faces :=
        ⟨hv, fun h => absurd ((Finset.card_image_of_injective _ hm.injective).symm.trans
          ((congrArg Finset.card h).trans (Finset.card_fin 4))) (by decide)⟩
      obtain ⟨r, hr⟩ := ((Manifold.sphereTriangulation 2).mem_range_toSingular_iff).2
        ⟨v, hv', hm, rfl⟩
      exact ⟨r, funext fun q => (congrArg ι (congrFun hr q)).trans
        ((key v hv' q).symm.trans (congrFun hf q).symm)⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨v, hv, hm, hf⟩ := (TriangulationB.mem_range_toSingular_iff _).1 ⟨r, rfl⟩
      obtain ⟨t, ht⟩ := ((TriangulationB.ofStdSimplex Θ).mem_range_toSingular_iff).2
        ⟨v, hv.1, hm, rfl⟩
      have h (q) : t.toSingular q = ι (r.toSingular q) :=
        (congrFun ht q).trans ((key v hv q).trans (congrArg ι (congrFun hf q)).symm)
      exact ⟨t, hι ▸ ⟨_, (h _).symm⟩, funext h⟩
  · exact Fintype.card_eq_one_iff.2
      ⟨⟨Finset.univ, Finset.univ_nonempty, Finset.card_fin 4⟩, fun s => hS s _⟩
  · exact fun a => Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_ne_some.2 fun b h =>
      ((partner_eq_some_iff _ _ _).1 h).1 (hS _ _))

/-- The standard ball is a tetrahedron. -/
theorem exists_homeomorph_ball {V : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.sphere 2)} {κ} (hV : IsStandardBall V κ) :
    ∃ Θ : stdSimplex ℝ (Fin 4) ≃ₜ V.carrier,
      ∀ y, Θ ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩ =
        V.outEnd ((Manifold.sphereTriangulation 2).toHomeomorph y) := by
  obtain ⟨⟨hκ, hκc, -⟩, hr, ho⟩ := hV
  have ho' (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : κ (V.outEnd p) = p := ho p
  have hw (w : V.carrier) : w ∈ range V.outEnd ↔ ‖κ w‖ = 1 := by
    constructor
    · rintro ⟨p, rfl⟩
      exact (congrArg norm (ho' p)).trans (mem_sphere_zero_iff_norm.1 p.2)
    · exact fun h => ⟨⟨κ w, mem_sphere_zero_iff_norm.2 h⟩, hκ (ho' _)⟩
  obtain ⟨Θ, h, -⟩ := SimplexBall.exists_homeomorph_extending (n := 2) finrank_euclideanSpace_fin
    hκc.continuous hκ hr V.outEnd.continuous (fun p q h => Subtype.ext
      ((ho' p).symm.trans ((congrArg κ h).trans (ho' q)))) hw
    (Manifold.sphereTriangulation 2).toHomeomorph
  exact ⟨Θ, h⟩

/-- **The ball is one tetrahedron.** -/
theorem exists_one_tetrahedron
    (τ₀ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)) :
    ∃ (V : BordismB (BordismB.ClosedOrientedManifold.empty 2)
        (BordismB.ClosedOrientedManifold.sphere 2))
      (R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)),
      Hom.mk V = ballClass ∧ R.IsGlued ∧ R.IsOriented V.orientation ∧
        freeFaces R = endFaces V τ₀ SphereModel.surface ∧ R.card = 1 ∧ ∀ a, R.mate a = none := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_ball
    (HandleCalculus.exists_standardBall one_le_two).choose_spec.choose_spec
  obtain ⟨R, hg, ho, hf, hR⟩ := exists_system_of_homeomorph (BordismB.orientation _)
    (boundary_eq_range_outEnd _) hΘ
  exact ⟨_, R, rfl, hg, ho, hf.trans (endFaces_of_empty _ τ₀ SphereModel.surface).symm, hR⟩

/-- **The ball is one tetrahedron**, also as a bordism from the sphere. -/
theorem exists_one_tetrahedron_cap
    (τ₀ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)) :
    ∃ (V : BordismB (BordismB.ClosedOrientedManifold.sphere 2)
        (BordismB.ClosedOrientedManifold.empty 2))
      (R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)),
      Hom.mk V = capClass ∧ R.IsGlued ∧ R.IsOriented V.orientation ∧
        freeFaces R = endFaces V SphereModel.surface τ₀ ∧ R.card = 1 ∧ ∀ a, R.mate a = none := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_ball
    (HandleCalculus.exists_standardBall one_le_two).choose_spec.choose_spec
  obtain ⟨R, hg, ho, hf, hR⟩ := exists_system_of_homeomorph
    (BordismB.orientation (HandleCalculus.exists_standardBall one_le_two).choose.reverse)
    (boundary_eq_range_outEnd _) hΘ
  exact ⟨_, R, rfl, hg, ho, hf.trans (endFaces_to_empty _ SphereModel.surface τ₀).symm, hR⟩

end FurtherTheorems.GeneralisedOrbifolds
