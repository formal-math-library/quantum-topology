import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.CupSquare

/-!
# The sign of the squares

A rational class of the trace of a two-handle which has a square is the class of a cocycle with
primitives on both ends, so its square times the rational framing is never positive.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.mul_cupSquare_nonpos`.
-/

open Set Metric AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open _root_.FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The rational framing times a square of the trace is never positive. -/
theorem mul_cupSquare_nonpos
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {a : ℚ}
    (ha : ∀ g : singularCochain ↥(sphereExterior S) ℚ 1,
      singularCoboundary ℚ ↥(sphereExterior S) ℚ 1 g = 0 →
        g (SingularSimplex.seg (longitudeLoop S) 0 1) =
          a * g (SingularSimplex.seg (meridianLoop S) 0 1))
    (x : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) {q : ℚ}
    (hq : FloerAnalysis.IsCupSquare W.orientation x q) : a * q ≤ 0 := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, φ, hz, hφψ, hqv⟩ := hq
  have hprim : ∀ (B : BordismB.ClosedOrientedManifold 3) (f : C(B.carrier, W.carrier)),
      (∀ y, f y ∈ (𝓡∂ 4).boundary W.carrier) → ∃ ζ : singularCochain B.carrier ℚ 1,
        singularCoboundary ℚ B.carrier ℚ 1 ζ = singularCochainMap ℚ ℚ 2 f ψ.1 := fun B f hf => by
    have h1 := hφψ
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h1
    obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 h1
    have h2 : singularCoboundary ℚ W.carrier ℚ 1 η =
        singularCochainMap ℚ ℚ 2 (ContinuousMap.id W.carrier) φ.1 - ψ.1 := hη
    rw [singularCochainMap_id, LinearMap.id_apply] at h2
    have h3 : singularCochainMap ℚ ℚ 2 f φ.1 = 0 := funext fun σ => by
      rw [singularCochainMap_apply]
      exact mem_relativeCochains_iff_forall.1 φ.2.1 _ fun _ => hf _
    refine ⟨-singularCochainMap ℚ ℚ 1 f η, ?_⟩
    rw [map_neg, ← singularCochainMap_singularCoboundary ℚ ℚ 1 f η, h2, map_sub, h3, zero_sub,
      neg_neg]
  obtain ⟨ζM, hζM⟩ := hprim M W.inEnd inEnd_mem_boundary
  obtain ⟨ζN, hζN⟩ := hprim N W.outEnd outEnd_mem_boundary
  obtain ⟨γ, hγ⟩ := exists_outLoop hS
  obtain ⟨A, hA, hAb⟩ := exists_cylinderChain hS γ fun t _ => hγ t
  rw [mul_cupSquare_eq_neg_sq hS hM hN ha ψ hζM hζN γ (fun t _ => hγ t) hA hAb
    ⟨z, φ, hz, hφψ, hqv⟩]
  exact neg_nonpos.2 (sq_nonneg _)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

end
