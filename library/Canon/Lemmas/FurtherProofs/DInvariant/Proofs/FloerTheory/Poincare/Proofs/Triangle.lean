import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Proofs.Upper
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.Filling
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareTopology.Proofs.EightSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareTopology.Proofs.Middle

/-!
# The triangle of the Poincaré sphere

A knot in a lens space of order seven has two surgeries of consecutive framings: a lens space `M`
of order eight, whose reverse is `-8` surgery on the unknot, and the Poincaré sphere `P`.  So the
number of `P` is at most one quarter more than a number of `M`, over both coefficients, and `-M` is
the outgoing end of a negative definite two-handle from the three-sphere.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.exists_eight_comparison`: `M` with the two-handle
  and the comparison. -/

open scoped Manifold ContDiff

open AlgebraicTopology Manifold3 FurtherProofs.DInvariant.Manifold3 HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerTheory.NegativeDefinite
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open FurtherProofs.DInvariant

/-- The three-sphere is a rational homology sphere with first homology of order one. -/
theorem isRationalHomologySphere_and_firstHomologyOrder_sphere :
    IsRationalHomologySphere (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      firstHomologyOrder (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 1 := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h := (isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
    (Knot.SphereTube.preservesOrientation_tube 0)).firstHomologyOrder_eq_natAbs_det
  rw [Matrix.det_fin_one, surgeryRelationMatrix_apply] at h
  have h1 : firstHomologyOrder (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 1 := by
    simpa using h
  exact ⟨⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Nat.finite_of_card_ne_zero (show firstHomologyOrder _ ≠ 0 by omega)⟩, h1⟩

/-- **The lens space of order eight under the Poincaré sphere.** -/
theorem exists_eight_comparison (hdef : ∃ deg, IsAbsoluteGrading deg)
    (htower : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → HasIntegralTowers M)
    (hZ : ∀ (M : BordismB.ClosedOrientedManifold 3) t,
      IsRationalHomologySphere (𝓡 3) M.carrier → ∃! d, IsCorrectionTerm M.orientation t d)
    (h2 : ∀ (M : BordismB.ClosedOrientedManifold 3) t,
      IsRationalHomologySphere (𝓡 3) M.carrier → ∃! d, IsCorrectionTermModTwo M.orientation t d)
    (hclasses : ∀ N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) N.carrier → firstHomologyOrder N.carrier = 8 →
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
        (fun _ => -8) (fun _ => 1) N.orientation →
      ∃ W : BordismB
          { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
            orientation := Manifold.sphereOrientation 3 } N,
        IsNegativeDefinite W.orientation ∧ HasTwoHandles W 1 ∧
        ∀ u, ∃ s t₀ q,
          RestrictsTo (Manifold.sphereOrientation 3) (fun x => W.inCollar (0, x)) s t₀ ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s u ∧
          IsChernSquare W.orientation s q ∧
          -7 ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2))
    (P : Type) [TopologicalSpace P] [T2Space P] [CompactSpace P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    (o : Manifold.Orientation (𝓡 3) P) (t : Manifold.VectorFieldClass (𝓡 3) P)
    (hP : IsBrieskornManifold ![2, 3, 5] P o) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) N.carrier ∧
      (∃ (S : BordismB.ClosedOrientedManifold 3) (W : BordismB S N.reverse),
        IsRationalHomologySphere (𝓡 3) S.carrier ∧
        Nonempty (S.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        IsNegativeDefinite W.orientation ∧ HasTwoHandles W 1 ∧
        firstHomologyOrder S.carrier < firstHomologyOrder N.carrier ∧
        ∀ u, ∃ (s : SpinCStructure W.orientation)
            (t₀ : Manifold.VectorFieldClass (𝓡 3) S.carrier) (q : ℚ),
          RestrictsTo S.orientation (fun x => W.inCollar (0, x)) s t₀ ∧
          RestrictsTo N.reverse.orientation (fun x => W.outCollar (0, x)) s u ∧
          IsChernSquare W.orientation s q ∧
          -7 ≤ q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)) ∧
      (∀ d, IsCorrectionTerm o t d →
        ∃ u e, IsCorrectionTerm N.orientation u e ∧ d ≤ e + 1 / 4) ∧
      (∀ d, IsCorrectionTermModTwo o t d →
        ∃ u e, IsCorrectionTermModTwo N.orientation u e ∧ d ≤ e + 1 / 4) := by
  have hI := isIntegralHomologySphere_of_isBrieskornManifold hP
  have hPQ := InvolutiveCobordism.isRationalHomologySphere hI
  have hP1 := InvolutiveCobordism.firstHomologyOrder_eq_one hI
  obtain ⟨L, M, K, T, hT, hL, hM, h0, h1⟩ := PoincareTopology.exists_keyChain_triangle hP
  obtain ⟨hLQ, hL7, hco, ⟨e⟩⟩ := PoincareTopology.lensSpace_keyChain_middle hL
  obtain ⟨hMQ, hM8, -, hMs⟩ := PoincareTopology.exists_surgery_eight_keyChain hM
  have : ConnectedSpace L.carrier := hLQ.2.2.2.2.1
  have hsub : Subsingleton (Manifold.VectorFieldClass (𝓡 3) P) := by
    obtain ⟨hfin, hcard⟩ := finite_and_natCard_vectorFieldClass o hPQ
    exact (Nat.card_eq_one_iff_unique.1 (hcard.trans hP1)).1
  obtain ⟨⟨t₁, d₁, u, v, hd₁, hv, hle⟩, ⟨t₂, d₂, u', v', hd₂, hv', hle'⟩⟩ :=
    exists_le_of_lens_surgeries (N := ⟨P, o⟩) hdef hT h0 h1 hLQ hMQ hPQ (by norm_num) hco e hL7
      (by rw [hM8, hL7]; exact (congrArg (· + 7) hP1).symm) (hP1.symm ▸ one_pos) (htower M hMQ)
      (htower _ hPQ) (fun s => hZ M s hMQ) (fun s => hZ _ s hPQ) (fun s => h2 M s hMQ)
      (fun s => h2 _ s hPQ)
  obtain rfl : t₁ = t := hsub.elim _ _
  obtain rfl : t₂ = t₁ := hsub.elim _ _
  obtain ⟨W, hW, hhandle, hu⟩ := hclasses M.reverse hMQ hM8 hMs
  obtain ⟨hSQ, hS1⟩ := isRationalHomologySphere_and_firstHomologyOrder_sphere
  refine ⟨M, hMQ, ⟨_, W, hSQ, ⟨Diffeomorph.refl (𝓡 3) _ ∞⟩, hW, hhandle, ?_, hu⟩,
    fun d hd => ⟨u, v, hv, ((hZ _ _ hPQ).unique hd hd₁).le.trans hle⟩,
    fun d hd => ⟨u', v', hv', ((h2 _ _ hPQ).unique hd hd₂).le.trans hle'⟩⟩
  rw [hS1, hM8]
  norm_num

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
