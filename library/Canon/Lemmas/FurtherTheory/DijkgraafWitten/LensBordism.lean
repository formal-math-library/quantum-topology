import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.LensSpace
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists

/-!
# The lens space `L(4, 1)` as a triangulated bordism

The lens space `L(4, 1)` with the orientation of the 3-sphere is a bordism from the empty surface to
itself.  It has triangulations, and for each of them the Dijkgraaf–Witten state sum of the cocycle
`i ^ (a * ⌊(b + c) / 4⌋)` is `(1 + i) / 2`.

* `FurtherTheory.LensFourOne.bordism`
* `FurtherTheory.LensFourOne.nonempty_triangulation`
* `FurtherTheory.LensFourOne.dijkgraafWitten_eq`
-/

open AlgebraicTopology FiniteGauge Manifold3 Metric DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LensFourOne

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The lens space `L(4, 1)` as a bordism from the empty surface to itself. -/
def bordism : BordismB (BordismB.ClosedOrientedManifold.empty 2)
    (BordismB.ClosedOrientedManifold.empty 2) :=
  have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
  have : IsManifold (𝓡∂ (2 + 1)) ∞ (Manifold.OverHalfSpace 3 Lens) :=
    inferInstanceAs (IsManifold (𝓡∂ 3) ∞ (Manifold.OverHalfSpace 3 Lens))
  .ofClosed (Manifold.OverHalfSpace 3 Lens)
    (Manifold.OverHalfSpace.orientation 3 (SphereQuotient.orientation Quaternion.quarterSubgroup))

instance connectedSpace_bordism : ConnectedSpace bordism.carrier :=
  inferInstanceAs (ConnectedSpace Lens)

/-- The Dijkgraaf–Witten invariant of the bordism. -/
theorem isDijkgraafWittenInvariant₃_bordism_iff (z : ℂ) :
    IsDijkgraafWittenInvariant₃ cocycle isMulCocycle₃_cocycle bordism.orientation z ↔
      z = (1 + Complex.I) / 2 := by
  have h : IsDijkgraafWittenInvariant₃ cocycle isMulCocycle₃_cocycle bordism.orientation
      ((1 + Complex.I) / 2) :=
    ((isDijkgraafWittenInvariant₃_iff _).2 rfl).overHalfSpace
  have h3 (z : ℂ) := isDijkgraafWittenInvariant_iff_three (α := fun g => cocycle (g 0) (g 1) (g 2))
    (hα := isMulCocycle₃_cocycle.isMulCocycleOf) bordism.orientation z
  exact ⟨fun hz => ((h3 z).2 hz).unique ((h3 _).2 h), fun hz => hz ▸ h⟩

/-- **The state sum of a triangulation** of the lens space. -/
theorem dijkgraafWitten_eq {τ₁ τ₂ : OrderedTriangulation (BordismB.ClosedOrientedManifold.empty 2)}
    (t : BordismTriangulation bordism τ₁ τ₂) (o : t.toTriangulation.Orientation 3)
    (ho : o.sign = t.sign) :
    t.toTriangulation.dijkgraafWitten o cocycle = (1 + Complex.I) / 2 := by
  rw [dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ _ _ isMulCocycle₃_cocycle,
    ← isDijkgraafWittenInvariant₃_bordism_iff]
  refine isDijkgraafWittenInvariant₃_twistedPartitionFunction_of_bordism isMulCocycle₃_cocycle
    bordism o ?_
  have := t.isFundamentalCycle
  rwa [← ho] at this

/-- The lens space has a triangulation. -/
theorem nonempty_triangulation : Nonempty (BordismTriangulation bordism
    (EmptyModel.triangulation _) (EmptyModel.triangulation _)) := by
  have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
  obtain ⟨T, hT⟩ := SmoothTriangulation.exists_isOfClass_one (𝓡 3) Lens
  obtain ⟨T', hT'⟩ : ∃ T' : TriangulationB bordism.carrier, T'.IsOfClass (𝓡∂ (2 + 1)) 1 :=
    ⟨_, hT.map_diffeomorph (Manifold.OverHalfSpace.diffeomorph 3 Lens ∞)⟩
  have : BoundarylessManifold (𝓡∂ (2 + 1)) bordism.carrier :=
    inferInstanceAs (BoundarylessManifold (𝓡∂ 3) (Manifold.OverHalfSpace 3 Lens))
  obtain ⟨oT, hoT⟩ := hT'.exists_orientation_isFundamental bordism.orientation
    finrank_euclideanSpace_fin
  exact ⟨BordismStateSum.ofClosed T' hT' oT.sign (oT.isFundamentalCycle_singularChain_iff.2 hoT)⟩

end FurtherTheory.LensFourOne

end
