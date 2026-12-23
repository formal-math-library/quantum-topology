/-
The quantum representations of a moduli space with projectively flat Verlinde bundles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Representation
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Translate
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Unique
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Proofs.Laws
import Canon.QuantumRep.SUn.Representation.Proofs.Markings

/-!
# Moduli spaces with projectively flat Verlinde bundles

The properties of a prequantised moduli space from which its quantum representations are built:
smooth Verlinde bundles with one projectively flat connection given by operators of the heat
equation, no operators of first order, and lifts of the mapping classes. Then every such connection
is projectively flat, the mapping classes carry flat sections to flat sections, and this is the
quantum representation.

## Main definitions

* `FurtherTheory.Faithful.HasFlatVerlindeBundles`

## Main results

* `FurtherTheory.Faithful.HasFlatVerlindeBundles.hasSmoothFlatSections`
* `FurtherTheory.Faithful.HasFlatVerlindeBundles.isFlatSection_translate`
* `FurtherTheory.Faithful.HasFlatVerlindeBundles.exists_isQuantumRepresentation`
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u₀ u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- Operators that differ by a scalar on every Verlinde space have the same flat sections. -/
theorem isFlatSection_congr
    (hd : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ a : ℂ,
      ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t), ∀ p,
        u (c t) (markingVelocity c t) s p = u₀ (c t) (markingVelocity c t) s p + a * s p)
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsFlatSection k u₀ T) : Q.IsFlatSection k u T :=
  ⟨hT.1, hT.2.1, fun c hc t => by
    obtain ⟨b, hb⟩ := hT.2.2 c hc t
    obtain ⟨a, ha⟩ := hd c hc t
    refine ⟨b - a, fun p => (hb p).congr_deriv ?_⟩
    rw [ha _ (hT.1 (c t) (hc.1 t)).1]
    ring⟩

/-- **Flat sections pass through every vector** for all operators with the laws of the heat
equation, if some of them give a projectively flat connection and they are unique up to scalars. -/
theorem hasSmoothFlatSections
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    (hfr : HasSmoothFrames Q k) (C : TeichmullerCoordinates g N)
    (hu₀ : HasHeatLaws Q k u₀) (hflat : IsProjectivelyFlat Q k u₀)
    (hU : IsUniqueUpToScalars Q k) (hu : HasHeatLaws Q k u) :
    HasSmoothFlatSections Q k u := fun h hh s hs hne => by
  obtain ⟨T, hT, hTh, hTs⟩ := exists_isFlatSection hu₀.toIsConnectionForm hJ hfr hflat C
    (fun h h' e => complexStructure_congr Q e) hh hs hne
  exact ⟨T, isFlatSection_congr (hU u₀ u hu₀ hu) hT, hTh, hTs⟩

variable (Q) in
/-- A prequantised moduli space **has projectively flat Verlinde bundles** when the mapping classes
lift to its line bundle, its complex structures and Verlinde spaces depend smoothly on the point of
Teichmüller space, and at every level some operators with the laws of the heat equation give a
projectively flat connection and no operators of first order exist. -/
structure HasFlatVerlindeBundles : Prop where
  /-- the circle bundle over the irreducible connections is connected -/
  preconnectedSpace : PreconnectedSpace (IrrTotal Q)
  /-- the mapping classes lift to the line bundle -/
  nonempty_lift : ∀ α : SurfaceGroupExtension.centreAut g,
    Nonempty (Q.BundleLift fun m m' => m' = α • m)
  /-- the complex structures are differentiable in the marking -/
  differentiableAt : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
    DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t
  /-- the Verlinde bundles are smooth -/
  hasSmoothFrames : ∀ k, HasSmoothFrames Q k
  /-- some operators with the laws of the heat equation give a projectively flat connection -/
  exists_isProjectivelyFlat : ∀ k, ∃ u, HasHeatLaws Q k u ∧ IsProjectivelyFlat Q k u
  /-- the moduli space is rigid -/
  isRigid : ∀ k, IsRigid Q k

namespace HasFlatVerlindeBundles

variable (hQ : HasFlatVerlindeBundles Q)

include hQ

/-- The Verlinde spaces are finite dimensional. -/
theorem finiteDimensional (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : FiniteDimensional ℂ (Q.verlindeFibre k h hh) :=
  finiteDimensional_verlindeFibre_of_frames (hQ.hasSmoothFrames k) h hh

/-- **Hitchin's connection exists** at every level. -/
theorem exists_isProjectiveHitchinConnection (k : ℕ+) :
    ∃ u, Q.IsProjectiveHitchinConnection k u := by
  obtain ⟨u, hu, -⟩ := hQ.exists_isProjectivelyFlat k
  exact hu.exists_isProjectiveHitchinConnection

/-- **The connection of the projectivised bundle is flat**: flat sections pass through every
vector. -/
theorem hasSmoothFlatSections (hu : HasHeatLaws Q k u) :
    HasSmoothFlatSections Q k u := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨u₀, hu₀, hflat⟩ := hQ.exists_isProjectivelyFlat k
  exact Faithful.hasSmoothFlatSections hQ.differentiableAt (hQ.hasSmoothFrames k) C hu₀ hflat
    (hQ.isRigid k).isUniqueUpToScalars hu

/-- **The mapping classes carry flat sections to flat sections.** -/
theorem isFlatSection_translate (hu : HasHeatLaws Q k u)
    {α : SurfaceGroupExtension.centreAut g} (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsFlatSection k u T) :
    Q.IsFlatSection k u (Q.translate α Ψ T) :=
  Faithful.isFlatSection_translate Ψ
    (fun _ hc hc' t => exists_operator_lift_eq (hQ.isRigid k) hQ.differentiableAt hu Ψ hc hc' t) hT

/-- **The quantum representations exist.** -/
theorem exists_isQuantumRepresentation (hu : Q.IsProjectiveHitchinConnection k u) {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hμ : MarkingPreservesOrientation Sg.orientation μ) :
    ∃ ρ, Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates hg
  have := hQ.preconnectedSpace
  exact Faithful.exists_isQuantumRepresentation hg hn hμ hQ.nonempty_lift
    (exists_inducesExtensionAut Sg (by omega) hμ) hQ.differentiableAt
    (fun h h' e => complexStructure_congr Q e) (hQ.hasSmoothFrames k) C hu
    (fun h hh s hs hne => by
      obtain ⟨T, hT, hTh, -⟩ := hQ.hasSmoothFlatSections hu.hasHeatLaws h hh s hs hne
      exact ⟨T, hT, hTh⟩)
    fun α Ψ T hT => hQ.isFlatSection_translate hu.hasHeatLaws Ψ hT

end HasFlatVerlindeBundles

end FurtherTheory.Faithful

end
