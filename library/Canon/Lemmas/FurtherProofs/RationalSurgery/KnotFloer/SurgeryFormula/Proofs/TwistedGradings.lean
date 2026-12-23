/-
Gradings of the three pairs of a twisted system at the basepoint.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.KnotRigid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The gradings of a level

On the geometry of a surgery with coefficient `n / q ≠ 0` the three pairs of a twisted system
present rational homology spheres: the surgeries with coefficients `n / q` and `(n + q m) / q`
and the three-sphere.  So their periodic domains at the basepoint vanish and the index less twice
the multiplicity there is in each the difference of an integer function of the generators.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_twistedGradings`: the three functions.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
  FurtherProofs.RationalSurgery.FloerAnalysis.Diag HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The gradings** of the three pairs at the basepoint. -/
theorem exists_twistedGradings (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hz : T.IsZeroFramed) (hn : n ≠ 0) {c : ℝ} {m a : ℕ}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
      G.φ G.γ (G.δ c m a)) :
    ∃ (M₁ : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ shiftedFamily G.F G.φ G.γ)) → ℤ)
      (M₂ : ↥(torus (range ∘ G.F.lower) ∩
        torus (range ∘ fractionalFamily G.F (G.δ c m a))) → ℤ)
      (Me : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) → ℤ),
      (∀ x x' (φ' : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ shiftedFamily G.F G.φ G.γ)) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ G.F.lower) (range ∘ shiftedFamily G.F G.φ G.γ) φ' μ →
          IsClassMultiplicity (range ∘ G.F.lower) (range ∘ shiftedFamily G.F G.φ G.γ) G.p φ' k →
            M₁ x - M₁ x' = μ - 2 * k) ∧
      (∀ x x' (φ' : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ fractionalFamily G.F (G.δ c m a))) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m a)) φ' μ →
          IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m a)) G.p
              φ' k →
            M₂ x - M₂ x' = μ - 2 * k) ∧
      ∀ x x' (φ' : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ G.F.core)) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ' μ →
          IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.p φ' k →
            Me x - Me x' = μ - 2 * k := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hp := D.base_notMem G.picture G.gap
  have hn₂ : n + q * (m : ℤ) ≠ 0 := by
    have := abs_lt.1 D.slope_lt
    omega
  obtain ⟨Y₁, _, _, _, o₁, h₁⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n) (q := fun _ => (q : ℤ)) fun _ => D.first.strands.coprime.symm
  obtain ⟨Y₂, _, _, _, o₂, h₂⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.second.strands.coprime.symm
  have := h₁.1
  have := h₂.1
  have : LocallyPathConnectedSpace Y₁ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y₁
  have : LocallyPathConnectedSpace Y₂ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y₂
  have e₁ := D.isDiagramOf_first G.isCollar G.isTunnel G.isHandlebody G.oS_eq G.preserves hp h₁
  have e₂ := D.isDiagramOf_second G.isCollar G.isTunnel G.isHandlebody G.oS_eq G.preserves hp h₂
  have e₃ := D.isDiagramOf_cores G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves hp
  let pair := fun (i : Fin 4) (hi : (0 : Fin 4) ≠ i) => (D.quadruple G.p hp).pair 0 i hi
  have hsub : ∀ i hi, Subsingleton (Fin (pair i hi).k) := fun _ _ =>
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M₁, g₁⟩ := @PointedDiagram.exists_grading_of_periodic_null
    (pair 1 (by decide)) (⟨0, one_pos⟩ : Fin 1) (hsub _ _) fun f hf u hu =>
      PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull e₁ rfl
        (_root_.FloerAnalysis.Diag.isNull_of_isRationalHomologySphere
          (h₁.isRationalHomologySphere hz hn)) hf u hu
  obtain ⟨M₂, g₂⟩ := @PointedDiagram.exists_grading_of_periodic_null
    (pair 2 (by decide)) (⟨0, one_pos⟩ : Fin 1) (hsub _ _) fun f hf u hu =>
      PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull e₂ rfl
        (_root_.FloerAnalysis.Diag.isNull_of_isRationalHomologySphere
          (h₂.isRationalHomologySphere hz hn₂)) hf u hu
  obtain ⟨Me, g₃⟩ := @PointedDiagram.exists_grading_of_periodic_null
    (pair 3 (by decide)) (⟨0, one_pos⟩ : Fin 1) (hsub _ _) fun f hf u hu =>
      PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull e₃ rfl isNull_sphere_three hf u hu
  exact ⟨M₁, M₂, Me, fun x x' φ' μ k h h' => (g₁ x x' φ' μ k h h').symm,
    fun x x' φ' μ k h h' => (g₂ x x' φ' μ k h h').symm,
    fun x x' φ' μ k h h' => (g₃ x x' φ' μ k h h').symm⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
