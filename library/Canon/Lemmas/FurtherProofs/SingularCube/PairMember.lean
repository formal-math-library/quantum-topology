/-
The official orbifolds of a pair of vertices of a cube of resolutions, with families of equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Transport.Orientations
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndReading
import Canon.Lemmas.FurtherProofs.SingularCube.LastTimes
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTimes
import Canon.Lemmas.FurtherProofs.SingularCube.PairOrbifold
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyReading

/-!
# The singular connections of a pair of vertices

Between two vertices of a cube of resolutions the pieces of the cobordism are moved in time.  For
each translation of the pieces the singular connections live on an orbifold with a bundle.  The
equations there correspond to those over the part of the orbifold of all changes between two links.

## Main definition

* `FurtherProofs.SingularCube.PairMember S₁ S₀ h f χ ψ W Q τ`: the singular connections for the
  translation `τ`, with their equations.
-/

open Set SingularInstanton TranslationFamily Manifold
open scoped Quaternion Manifold
open Metric (sphere)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} (S₁ : VertexSlice X K₁ v)
  (S₀ : VertexSlice X K₀ u) (h : u < v) (f : (P.Crossing → ℝ) → ℝ → Form → ℝ)
  (χ ψ : P.Crossing → ℍ[ℝ] → ℝ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  (W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit))
  (Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u)))))
  (τ : parameterSpace (differing v u))

/-- **The singular connections over the cobordism between two vertices**, for the translation `τ` of
the pieces, with a family of equations which is isomorphic to the family `Q` over another orbifold
with a bundle.  Near `τ` it is the official family, with the functions `f` of the connections on the
static slices. -/
structure PairMember where
  /-- The orbifold structure on `ℝ × S³`. -/
  cone : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  [measurableSpace : MeasurableSpace (ConeManifold cone)]
  [borelSpace : BorelSpace (ConeManifold cone)]
  /-- The metric. -/
  frame : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold cone) 4
  /-- The bundle of the singular connections. -/
  bundle : QuaternionBundle frame
  /-- The ends. -/
  ends : bundle.Cobordism (fun _ : Fin 1 => S₁.datum) fun _ : Fin 1 => S₀.datum
  /-- The frames over the complement of surface and sheet. -/
  matrix : Gram4
  /-- The family of equations. -/
  family : Family bundle (Times (changes (embed (raise _ v)) (embed (raise _ u))))
  /-- The times for each parameter. -/
  time : Times (changes (embed (raise _ v)) (embed (raise _ u))) → ConeManifold cone → ℝ
  /-- The equations of the two families correspond. -/
  iso : (family.problem fun _ _ => ()).Isomorphism (Q.problem fun _ _ => ())
  isStructureOf : IsStructureOf cone
    (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ) (pairMetrics X h τ)
  isCobordism : IsCobordism (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ) matrix
    bundle fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)
  /-- The ends begin before the first piece and after the last one. -/
  isReadAt₁ : QuaternionBundle.Ends.IsReadAt ends (.inl 0) (pairSlices X h τ) matrix
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (X.ball v).arcLink.complement S₁.matrix S₁.point (-lastTime (differing v u) (-τ))
  isReadAt₀ : QuaternionBundle.Ends.IsReadAt ends (.inr 0) (pairSlices X h τ) matrix
    (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (X.ball u).arcLink.complement S₀.matrix S₀.point (lastTime (differing v u) τ + 1)
  isCylindrical : family.IsCylindrical ends
  isFamilyReading : IsFamilyReading (pairSlices X h) (pairMetrics X h)
    (staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u f)
    χ τ (fun q : ConeManifold cone => (q.1, toQuaternion q.2)) (pieceTimes h.le) family time
  field_mem_iff (A) (x₁ : S₁.datum.CriticalClass) (x₀ : S₀.datum.CriticalClass) :
    iso.field A ∈ W.withLimits (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀) ↔
      A ∈ ends.between (fun _ => x₁) fun _ => x₀
  exists_isTurned {σ : ∀ x, Q.Signs (W.withLimits x)} :
    W.IsCoherent (Sum.elim (fun _ => 0) fun _ => 0)
      (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).degree)
      (fun e => (Sum.elim (fun _ : Unit => K₁) (fun _ : Unit => K₀) e).signs) Q σ →
    ∃ σ' : ∀ x, family.Signs (QuaternionBundle.Ends.withLimits ends x),
      QuaternionBundle.Ends.IsCoherent ends (Sum.elim (fun _ => 0) fun _ => 0) (fun
        | .inl _ => fun s => K₁.degree (S₁.classes s)
        | .inr _ => fun s => K₀.degree (S₀.classes s)) (fun
        | .inl _ => S₁.signs
        | .inr _ => S₀.signs) family σ' ∧
      ∀ x₁ x₀, iso.IsTurned (σ' fun
        | .inl _ => x₁
        | .inr _ => x₀) (σ (limits (fun _ => S₁.classes x₁) fun _ => S₀.classes x₀)) 1

end FurtherProofs.SingularCube
