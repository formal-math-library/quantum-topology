/-
The 0-trace of a knot: existence and uniqueness, with the construction written out.
-/
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Model
import Canon.Lemmas.Kirby.SmoothZeroTrace.Unique
import Canon.Lemmas.Kirby.SmoothZeroTraceExistence

/-!
# The 0-trace of a knot as one manifold

Every knot has a 0-trace `X`, which is the ball with a 2-handle attached along a tube of the knot
with unlinked parallels, the corner rounded smoothly; and the manifolds built in this way are
exactly those diffeomorphic to `X`, with orientations.
-/

open Metric Set Function Filter
open scoped Manifold ContDiff Topology

namespace Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- In the data of a 0-trace with a smooth corner it is enough that the two maps are those of the
ball and of the handle, are smooth up to the boundary and keep the orientation. -/
theorem isSmoothZeroTraceData_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W} {T : Knot.Tube K}
    {φ : Trace (attachingMap T) ≃ₜ W} {g h : EuclideanSpace ℝ (Fin 4) → W} :
    IsSmoothZeroTraceData o T φ g h ↔
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        g p = φ (Trace.ball (attachingMap T) p)) ∧
      (∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
        h (DualHandles.handlePoint (q.1, q.2)) = φ (Trace.handle (attachingMap T) 0 q)) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ∀ᶠ p in 𝓝[closedBall 0 1] (DualHandles.handlePoint q),
          IsLocalDiffeomorphWithinAt I h (closedBall 0 1) p ∧
            Filter.map h (𝓝[closedBall 0 1] p) = 𝓝 (h p)) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.Orientation.euclidean 4).PreservesAt o g p := by
  have h1 := isSmoothTwoHandlebodyData_iff (o := o) (T := T) (φ := φ) (g := g) (h := fun _ => h)
  simpa only [isSmoothTwoHandlebodyData_fin_one, Fin.forall_fin_one] using h1

/-- **Every knot `K` has one 0-trace `X`.**  The oriented manifolds diffeomorphic to `X` are exactly
the balls with a 2-handle `D² × D²` attached along a tube `T` of `K` of framing zero, the corner
rounded: the map `g` of the ball is smooth up to the boundary, and the map of the handle is `h`
after `handlePoint`, the coordinates of the 2-handle next to a solid ring `S¹ × D³` in the unit
ball of `ℂ²`, where `h` is a chart of the manifold. -/
theorem IsZeroTrace.exists_unique_model
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X), IsZeroTrace K X o ∧
      ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] (o' : Manifold.Orientation (𝓡∂ 4) W), o.Diffeomorphic o' ↔
          ∃ (T : Knot.Tube K) (φ : Trace (attachingMap T) ≃ₜ W)
            (g h : EuclideanSpace ℝ (Fin 4) → W),
            (T.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
            (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
              g p = φ (Trace.ball (attachingMap T) p)) ∧
            (∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
              h (DualHandles.handlePoint (q.1, q.2)) = φ (Trace.handle (attachingMap T) 0 q)) ∧
            (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
              IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) p) ∧
            (∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
              ∀ᶠ p in 𝓝[closedBall 0 1] (DualHandles.handlePoint q),
                IsLocalDiffeomorphWithinAt (𝓡∂ 4) h (closedBall 0 1) p ∧
                  Filter.map h (𝓝[closedBall 0 1] p) = 𝓝 (h p)) ∧
            ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
              (Manifold.Orientation.euclidean 4).PreservesAt o' g p := by
  obtain ⟨X, _, _, _, o, hX⟩ := exists_isSmoothZeroTrace K
  refine ⟨X, _, _, ‹_›, o, hX.isZeroTrace, fun W _ _ _ o' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨-, T, hlk, φ, g, h, hd⟩ := hX.of_diffeomorphic h
    exact ⟨T, φ, g, h, hlk, isSmoothZeroTraceData_iff.1 hd⟩
  · rintro ⟨T, φ, g, h, hlk, hd⟩
    exact hX.orientedDiffeomorphic ⟨‹_›, T, hlk, φ, g, h, isSmoothZeroTraceData_iff.2 hd⟩

end Kirby
