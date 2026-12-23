/-
The 2-handlebody of a framed link: existence and uniqueness, with the construction written out.
-/
import Canon.Lemmas.Kirby.SlideHandlebody.PushedHandlebody
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Existence
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Unique

/-!
# The 2-handlebody of a framed link as one manifold

Every framed link has a 2-handlebody `X`, which is the ball with a 2-handle attached along each
component of a tube with the framings, the corners rounded smoothly; and the manifolds built in
this way are exactly those diffeomorphic to `X`, with orientations.
-/

open Metric Set Function Filter
open scoped Manifold ContDiff Topology

namespace Kirby

variable {n : ℕ}

/-- In the data of a 2-handlebody with smooth corners it is enough that the maps are those of the
ball and of the handles, are smooth up to the boundary and keep the orientation. -/
theorem isSmoothTwoHandlebodyData_iff
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] {o : Manifold.Orientation I W} {T : Knot.Tube K}
    {φ : Trace (attachingMap T) ≃ₜ W} {g : EuclideanSpace ℝ (Fin 4) → W}
    {h : Fin n → EuclideanSpace ℝ (Fin 4) → W} :
    IsSmoothTwoHandlebodyData o T φ g h ↔
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        g p = φ (Trace.ball (attachingMap T) p)) ∧
      (∀ i (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
        h i (DualHandles.handlePoint (q.1, q.2)) = φ (Trace.handle (attachingMap T) i q)) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p) ∧
      (∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ∀ᶠ p in 𝓝[closedBall 0 1] (DualHandles.handlePoint q),
          IsLocalDiffeomorphWithinAt I (h i) (closedBall 0 1) p ∧
            Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p)) ∧
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.Orientation.euclidean 4).PreservesAt o g p := by
  refine ⟨fun ⟨⟨hg, hη, _, _, hor⟩, hgs, hhs⟩ => ⟨hg, hη, hgs, hhs, hor⟩,
    fun ⟨hg, hη, hgs, hhs, hor⟩ =>
      ⟨⟨hg, hη, fun p hp => hgs p hp.1, fun i q hq => ?_, hor⟩, hgs, hhs⟩⟩
  have hB : MapsTo DualHandles.handlePoint (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
      (closedBall 0 1) := fun x hx => mem_closedBall_zero_iff.2
    (DualHandles.norm_handlePoint_le (mem_closedBall_zero_iff.1 hx.1)
      (mem_closedBall_zero_iff.1 hx.2))
  obtain ⟨hd, hb⟩ := DualHandles.contDiffAt_and_bijective_handlePoint
    (mem_closedBall_zero_iff.1 hq.1.1) (mem_closedBall_zero_iff.1 hq.1.2)
    fun e => hq.2 ⟨mem_sphere_zero_iff_norm.2 e.1, mem_sphere_zero_iff_norm.2 e.2⟩
  exact ((hhs i q hq.1).self_of_nhdsWithin (hB hq.1)).1.comp_contDiffAt hd hb
    (mem_of_superset self_mem_nhdsWithin hB) .rfl rfl

/-- **Every framed link `L` has one 4-manifold `X`.**  The oriented manifolds diffeomorphic to `X`
are exactly the balls with a 2-handle `D² × D²` attached along each component of a tube `T` of `L`
with the framings of `L`, the corners rounded: the map `g` of the ball is smooth up to the boundary,
and the map of the handle `i` is `h i` after `handlePoint`, the coordinates of the 2-handle next to
a solid ring `S¹ × D³` in the unit ball of `ℂ²`, where `h i` is a chart of the manifold. -/
theorem IsTwoHandlebody.exists_unique_handlebody
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X), IsTwoHandlebody L X o ∧
      ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] (o' : Manifold.Orientation (𝓡∂ 4) W), o.Diffeomorphic o' ↔
          ∃ (T : Knot.Tube L.toLink) (φ : Trace (attachingMap T) ≃ₜ W)
            (g : EuclideanSpace ℝ (Fin 4) → W) (h : Fin n → EuclideanSpace ℝ (Fin 4) → W),
            (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
            (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
              g p = φ (Trace.ball (attachingMap T) p)) ∧
            (∀ i (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
              h i (DualHandles.handlePoint (q.1, q.2)) = φ (Trace.handle (attachingMap T) i q)) ∧
            (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
              IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) p) ∧
            (∀ i, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
              ∀ᶠ p in 𝓝[closedBall 0 1] (DualHandles.handlePoint q),
                IsLocalDiffeomorphWithinAt (𝓡∂ 4) (h i) (closedBall 0 1) p ∧
                  Filter.map (h i) (𝓝[closedBall 0 1] p) = 𝓝 (h i p)) ∧
            ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
              (Manifold.Orientation.euclidean 4).PreservesAt o' g p := by
  obtain ⟨X, _, _, _, o, hX⟩ := exists_isSmoothTwoHandlebody L
  refine ⟨X, _, _, ‹_›, o, hX.isTwoHandlebody, fun W _ _ _ o' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨-, T, hlk, φ, g, h, hd⟩ := hX.of_diffeomorphic h
    exact ⟨T, φ, g, h, hlk, isSmoothTwoHandlebodyData_iff.1 hd⟩
  · rintro ⟨T, φ, g, h, hlk, hd⟩
    exact hX.orientedDiffeomorphic ⟨‹_›, T, hlk, φ, g, h, isSmoothTwoHandlebodyData_iff.2 hd⟩

end Kirby
