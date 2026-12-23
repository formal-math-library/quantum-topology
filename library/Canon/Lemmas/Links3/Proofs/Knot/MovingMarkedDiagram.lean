import Canon.Lemmas.Links3.Knot.MarkedProjection
import Canon.Lemmas.Links3.Proofs.Knot.FibreAtlas
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Corners
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Diagram

/-!
# The marked diagram of a moving link

At a time of general position a moving link in an interval bundle over a surface draws a diagram
with marked pairs of corners (`Canon.SurfaceFamily.diagram`).  The official notion
`Published3.IsMarkedProjection` says when a diagram with marked corners is the projection of a link.
This is the case exactly when its marked corners belong to the marked pairs of the diagram drawn.

## Main results

* `Published3.Links.MovingMarkedDiagram.isMarkedProjection_iff`: the official diagrams of the link
  are those with the marked pairs of the diagram drawn.
* `Published3.Links.MovingMarkedDiagram.exists_isMarkedProjection`: there is one.
-/

noncomputable section

namespace Published3.Links.MovingMarkedDiagram

open Set
open scoped Manifold ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {p : M → F}

/-- The sign of a crossing does not depend on the speed at which the branches are run through. -/
theorem isPositiveCrossing_angle {o : Manifold.Orientation J M} {c d : ℝ → M} {s t : ℝ} :
    IsPositiveCrossing o I p c d (MarkedDiagram.angle s) (MarkedDiagram.angle t) ↔
      IsPositiveCrossing o I p (fun u => c (MarkedDiagram.angle u))
        (fun u => d (MarkedDiagram.angle u)) s t := by
  refine and_congr_right fun _ => exists_congr fun φ => exists_congr fun e => and_congr_right
    fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have h1 : ∀ (c : ℝ → M) (s : ℝ), deriv (e ∘ p ∘ fun u => c (MarkedDiagram.angle u)) s =
      (2 * π) • deriv (e ∘ p ∘ c) (MarkedDiagram.angle s) := fun c s =>
    deriv_comp_mul_left (2 * π) (e ∘ p ∘ c) s
  have h2 : ∀ u v : EuclideanSpace ℝ (Fin 2), Diagram.planeDet ((2 * π) • u) ((2 * π) • v) =
      (2 * π) ^ 2 * Diagram.planeDet u v := fun u v => by
    simp only [Diagram.planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h1, h1, h2, mul_assoc]
  exact (mul_pos_iff_of_pos_left (by positivity)).symm

variable [FiniteDimensional ℝ E'] [IsManifold I ∞ F] [T2Space F]
  {hM : Module.finrank ℝ E' = 3} {o : Canon.ManifoldOrientation J M}
  {A : Canon.FibreAtlas I J hM o p} {G : Canon.SurfaceFamily A} {τ : ℝ}

/-- A diagram with marked corners has the marked pairs of the diagram drawn exactly when it has the
same curves and its marked corners belong to the marked pairs. -/
theorem toPair_eq_diagram_iff (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ)
    (D : Diagram.MarkedDiagram I F G.numComponents) :
    MarkedDiagram.toPair D = G.diagram hτ h ↔
      (∀ i t, D i (MarkedDiagram.angle t) = G.shadow i (τ, t)) ∧
        ∀ a b : Fin G.numComponents × ℝ,
          (D a.1 (MarkedDiagram.angle a.2) = D b.1 (MarkedDiagram.angle b.2) ∧
            ¬ Canon.SameParam a b) ∧ (D.IsAhead a.1 (MarkedDiagram.angle a.2) ↔
              D.IsAhead b.1 (MarkedDiagram.angle b.2)) ↔ G.IsMarkedAt τ a b := by
  refine ⟨fun hD => ?_, fun hD => MarkedDiagram.pair_ext rfl hD.1 hD.2⟩
  have key : ∀ X : Canon.MarkedDiagram I F, MarkedDiagram.toPair D = X →
      ∀ hX : G.numComponents = X.numComponents,
        (∀ i t, D i (MarkedDiagram.angle t) = X.curve (Fin.cast hX i) t) ∧
          ∀ a b, (MarkedDiagram.toPair D).IsMarked a b ↔
            X.IsMarked (Fin.cast hX a.1, a.2) (Fin.cast hX b.1, b.2) := by
    rintro X rfl _
    exact ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  exact key _ hD rfl

/-- **The diagram drawn by a moving link** at a time of general position gives the official diagrams
of the link at that time: a diagram with marked corners is the projection of the link exactly when
its marked corners belong to the marked pairs of the diagram drawn. -/
theorem isMarkedProjection_iff (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ)
    {K : Knot.Link J M G.numComponents} (hK : ∀ i s, K i (2 * π * s) = G.curve i (τ, s))
    (D : Diagram.MarkedDiagram I F G.numComponents) :
    IsMarkedProjection D (Manifold.Orientation.ofOther o) p K ↔
      MarkedDiagram.toPair D = G.diagram hτ h := by
  obtain ⟨B, -⟩ := FibreAtlas.exists_intervalBundle A
  have hang : ∀ (i : Fin G.numComponents) (s : ℝ),
      K i s = G.curve i (τ, MarkedDiagram.turn s) := fun i s => by
    rw [← hK]
    exact congrArg (K i) (MarkedDiagram.angle_turn s).symm
  have hint : ∀ i s, J.IsInteriorPoint (K i s) := fun i s => by
    rw [hang]
    exact FibreAtlas.isInteriorPoint_of_proj A (A.mem_base _) (G.isInteriorPoint τ hτ i _)
  rw [Published3.isMarkedProjection_iff B hint, toPair_eq_diagram_iff]
  have hcurve : (∀ i s, p (K i s) = D i s) ↔
      ∀ i t, D i (MarkedDiagram.angle t) = G.shadow i (τ, t) :=
    ⟨fun h i t => (h i _).symm.trans (congrArg p (hK i t)), fun h i s => by
      rw [hang, ← MarkedDiagram.angle_turn s, h, MarkedDiagram.turn_angle]
      rfl⟩
  rw [hcurve]
  have hpos : ∀ a b, G.IsMarkedAt τ a b ↔ IsPositiveCrossing (Manifold.Orientation.ofOther o) I p
      (K a.1) (K b.1) (MarkedDiagram.angle a.2) (MarkedDiagram.angle b.2) := fun a b => by
    rw [FibreAtlas.isMarkedAt_iff hτ, isPositiveCrossing_angle]
    simp only [MarkedDiagram.angle, hK]
  refine and_congr_right fun hD => ⟨fun h1 a b => ?_, fun h1 i j s t hst hne => ?_⟩
  · rw [← MarkedDiagram.sameParam_angle]
    refine ⟨fun h2 => (hpos a b).2 ((h1 _ _ _ _ h2.1.1 h2.1.2).1 h2.2), fun h2 => ?_⟩
    have h3 : D a.1 (MarkedDiagram.angle a.2) = D b.1 (MarkedDiagram.angle b.2) := by
      rw [hD, hD]
      exact h2.1.1
    have h4 := mt MarkedDiagram.sameParam_angle.1 h2.1.2
    exact ⟨⟨h3, h4⟩, (h1 _ _ _ _ h3 h4).2 ((hpos a b).1 h2)⟩
  · have h2 := (h1 (i, MarkedDiagram.turn s) (j, MarkedDiagram.turn t)).trans (hpos _ _)
    simp only [← MarkedDiagram.sameParam_angle, MarkedDiagram.angle_turn] at h2
    exact (and_iff_right ⟨hst, hne⟩).symm.trans h2

/-- The link has an official diagram at every time of general position. -/
theorem exists_isMarkedProjection (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ)
    {K : Knot.Link J M G.numComponents} (hK : ∀ i s, K i (2 * π * s) = G.curve i (τ, s)) :
    ∃ D : Diagram.MarkedDiagram I F G.numComponents,
      IsMarkedProjection D (Manifold.Orientation.ofOther o) p K :=
  ⟨MarkedDiagram.ofPair (G.diagram hτ h),
    (isMarkedProjection_iff hτ h hK _).2 (MarkedDiagram.toPair_ofPair _)⟩

end Published3.Links.MovingMarkedDiagram
