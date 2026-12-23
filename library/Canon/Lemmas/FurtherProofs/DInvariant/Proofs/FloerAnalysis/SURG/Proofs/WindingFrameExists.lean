import Canon.Lemmas.FloerAnalysis.INV.MovedDiagram
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TubeFrame

/-!
# Existence of winding frames

A knot in the three-sphere with a zero-framed tube that preserves orientation has a frame for
winding diagrams: its cores present the knot, for all numbers of turns its winding family
presents the surgery with coefficient one more than the turns, and it has far data beside the
meridian that its thin bands do not meet.  No non-constant holomorphic sphere passes through a
generator of the knot's diagram: the frame is carried to a complex structure that is generic for
its finitely many crossings.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

/-- A tube frame read on another Riemann surface of the same smooth surface. -/
theorem IsTubeFrame.transport {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {t : ℕ} {φ : Fin t → E3 → Y}
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {ι : S → Y}
    {ι' : S' → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
    (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (he : ι' ∘ e = ι) :
    IsTubeFrame T φ ι' (F.transport e hpos) a₀ δ₀ σ := by
  have hc : ∀ c : Circle → S, ι' '' range (⇑e ∘ c) = ι '' range c := fun c => by
    rw [range_comp, ← image_comp, he]
  refine ⟨W.index_eq, W.pos, W.le_one, W.band_notMem_feet, W.parallel_notMem_feet,
    W.contDiff_angle, W.angle_add_two_pi, W.angle_zero, fun p hp => ?_, ?_, fun j => ?_,
    fun i => ?_⟩
  · exact (congrFun he _).trans (W.level_band p hp)
  · exact (congrArg range (funext fun u => congrFun he (F.long u))).trans W.level_long
  · exact (hc (graphCircle (F.band j) 0)).trans (W.level_core j)
  · exact (hc (F.lower i)).symm ▸ W.lower_disc i

/-- In the triple with `w` the lower circles and the winding family are a diagram of the manifold
that they present with `z`. -/
theorem WindingFrame.isDiagramOf_tripleW {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (F : WindingFrame S d) (a b : ℕ) {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    (h : ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) :
    ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o :=
  INV.isDiagramOf_moveBasepoints h (w' := fun _ => F.wPoint)
    fun _ => F.mem_connectedComponentIn_zPoint a b

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
