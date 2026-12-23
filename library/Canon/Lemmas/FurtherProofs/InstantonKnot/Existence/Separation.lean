/-
A cylinder function that tells connections apart.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.SeparatingTrace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormDetection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.InvariantBump
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.ReadBounds

/-!
# A cylinder function that tells connections apart

A connection without parallel section is determined, up to gauge transformations of determinant
one, by the real parts of its transports round the loops off the curve.  Hence a cylinder function
on thin solid tori round finitely many loops is zero near such a connection and one near finitely
many connections in other classes.

## Main results

* `FurtherProofs.InstantonKnot.exists_re_curveTransport_ne`: loops tell connections apart.
* `FurtherProofs.InstantonKnot.exists_cylinderDatum_separating`: the cylinder function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb
open FarTopology.InstantonClosed (IsFlatPath curveTransport exists_gauge_of_re_transport_eq)
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] {θ : M → ℂ} {w : Set M}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {P : BifoldBundle A}

/-- **Loops tell connections apart.**  A connection without parallel section and a connection in
another class have transports with different real parts round some loop off the curve. -/
theorem exists_re_curveTransport_ne (hw : IsClosed w) (hwθ : IsTransverseCurve (𝓡 3) θ w)
    {L : SpinLift P (offCurve hw)} (σ : LiftFrame L) {B B' : FrameOneForm A} (hB : P.IsConnection B)
    (hirr : HasNoParallel P B) (hB' : P.IsConnection B')
    (hne : ∀ τ, P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B B')
    (x₀ : offCurve hw) : ∃ c, IsFlatPath x₀ x₀ c ∧
      (curveTransport (openFrame e (offCurve hw)) (σ.form e B') c 1).re ≠
        (curveTransport (openFrame e (offCurve hw)) (σ.form e B) c 1).re := by
  have := preconnectedSpace_offCurve hw hwθ
  by_contra! h
  obtain ⟨u, hu, heq⟩ := exists_gauge_of_re_transport_eq (openFrame e (offCurve hw))
    (isConnection_form e σ hB) (isIrreducible_form e hw σ hwθ hB hirr) (isConnection_form e σ hB')
    x₀ h
  obtain ⟨τ, hτ, hc, hL⟩ := exists_isBundleIso_of_gaugeTransform e hw σ hwθ hB hB' hu heq
  exact hne τ hτ hL hc

include e in
/-- Cylinder functions tell connections apart, with loops that take their holonomy in the lift. -/
theorem exists_markedDatum_separating [CompactSpace M] (g : BifoldMetric A)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) {L : SpinLift P (univ \ (∅ ∪ w))} {ι : Type*} [Finite ι]
    {B₀ : FrameOneForm A} {B : ι → FrameOneForm A} (hB₀ : P.IsConnection B₀)
    (hirr : HasNoParallel P B₀) (hB : ∀ k, P.IsConnection (B k))
    (hne : ∀ k τ, P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B₀ (B k)) :
    ∃ D : CylinderDatum A univ w, (∀ k, D.marked k = true) ∧ ∃ ε > 0, ∀ B', P.IsConnection B' →
      ((∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
          ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • (B' i x μ - B₀ i x μ)‖ ≤ ε) →
        D.eval L B' = 0) ∧
      ∀ k, (∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
          ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • (B' i x μ - B k i x μ)‖ ≤ ε) →
        D.eval L B' = 1 := by
  obtain ⟨hw, hstr⟩ := isClosed_and_isLocallyStraight hwθ
  obtain ⟨σ⟩ := nonempty_liftFrame (U := offCurve hw) L
  obtain ⟨m, hm⟩ := (Official.dense_compl hstr).nonempty
  choose c hc hre using fun k =>
    exists_re_curveTransport_ne e hw hwθ σ hB₀ hirr (hB k) (hne k) ⟨m, (mem_offCurve hw).2 hm⟩
  let T : FrameOneForm A → (ℝ → offCurve hw) → ℍ[ℝ] := fun B' c =>
    curveTransport (openFrame e (offCurve hw)) (σ.form e B') c 1
  let f := Finite.equivFin ι
  obtain ⟨h, hh, hinv, h0, h1⟩ := exists_invariant_separating
    (fun j => T B₀ (c (f.symm j))) (fun k j => T (B (f.symm k)) (c (f.symm j)))
    fun k => hre (f.symm k)
  obtain ⟨D, hDm, -, -, hD⟩ := exists_seq_cylinderDatum e σ (fun j => hc (f.symm j)) hh hinv
  obtain ⟨ε₀, hε₀, h2⟩ := hD B₀ hB₀ h0
  choose ε hε h4 using fun k => hD (B (f.symm k)) (hB _) (h1 k)
  obtain ⟨n, h2, h4⟩ := (h2.and (eventually_all.2 h4)).exists
  obtain ⟨K, hK, hread⟩ := exists_norm_read_le_of_gram e (U := offCurve hw) (L := L) σ g
  have hsmall : ∀ {r : ℝ}, 0 < r → ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * δ ≤ r := fun hr =>
    (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually_le_const hr).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0, hδk⟩ := (eventually_mem_nhdsWithin.and ((hsmall hε₀).and
    (eventually_all.2 fun k => hsmall (hε k)))).exists
  refine ⟨D n, hDm n, δ, hδ, fun B' hB' => ⟨fun h => h2 B' hB' fun a u =>
    (hread _ (GaugeAnalysis.isOneForm_sub hB' hB₀) δ (le_of_lt hδ) h a u).trans hδ0, fun k h =>
      h4 (f k) B' hB' fun a u => (hread _ (GaugeAnalysis.isOneForm_sub hB' (hB _)) δ (le_of_lt hδ) ?_
        a u).trans (hδk (f k))⟩⟩
  rw [f.symm_apply_apply]
  exact h

include e in
/-- **Cylinder functions tell connections apart.**  For a connection `B₀` without parallel section
and finitely many connections to which no gauge transformation of determinant one carries it, there
is a cylinder function that is zero near `B₀` and one near the others. -/
theorem exists_cylinderDatum_separating [CompactSpace M] (g : BifoldMetric A)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) {L : SpinLift P (univ \ (∅ ∪ w))} {ι : Type*} [Finite ι]
    {B₀ : FrameOneForm A} {B : ι → FrameOneForm A} (hB₀ : P.IsConnection B₀)
    (hirr : HasNoParallel P B₀) (hB : ∀ k, P.IsConnection (B k))
    (hne : ∀ k τ, P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B₀ (B k)) :
    ∃ D : CylinderDatum A univ w, ∃ ε > 0, ∀ B', P.IsConnection B' →
      ((∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
          ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • (B' i x μ - B₀ i x μ)‖ ≤ ε) →
        D.eval L B' = 0) ∧
      ∀ k, (∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
          ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • (B' i x μ - B k i x μ)‖ ≤ ε) →
        D.eval L B' = 1 :=
  let ⟨D, _, hD⟩ := exists_markedDatum_separating e g hwθ hB₀ hirr hB hne
  ⟨D, hD⟩

end FurtherProofs.InstantonKnot
