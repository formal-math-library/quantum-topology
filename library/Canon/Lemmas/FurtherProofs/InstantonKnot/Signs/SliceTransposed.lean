/-
Cylinders over slices which are cut at other places or read backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LateCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineTransposed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceLabels

/-!
# Translations of the cylinder over a slice

The signs of the operators over the cylinder multiply if it is cut.  It does not matter where it is
cut.  If the times of the end have the other sign, the pieces change their places.  The cylinder is
cut in the same way if it is a manifold with two ends.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.translations`: the translations of the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.areKept_lines`: translations keep signs.
* `FurtherProofs.InstantonKnot.SliceDatum.areMoved_cuts`: the place of the first cut does not
  matter.
* `FurtherProofs.InstantonKnot.SliceDatum.areMoved_cuts_neg`: **ends which are read backwards**.
* `FurtherProofs.InstantonKnot.SliceDatum.areMoved_pieces_left`,
  `FurtherProofs.InstantonKnot.SliceDatum.areMoved_pieces_right`: the cylinder as a manifold with
  two ends.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP (lateTime_of_ge neckLeft neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SliceDatum

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] (N : SliceDatum I)

omit [I.Boundaryless] in
private theorem isIdentification (c : ℝ) : N.bundle.cylinder.imaginaryForms.IsIdentification
    N.bundle.cylinder.imaginaryForms (translate N.Slice c) :=
  (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _

/-- The translations of the forms over the cylinder. -/
def translations : Set ((N.bundle.cylinder.imaginaryForms.jets ≃ₗᵢ[ℝ]
      N.bundle.cylinder.imaginaryForms.jets) ×
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃ₗᵢ[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) :=
  MetricFrame.translations N.isIdentification (ImaginaryForm 4)

variable {N} {ε : ℝ} {β₀ β₁ : N.ZeroTerm}

theorem lines_neg : N.lines (-ε) β₀ β₁ = N.lines ε β₁ β₀ := by
  have h (b : ℝ →ᵇ N.ZeroTerm) (β : N.ZeroTerm) {l l' : Filter ℝ} (hl : Tendsto Neg.neg l l') :
      Tendsto (fun t => b (ε * t)) l' (𝓝 β) → Tendsto (fun t => b (-ε * t)) l (𝓝 β) := fun hb =>
    (hb.comp hl).congr fun t => congrArg b (by ring)
  have h' (b : ℝ →ᵇ N.ZeroTerm) (β : N.ZeroTerm) {l l' : Filter ℝ} (hl : Tendsto Neg.neg l l') :
      Tendsto (fun t => b (-ε * t)) l' (𝓝 β) → Tendsto (fun t => b (ε * t)) l (𝓝 β) := fun hb =>
    (hb.comp hl).congr fun t => congrArg b (by ring)
  ext K
  exact exists_congr fun b => ⟨fun ⟨h₀, h₁, hK⟩ => ⟨h' b _ tendsto_neg_atBot_atTop h₁,
    h' b _ tendsto_neg_atTop_atBot h₀, hK⟩, fun ⟨h₀, h₁, hK⟩ =>
      ⟨h b _ tendsto_neg_atBot_atTop h₁, h b _ tendsto_neg_atTop_atBot h₀, hK⟩⟩

variable (hε : ε * ε = 1)

include hε in
/-- **Translations keep the signs** of the operators over the cylinder. -/
theorem areKept_lines {σ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (h : IsOperatorClass (N.lines ε β₀ β₁))
    (hσ : Orients (N.lines ε β₀ β₁) σ) : AreKept N.translations (N.lines ε β₀ β₁) σ := by
  rintro _ ⟨c, rfl⟩
  exact hσ.keepsSigns h (fun T hT => MetricBundle.moveLp_symm_comp_mem_lineOperators
      (Ψ := N.frame.cylinderEnd ε hε) N.isIdentification hT (c / 2))
    (fun u => (MetricFrame.End.moveJets_moveJets (Ψ := N.frame.cylinderEnd ε hε)
      N.isIdentification _ u).trans (congrArg (fun c => MetricFrame.End.moveJets
        (Ψ := N.frame.cylinderEnd ε hε) N.isIdentification c u) (add_halves c)))
    fun f => (MetricFrame.End.moveLp_moveLp (Ψ := N.frame.cylinderEnd ε hε) _ f).trans
      (congrArg (fun c => (N.frame.cylinderEnd ε hε).moveLp _ c f) (add_halves c))

/-- **The place of the first cut** does not matter. -/
theorem areMoved_cuts (a a' : ℝ) : AreMoved atTop (N.cuts ε hε a) (N.cuts ε hε a') N.translations :=
  MetricFrame.areMoved_linePieces _ _ hε a a'

/-- **Ends which are read backwards**: the pieces change their places. -/
theorem areMoved_cuts_neg (hε' : -ε * -ε = 1) (a : ℝ) :
    AreMoved atTop (fun r => (N.cuts ε hε a r).swap) (N.cuts (-ε) hε' a) N.translations :=
  MetricFrame.areMoved_linePieces_neg _ _ hε hε' a

omit [I.Boundaryless] in
private theorem mem_target_map {p : ℝ × N.Slice} (hp : 4 < ε * p.1) :
    p ∈ (N.cylinderEnd ε hε).map.target := by
  have h1 : (p.1 + -ε, p.2) ∈ (N.cylinderEnd ε hε).map.source :=
    ((N.cylinderEnd ε hε).mem_source_map _).2 (by
      show 0 < ε * (p.1 + -ε)
      linarith)
  have h2 : (N.cylinderEnd ε hε).map (p.1 + -ε, p.2) = p :=
    Prod.ext (neg_add_cancel_right p.1 ε) rfl
  exact h2 ▸ (N.cylinderEnd ε hε).map.map_source h1

/-- **The cylinder as a manifold with two ends** is cut in the same way at late times. -/
theorem areMoved_pieces_right (h : (1 : ℝ) * 1 = 1) (a : ℝ) :
    AreMoved atTop (N.cuts 1 h a) (N.cylinder.pieces (.inr 0)) N.translations := by
  refine MetricFrame.areMoved_linePieces_neck N.isIdentification _ h a (-2) (fun r p => ?_)
    (fun _ _ => rfl) fun r p => Prod.ext ?_ rfl
  · refine (N.cylinder.isEndSystem.neckLeft_lateTimeOn (s := fun p => 1 * p.1) (fun p _ => ?_)
      (fun _ => mem_target_map h) r.2 p).trans (congrArg _ ?_)
    · show 1 * (p.1 + 1) = 1 * p.1 + 1
      ring
    · ring
  · show p.1 + 1 * (2 * r + 3) + 1 = p.1 + 1 * (2 * r - 2 * -2)
    ring

/-- **The cylinder as a manifold with two ends** is cut in the same way at early times. -/
theorem areMoved_pieces_left (h : (-1 : ℝ) * -1 = 1) (a : ℝ) :
    AreMoved atTop (N.cuts (-1) h a) (N.cylinder.pieces (.inl 0)) N.translations := by
  refine MetricFrame.areMoved_linePieces_neck N.isIdentification _ h a (-2) (fun r p => ?_)
    (fun _ _ => rfl) fun r p => Prod.ext ?_ rfl
  · refine (N.cylinder.isEndSystem.neckLeft_lateTimeOn (s := fun p => -1 * p.1) (fun p _ => ?_)
      (fun _ => mem_target_map h) r.2 p).trans (congrArg _ ?_)
    · show -1 * (p.1 + -1) = -1 * p.1 + 1
      ring
    · ring
  · show p.1 + -1 * (2 * r + 3) + -1 = p.1 + -1 * (2 * r - 2 * -2)
    ring

end SliceDatum

end FurtherProofs.InstantonKnot
