/-
Cylinders over slices which are cut at other places or read backwards.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineMoved
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineTransposed
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm

/-!
# Translations of the cylinder over a slice

The signs of the operators over the cylinder multiply if it is cut.  It does not matter where it is
cut.  If the times of the end have the other sign, the pieces change their places.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.translations`: the translations of the cylinder.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.areKept_lines`: translations keep signs.
* `FurtherProofs.Orbifold.SliceDatum.areMoved_cuts`: the place of the first cut does not
  matter.
* `FurtherProofs.Orbifold.SliceDatum.areMoved_cuts_neg`: **ends which are read backwards**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (AreKept AreMoved BorderFunction ImaginaryForm IsOperatorClass Orients translate)
open FurtherProofs.PropertyP (lateTime_of_ge neckLeft neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.Orbifold

section Late

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- The cut-off on an end whose time is `s` up to a constant. -/
theorem IsEndSystem.neckLeft_lateTimeOn (h : IsEndSystem τ Φ) {k : κ} {s : M → ℝ}
    (hs : ∀ p ∈ (Φ k).map.source, s ((Φ k).map p) = (Φ k).sign * p.1 + 1)
    (hs' : ∀ x, 4 < s x → x ∈ (Φ k).map.target) {r : ℝ} (hr : 0 < r) (x : M) :
    neckLeft (lateTimeOn τ Φ {k} x / r - 1) = neckLeft ((s x - 4) / r - 1) := by
  have h0 {t : ℝ} (ht : t ≤ 0) : neckLeft (t / r - 1) = 1 :=
    neckLeft_eq_one (by linarith [div_nonpos_of_nonpos_of_nonneg ht hr.le])
  rcases le_or_gt (s x) 4 with h1 | h1
  · rw [h0 (sub_nonpos.2 h1), h0]
    by_contra! h2
    obtain ⟨_, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 h2
    rw [hs p (((Φ _).mem_source_map p).2 (by linarith))] at h1
    linarith
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
      ⟨_, (Φ k).map.map_target (hs' x h1), (Φ k).map.right_inv (hs' x h1)⟩
    rw [hs p hp] at h1 ⊢
    rw [h.lateTimeOn_map (S := {k}) rfl hp, lateTime_of_ge (by linarith)]
    ring_nf

end Late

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
  MetricFrame.areMoved_linePieces N.isIdentification (ImaginaryForm 4) hε a a'

/-- **Ends which are read backwards**: the pieces change their places. -/
theorem areMoved_cuts_neg (hε' : -ε * -ε = 1) (a : ℝ) :
    AreMoved atTop (fun r => (N.cuts ε hε a r).swap) (N.cuts (-ε) hε' a) N.translations :=
  MetricFrame.areMoved_linePieces_neg N.isIdentification (ImaginaryForm 4) hε hε' a

end SliceDatum

end FurtherProofs.Orbifold
