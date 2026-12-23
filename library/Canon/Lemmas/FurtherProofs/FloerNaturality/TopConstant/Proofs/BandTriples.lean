/-
Short steps make unital triples.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.IsotopyModels
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.CircleSets
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ModelTriples

/-!
# Unital triples of short steps

Circles and a short step of them make a unital triple with every family for which a finite witness
avoids the bands of the step: the first top corner of the model of the step is the top of two waves,
whose degree is half the number of circles.

## Main results

* `FurtherProofs.FloerNaturality.isBlock_bandQuadruple`: the families of the model of a step.
* `FurtherProofs.FloerNaturality.isUnitalTriple_of_bands`: the triple.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Manifold3 FloerTheory.AbsoluteGrading FloerAnalysis.Isotopy
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}

section Model

variable {z : Finset D.Surface} {u u' : ℝ × ℝ} (h : IsBandModel D z Q G ![0, u, u'])

/-- The families of the model of a short step. -/
theorem areFamilies_bandQuadruple : AreFamilies D (bandQuadruple h).curve :=
  ⟨by norm_num, fun i => by
    cases i using Fin.cases with
    | zero => exact isDiagramFamily_lower D
    | succ l => exact h.isDiagramFamily l, (bandQuadruple h).transverse,
    fun _ _ _ => circleSet_inter_eq_empty _⟩

/-- **The model of a short step is a block** when the lower circles are joined to the cores. -/
theorem isBlock_bandQuadruple (hk : D.k = 1)
    (hj : MOV.SystemsJoined (range D.w) D.lower (bandCurve G 0)) : IsBlock (bandQuadruple h) := by
  have hl : ∀ l, MOV.SystemsJoined (range D.w) D.lower (bandCurve G (![0, u, u'] l)) := fun l =>
    hj.trans (.single ⟨(isDiagramFamily_iff_isSystem hk).1 h.core,
      (isDiagramFamily_iff_isSystem hk).1 (h.isDiagramFamily l), .inl (isSmoothCircleIsotopy_mono
        (h.isotopy l) (subset_union_left.trans subset_union_left))⟩)
  have hjoin : ∀ i, MOV.SystemsJoined (range D.w) D.lower ((bandQuadruple h).curve i) :=
    Fin.cases (.refl _ _) hl
  exact ⟨hk, isAdmissible_bandQuadruple h, fun i j => (hjoin i).symm.trans (hjoin j)⟩

end Model

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {δ : PointedDegree} (hδ : IsMoveDegree δ)
  (hδ' : HasProductDegree δ)

include hδ hδ'

/-- **A short step makes a unital triple** with every family for which a finite witness avoids its
bands. -/
theorem isUnitalTriple_of_bands (hk : D.k = 1) {c c' : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses D.lower c)
    (hx' : CurveFamily.Crosses D.lower c') (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c) (hG : IsBandFamily (range D.w ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower)
    (hj : MOV.SystemsJoined (range D.w) D.lower c) : IsUnitalTriple δ D D.lower c c' := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hz : ∀ p ∈ (∅ : Finset D.Surface), p ∉ circleSet D.lower := by simp
  have hG' : IsBandFamily (range D.w ∪ ↑(∅ : Finset D.Surface) ∪ Q) G := by simpa using hG
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel hc hc' hx hx' hQ hwit hG' h0 hr hr1 h1 hoff
  obtain ⟨η, hC, hη⟩ := ((eventually_bandComputations_of_fredholm hp hp' (fun _ Δ _ _ _ h₁ h₂ h₃ =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' h₁ h₂ h₃ 1) D ∅ Q G r φ η₀ hr hη₀ hφ
    hz hb).and (Ioo_mem_nhdsGT hη₀)).exists
  set h := hb η hη
  obtain ⟨Δ⟩ := MultiDiagram.nonempty_multiAnalyticData (bandQuadruple h)
  obtain ⟨O, hq⟩ := (hC hη).exists_quadrupleModel hz Δ
  have e0 : range (range ∘ bandCurve G 0) = range (range ∘ c) := congrArg range (funext fun i =>
    (hG.range_bandCurve_zero i).trans (h0 i).symm)
  have e1 : range (range ∘ bandCurve G (r, 0)) = range (range ∘ c') := congrArg range (funext
    fun i => (hG.range_bandCurve _ i).trans ((congrArg range (by simp [wave])).trans (h1 i).symm))
  have hB := isBlock_bandQuadruple h hk (hj.trans (systemsJoined_of_range_eq hk hc h.core e0))
  -- the first top corner has the highest degree
  have hbw : IsBandFamily (range D.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (.inl hp')⟩
  obtain ⟨gr, -, -, hgr, -⟩ := exists_top_of_lower_upper
    (E := (bandQuadruple h).pair 1 2 (by decide)) hk hbw (h.small 0) (h.small 1)
    (h.wave_ne (by decide)) rfl rfl
  obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, hU⟩ := hB.exists_hasUnit_of_quadrupleModel hδ hδ' hq
    (fun n hn => by
      have := (hgr _ _ _).1 hn
      omega)
    (degree_top_of_waves hδ (E := (bandQuadruple h).pair 1 2 (by decide)) hk hbw (h.small 0)
      (h.small 1) (h.wave_ne (by decide)) rfl rfl rfl)
  exact (((areFamilies_bandQuadruple h).isUnitalTriple_iff hδ hδ' hB (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) h₁ h₂ h₃).2 hU).of_range_eq hδ (isDiagramFamily_lower D)
    hc hc' rfl e0.symm e1.symm

end FurtherProofs.FloerNaturality
