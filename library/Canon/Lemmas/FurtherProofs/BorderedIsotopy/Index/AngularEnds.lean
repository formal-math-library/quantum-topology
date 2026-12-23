/-
An angular field at the ends of a twisted model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.AngularBoundary

/-!
# The change of the field across an end

At an end the centre of a model is a crossing and the chart of the surface is flat there, so the
value of an angular field is a fixed vector in the frame, which turns by a quarter, read in the
complex structure of the end.  Its argument changes across the end by a half turn times the turn of
the field at the crossing, less the angle from the real line to it on the left, plus that on the
right.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_endAngle`: the change across an end.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis StripCover BorderedFloer.DomainFiniteness
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {F : H.Surface → ℂ}

namespace CurveModel

open Strips.CurveModel (centre_mem fieldVector)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {ϑ : X → ℝ}

/-- **The change across an end.**  Where along the whole interval the centre is one crossing and the
structure does not depend on the height, neither does the value, and its argument changes by one
amount, which with the angles from the real line on the two sides makes half a turn times the turn
of the field. -/
theorem exists_endAngle (hF : IsAngularField H F)
    (hϑ0 : ∀ q, M.centre q ∉ H.endChart.source → ϑ q = 0) {i : Fin M.cover.size}
    (hi : Disjoint (M.cover.nbhd i) E) {a : H.Surface} (hα : a ∈ H.alphaSet) (hβ : a ∈ H.betaSet)
    {A : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ A)
    (hA : ∀ t ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, equivRealProdCLM.symm (s, t) ∈ (M.cover.chart i).target ∧
      M.centre ((M.cover.chart i).invFun (equivRealProdCLM.symm (s, t))) = a ∧
      M.rawLead i (s, t) (M.base, 0) = M.rawLead i (s, t₀) (M.base, 0)) :
    ∃ r : ℝ, (∀ t ∈ A, (∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1,
        M.fieldValue F ϑ i (equivRealProdCLM.symm (s, t)) = Complex.exp (L s)) ∧
        (L 1).im - (L 0).im = r) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F 0 i (equivRealProdCLM.symm (s, t)) =
          M.fieldValue F 0 i (equivRealProdCLM.symm (s, t₀))) ∧
      r + lineAngle 1 (M.fieldValue F 0 i (equivRealProdCLM.symm (0, t₀))) -
          lineAngle 1 (M.fieldValue F 0 i (equivRealProdCLM.symm (1, t₀))) =
        π * Adjunction.turnTerm H.1 F a := by
  have hnot : a ∉ H.endChart.source := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj
  have hne : a ≠ H.puncture := fun e => hnot (e ▸ H.endChart_spec.1)
  have ha : a ∈ (M.cover.readingChart i).source := by
    obtain ⟨h1, h2, -⟩ := hA t₀ ht₀ 0 (left_mem_Icc.2 zero_le_one)
    exact h2 ▸ (centre_mem ((M.cover.chart i).map_target' h1)).1
  obtain ⟨hre, him, hturn⟩ := hF.turnTerm_flat (M.cover.isFlatChart_readingChart hi)
    (M.cover.oriented_readingChart hi) ha hα hβ
  set c := fderiv ℝ (M.cover.readingChart i ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) (F a)
  set p : ℝ → ℂ := fun s => M.rawLead i (s, t₀) (M.base, 0) (fun _ => 1) 0
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s, t₀) ∈ HeegaardFloer.strip ∩ chartPart (M.cover.chart i) :=
    fun s hs => (M.preimage_target i).subset (hA t₀ ht₀ s hs).1
  have hpc : ContinuousOn p (Icc 0 1) :=
    (continuous_apply 0).comp_continuousOn ((((M.contDiffOn_rawLead_base i).continuousOn).comp
      (Continuous.continuousOn (by fun_prop)) hmem).clm_apply continuousOn_const)
  obtain ⟨L, hL, hLe, hLr⟩ := Index.exists_frameLift hpc
    (fun s hs => (M.rawLead_facts (hmem s hs) (Metric.mem_ball_self M.radius_pos)).2) hre him
  have hval : ∀ η : X → ℝ, (∀ q, M.centre q ∉ H.endChart.source → η q = 0) → ∀ t ∈ A,
      ∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F η i (equivRealProdCLM.symm (s, t)) =
        Index.lineCoordMap (p s) ((frame s)⁻¹ * c) := fun η hη t ht s hs => by
    obtain ⟨h1, h2, h3⟩ := hA t ht s hs
    set q := (M.cover.chart i).invFun (equivRealProdCLM.symm (s, t))
    have hqE : q ∉ E := fun e => hne (by rw [← h2, (M.isCentre.eq_puncture_iff q).2 e])
    rw [fieldValue, if_neg hqE, hη q (h2.symm ▸ hnot), Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, ContinuousLinearEquiv.apply_symm_apply, h3,
      Index.lineCoord_eq_lineCoordMap, fieldVector, SourceCover.readingFactor, if_pos hi]
    rw [show ((M.cover.chart i).toFun q).re = s by
      rw [(M.cover.chart i).right_inv' h1]; simp [Complex.equivRealProdCLM_symm_apply]]
    rw [show M.centre q = a from h2]
    simp [p, c, scalarEquiv_symm_apply]
  refine ⟨(L 1).im - (L 0).im, fun t ht => ⟨⟨L, hL, fun s hs => ?_, rfl⟩, fun s hs => ?_⟩, ?_⟩
  · rw [hval ϑ hϑ0 t ht s hs, hLe s hs]
  · rw [hval 0 (fun _ _ => rfl) t ht s hs, hval 0 (fun _ _ => rfl) t₀ ht₀ s hs]
  · rw [hval 0 (fun _ _ => rfl) t₀ ht₀ 0 (left_mem_Icc.2 zero_le_one),
      hval 0 (fun _ _ => rfl) t₀ ht₀ 1 (right_mem_Icc.2 zero_le_one), hLr, hturn]
    split_ifs <;> push_cast <;> ring

variable [BorderedRiemannSurface X] {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}
  (hproj : B.proj = v) (hbot : B.bot = Pm) (htop : B.top = Pp)
  (hpsi : B.psi = fun i => ⇑(M.cover.psi i)) (hg : Pm.ncard = g)

include hproj hbot htop hpsi hg

end CurveModel

end BorderedFloer.Isotopy
