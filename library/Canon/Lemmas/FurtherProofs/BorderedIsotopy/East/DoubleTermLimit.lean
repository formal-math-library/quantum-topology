/-
Solutions of the equations of twisted curves with the terms of two merging sheets near a zero.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTermLimit
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZero

/-!
# The terms of two merging sheets of a twisted curve in the limit

The terms that two merging sheets add to the equations tend to zero in `L^p` with the two small
numbers.  So solutions of the changed equations of twisted curves whose readings converge uniformly
to those of a zero of the glued equation converge to it in the norm of the sections.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.tendsto_sections_of_solvesEquations`: the convergence.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **Solutions near a zero are close in the norm.**  Let the derivative of the glued equation in
the sections at a zero have finite-dimensional kernel and closed range.  Solutions of the equations
with the terms of the two sheets, for numbers tending to zero, whose parameters converge and whose
readings converge uniformly to those of the zero, converge to it in the norm of the sections. -/
theorem tendsto_sections_of_solvesEquations [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    (ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p)
    (hdom : (M.base, ξ.1) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius))
    (hzero : gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead M.zero
      (M.base, ξ.1) = 0)
    (T : (M.cover.system hv (M.isFrame hbd hv)).sections p →L[ℝ]
      (M.cover.system hv hL').values p)
    (hT : ∀ η, (T η).1 = fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv))
      (M.cover.gluing hv hL') M.lead M.zero) (M.base, ξ.1) (0, η.1))
    [FiniteDimensional ℝ (LinearMap.ker (T : (M.cover.system hv (M.isFrame hbd hv)).sections p
      →ₗ[ℝ] (M.cover.system hv hL').values p))]
    (hrange : IsClosed (Set.range T)) {α : Type*} {l : Filter α} {s : α → ℝ × ℝ}
    {c : α → P × M.data.Parameter}
    {η : α → (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hs : Tendsto s l (𝓝 0)) (hc : Tendsto c l (𝓝 M.base))
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ a in l, ∀ i, ∀ z ∈ strip,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ((η a).1 - ξ.1) i) z‖ ≤ m)
    (hsolve : ∀ᶠ a in l, D.SolvesEquations hv hbd (s a) (c a, (η a).1)) :
    Tendsto η l (𝓝 ξ) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hinj : ∀ η : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      combine (M.cover.reading hv (M.isFrame hbd hv)) p η.1 = 0 → η = 0 := fun η h0 =>
    Subtype.ext <| funext fun j => (GluingSystem.pullSection_reading hp hp'
      (M.cover.isProduct_reading hv (M.isFrame hbd hv)) η j).symm.trans
        ((congrArg _ (congrFun h0 j)).trans (map_zero _))
  obtain ⟨b, hb, hle⟩ := eventually_readings_le hdom hsup
  refine tendsto_sections_of_gluedMap_small hp hp' (fun j => M.isSmoothStripCoeff j)
    M.isOpen_domain.1 hinj hdom hzero T hT hrange hc hsup fun e he => ?_
  filter_upwards [hsolve, hle, hc.eventually (M.isOpen_domain.1.mem_nhds M.isOpen_domain.2),
    hs.eventually (D.eventually_exists_termLp hp hp' M.radius
      (show (0 : ℝ) < e / (‖combineValue (M.cover.gluing hv hL') p‖ + 1) by positivity))]
    with a hsolve hle hcdom hterm
  have hz : (c a, (η a).1) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius) :=
    mem_gluedDomain_of_bound hcdom hb hle
  obtain ⟨W, hW, hWv⟩ := hterm (η a).1 fun j w hw => D.norm_sectionValue_le hv hbd hp'
    (fun i x => (hle i x).trans (hb i).le) j hw
  have h0 : combineValue (M.cover.gluing hv hL') p (fun j =>
      TR.stripMap (M.lead j) (M.zero j)
        (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (c a, (η a).1)) + W j) = 0 :=
    M.cover.combineValue_eq_zero_of_forall hv hL' hp'
      (e := fun i x => TR.jetExpr (M.lead i) (M.zero i) x
          (c a, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p (η a).1 i) x) +
        scalarEquiv.symm (D.chartTerm (s a) (η a).1 i x))
      (fun i => (Lp.coeFn_add _ _).trans (EventuallyEq.add
        ((M.isSmoothStripCoeff i).stripMap_ae hp hp' (hz.2 i)) (hWv i))) hsolve
  have hval : gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead M.zero
      (c a, (η a).1) = -combineValue (M.cover.gluing hv hL') p W :=
    eq_neg_of_add_eq_zero_left
      (((combineValue (M.cover.gluing hv hL') p).map_add _ W).symm.trans h0)
  refine (congrArg norm hval).trans_le ((norm_neg _).trans_le ?_)
  calc ‖combineValue (M.cover.gluing hv hL') p W‖
      ≤ ‖combineValue (M.cover.gluing hv hL') p‖ *
          (e / (‖combineValue (M.cover.gluing hv hL') p‖ + 1)) :=
        ((combineValue (M.cover.gluing hv hL') p).le_opNorm W).trans
          (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
    _ ≤ e * 1 := by
        rw [mul_one, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (combineValue (M.cover.gluing hv hL') p)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) he.le

end BorderedFloer.Isotopy.East.DoublePair
