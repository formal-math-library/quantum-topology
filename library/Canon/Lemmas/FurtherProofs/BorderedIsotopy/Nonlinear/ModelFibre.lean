/-
The equation of twisted curves in the fibre coordinates of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFibre
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model

/-!
# The coefficients of a model in fibre coordinates

Where the cut-off is one the coefficients of a model are the equation of a twisted curve in the
reading chart pulled back by the fibre coordinates, in a flat chart and at east infinity alike.
For at values off the support of the twist that equation is the one of an untwisted curve.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.rawLead`: the leading coefficient before the cut-off.

## Main results

* `BorderedFloer.Isotopy.twistedCoeff_of_notMem`, `BorderedFloer.Isotopy.twistedTerm_of_notMem`:
  values off the support.
* `BorderedFloer.Isotopy.CurveModel.lead_eq`, `BorderedFloer.Isotopy.CurveModel.lead_zero_eq`: the
  coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

section Still

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {T : Twist H}
  {c : OpenPartialHomeomorph H.Surface ℂ} {B : Type*} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {F : B → ℂ → ℂ} {x : ℝ × ℝ} {z : B × (Fin 1 → ℂ)}

/-- At values off the support of the twist the coefficient is that of an untwisted curve. -/
theorem twistedCoeff_of_notMem (h : c.symm (scalarEquiv z.2) ∉ T.support) :
    twistedCoeff T c J F x z = deformedCoeff c J F x z := by
  have key : ∀ w, chartCoeff c (fun _ => T.pull w J w.re) (0, scalarEquiv z.2) =
      chartCoeff c (fun _ => J w.re) (0, scalarEquiv z.2) := fun w => by
    simp only [chartCoeff, Twist.pull_of_eventually_eq J w.re (Twist.eventually_eq_of_notMem h)]
    rfl
  simp only [twistedCoeff, deformedCoeff, key]

/-- The term of order zero vanishes at such values. -/
theorem twistedTerm_of_notMem (h : c.symm (scalarEquiv z.2) ∉ T.support) :
    twistedTerm T c J F x z = 0 := by
  have hd : T.driftCoeff c (F z.1 (toC x), scalarEquiv z.2) = 0 := by
    show (_ : ℂ →L[ℝ] ℂ).comp (T.drift _ _) = 0
    rw [Twist.drift_of_notMem h]
    exact ContinuousLinearMap.comp_zero _
  have h0 : driftAlong T c F x z = 0 := by
    rw [driftAlong, hd, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  simp [twistedTerm, h0]

end Still

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

open scoped Classical in
/-- The leading coefficient of a chart before the cut-off. -/
def rawLead (i : Fin M.cover.size) : TR.LeadCoeff 1 (P × M.data.Parameter) :=
  if Disjoint (M.cover.nbhd i) E then
    pullLead (fibreChart (M.expMap i) (M.map i))
      (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i))
  else eastRaw (chartModel M.data M.disc M.scale i)

/-- At the reference parameter it squares to minus one and turns one upwards. -/
theorem rawLead_facts {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) {w : Fin 1 → ℂ} (hw : w ∈ ball 0 M.radius) :
    (∀ e, M.rawLead i x (M.base, w) (M.rawLead i x (M.base, w) e) = -e) ∧
      0 < (M.rawLead i x (M.base, w) (fun _ => 1) 0).im := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [rawLead, if_pos hi, Strips.CurveModel.base, Strips.CurveModel.map_eq]
    exact (M.twist_data i hi).pullLead_facts hxs hw
  · simp only [rawLead, if_neg hi, Strips.CurveModel.base]
    exact (M.east_data i hi).eastRaw_facts hxs w

/-- Where the cut-off is one the leading coefficient is the one before the cut-off. -/
theorem lead_eq_rawLead {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (h1 : M.cutoff i x = 1)
    {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hz : z.2 ∈ ball 0 M.radius) :
    M.lead i x z = M.rawLead i x z := by
  have h := (M.rawLead_facts hxs hz).1
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [rawLead, if_pos hi] at h ⊢
    simp only [lead, if_pos hi, chartLead]
    exact (extend_of_one (b := fun _ _ => (0 : Fin 1 → ℂ)) h1 h).1
  · simp only [rawLead, if_neg hi] at h ⊢
    simp only [lead, if_neg hi, eastLead]
    exact (extend_of_one (b := fun _ _ => (0 : Fin 1 → ℂ)) h1 h).1

/-- At east infinity the value of a small vector lies off the support of the twist. -/
theorem fibre_notMem_support {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E)
    {x : ℝ × ℝ} (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) {w : Fin 1 → ℂ}
    (hw : w ∈ ball 0 M.radius) :
    (M.cover.readingChart i).symm (scalarEquiv (M.fibre i x w)) ∉ H.twist.support := by
  have hp := M.point_mem (M.chartPoint_mem hxs).1 (mem_ball_zero_iff.1 hw)
  rw [M.scalarEquiv_fibre, (M.cover.readingChart i).left_inv hp]
  rw [M.cover.readingChart_east hi] at hp
  exact fun h => disjoint_left.1 H.twist.disjoint_support h hp

/-- Off east infinity, up to the edges, the coefficient before the cut-off is that of the equation
of a curve pulled back by the coordinates. -/
theorem rawLead_eq {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (hE : chartPoint (M.cover.chart i) x ∉ E)
    {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) :
    M.rawLead i x z = pullLead (M.fibre i)
      (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)) x z := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hev : M.fibre i x =ᶠ[𝓝 z.2] fibreChart (M.expMap i) (M.map i) x :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
        fun w hw => M.fibre_flat hi hxs (mem_ball_zero_iff.1 hw)
    simp only [rawLead, if_pos hi, pullLead, hev.fderiv_eq, hev.self_of_nhds]
  · have h := M.toCurveModel.rawLead_eq hxs hE hc hre hz
    rw [Strips.CurveModel.rawLead, if_neg hi] at h
    rw [rawLead, if_neg hi, h]
    simp only [pullLead, equationLead, Strips.equationLead]
    rw [twistedCoeff_of_notMem (M.fibre_notMem_support hi hxs hz)]

/-- **The leading coefficient.**  Off east infinity, up to the edges, where the cut-off is one it is
that of the equation of a curve pulled back by the coordinates. -/
theorem lead_eq {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hxs : x ∈ strip ∩ chartPart (M.cover.chart i)) (hE : chartPoint (M.cover.chart i) x ∉ E)
    (h1 : M.cutoff i x = 1) {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) :
    M.lead i x z = pullLead (M.fibre i)
      (equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)) x z :=
  (M.lead_eq_rawLead hxs h1 hz).trans (M.rawLead_eq hxs hE hc hre hz)

/-- **The coefficients.**  Where the cut-off is one they are the equation of a curve in the reading
chart pulled back by the coordinates, for a deformed projection over the strip. -/
theorem lead_zero_eq {i : Fin M.cover.size} {x : ℝ × ℝ} (hx : x ∈ M.offEast i)
    (h1 : M.cutoff i x = 1) {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hc : z.1 ∈ M.domain)
    (hre : (M.data.deform z.1.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hz : z.2 ∈ ball 0 M.radius) :
    let j := equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
    let b := equationTerm (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
    M.lead i x z = pullLead (M.fibre i) j x z ∧
      M.zero i x z = (pullZero (M.offEast i) (M.fibre i) j + pullTerm (M.fibre i) b) x z := by
  intro j b
  obtain ⟨hxs, hq, hE⟩ := M.of_mem_offEast hx
  refine ⟨M.lead_eq hxs hE h1 hc hre hz, ?_⟩
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hpart : IsOpen (interior strip ∩ chartPart (M.cover.chart i)) :=
      isOpen_interior.inter ((M.cover.chart i).open_region.preimage
        Complex.equivRealProdCLM.symm.continuous)
    have hflat : ∀ y ∈ strip ∩ chartPart (M.cover.chart i),
        M.fibre i y =ᶠ[𝓝 z.2] fibreChart (M.expMap i) (M.map i) y := fun y hy =>
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
        fun w hw => M.fibre_flat hi hy (mem_ball_zero_iff.1 hw)
    have hD : fderivWithin ℝ (fun y => fibreChart (M.expMap i) (M.map i) y z.2)
          (strip ∩ chartPart (M.cover.chart i)) x =
        fderivWithin ℝ (fun y => M.fibre i y z.2) (M.offEast i) x := by
      rw [fderivWithin_of_isOpen (M.isOpen_offEast i) hx, fderivWithin_of_mem_nhds
        (mem_of_superset (hpart.mem_nhds hx.1) (inter_subset_inter_left _ interior_subset))]
      exact (eventuallyEq_of_mem ((M.isOpen_offEast i).mem_nhds hx) fun y hy =>
        ((hflat y (M.of_mem_offEast hy).1).self_of_nhds).symm).fderiv_eq
    have hone := (extend_of_one (c₀ := M.base) (a := pullLead (fibreChart (M.expMap i) (M.map i)) j)
      (b := pulledZero (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
        (M.expMap i) (M.map i) (chartPart (M.cover.chart i))) h1 (z := z)
      fun w => ((M.twist_data i hi).pullLead_facts hxs hz).1 w).2
    simp only [zero, if_pos hi, chartZero]
    refine hone.trans ?_
    simp only [pulledZero, Pi.add_apply, pullZero, pullTerm, (hflat x hxs).fderiv_eq,
      (hflat x hxs).self_of_nhds, hD, j, b]
  · have h := (M.toCurveModel.lead_zero_eq hx h1 hc hre hz).2
    rw [Strips.CurveModel.zero, if_neg hi] at h
    rw [zero, if_neg hi, h]
    simp only [pullZero, pullTerm, j, b, equationLead, equationTerm, Strips.equationLead,
      Pi.add_apply]
    rw [twistedCoeff_of_notMem (M.fibre_notMem_support hi hxs hz),
      twistedTerm_of_notMem (M.fibre_notMem_support hi hxs hz), map_zero, add_zero]

end CurveModel

end BorderedFloer.Isotopy
