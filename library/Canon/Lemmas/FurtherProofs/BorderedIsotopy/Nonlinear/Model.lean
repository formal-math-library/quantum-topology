/-
The model of twisted maps near a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Model
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ChartEquation

/-!
# Maps near a twisted curve

The maps near a twisted curve are described by a model of maps near a curve whose charts are data
for twisted maps.  Only the equation is new: at east infinity, where nothing moves, its coefficients
are the old ones.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel`: the data.
* `BorderedFloer.Isotopy.CurveModel.lead`, `BorderedFloer.Isotopy.CurveModel.zero`: the
  coefficients.

## Main results

* `BorderedFloer.Isotopy.CurveModel.isSmoothStripCoeff`: the coefficients are smooth and static.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (H) in
/-- A model of the maps near a twisted curve `(u, v)` for a family `J` of structures near `p₀`,
split over `V` there. -/
structure CurveModel (V : Set H.Surface) (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (U₀ : Set P)
    (p₀ : P) (u : X → H.Surface) (v : X → ℂ) (Pm Pp E : Set X) (ι κ : Type) [Fintype ι]
    [Fintype κ] extends
    Strips.CurveModel H.toAnalyticBorderedDiagram V J U₀ p₀ u v Pm Pp E ι κ where
  /-- The charts away from east infinity. -/
  twist_data : ∀ i, Disjoint (cover.nbhd i) E →
    FlatChartData H (cover.readingChart i) V J U₀ (chartModel data disc scale i) params (p₀, 0)
      (expMap i) radius (fun x => cover.readingChart i (centre (chartPoint (cover.chart i) x)))
      (chartPart (cover.chart i)) (cutoff i) height

/-- Another family of structures in a flat chart. -/
theorem FlatChartData.withFamily {P' B : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [NormedAddCommGroup B] [NormedSpace ℝ B] {c : OpenPartialHomeomorph H.Surface ℂ}
    {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P}
    {F : B → ℂ → ℂ} {U₁ : Set B} {c₀ : P × B} {e : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ}
    {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
    (h : FlatChartData H c V J U₀ F U₁ c₀ e ρ A W χ R)
    {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U' : Set P'} {p' : P'}
    (hJ' : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P' × (ℝ × ℂ) => PathCoefficients.coefficients (J' q.1) x₀ q.2)
      (U' ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU' : IsOpen U') (hp' : p' ∈ U') (hsplit : J' p' ∈ H.structuresSplitOver V) :
    FlatChartData H c V J' U' F U₁ (p', c₀.2) e ρ A W χ R where
  toFlatChartData := h.toFlatChartData.withFamily hJ' hU' hp' hsplit
  height_le := h.height_le
  twist_top := h.twist_top
  twist_bot := h.twist_bot
  model_id := h.model_id

namespace CurveModel

variable {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

instance : Coe (CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
    (Strips.CurveModel H.toAnalyticBorderedDiagram V J U₀ p₀ u v Pm Pp E ι κ) :=
  ⟨toCurveModel⟩

variable (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The model with another family of structures, split over the same set. -/
def withFamily {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U' : Set P'} {p' : P'}
    (hJ' : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P' × (ℝ × ℂ) => PathCoefficients.coefficients (J' q.1) x₀ q.2)
      (U' ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU' : IsOpen U') (hp' : p' ∈ U') (hsplit : ∀ q ∈ U', J' q ∈ H.structuresSplitOver V) :
    CurveModel H V J' U' p' u v Pm Pp E ι κ where
  toCurveModel := M.toCurveModel.withFamily hJ' hU' hp' hsplit
  twist_data i hi := (M.twist_data i hi).withFamily hJ' hU' hp' (hsplit p' hp')

open scoped Classical in
/-- The leading coefficient of a chart. -/
def lead (i : Fin M.cover.size) : TR.LeadCoeff 1 (P × M.data.Parameter) :=
  if Disjoint (M.cover.nbhd i) E then
    chartLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i) (M.expMap i)
      (M.map i) (M.cutoff i) M.base
  else eastLead (chartModel M.data M.disc M.scale i) (M.cutoff i) M.base

open scoped Classical in
/-- The term of order zero of a chart. -/
def zero (i : Fin M.cover.size) : TR.ZeroCoeff 1 (P × M.data.Parameter) :=
  if Disjoint (M.cover.nbhd i) E then
    chartZero (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i) (M.expMap i)
      (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i)
  else eastZero (chartModel M.data M.disc M.scale i)
    (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x)))
    (chartPart (M.cover.chart i)) (M.cutoff i)

/-- **The coefficients are smooth and static.** -/
theorem isSmoothStripCoeff (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff M.domain M.radius (M.height + 1) (M.lead i) (M.zero i) := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [lead, zero, if_pos hi]
    exact (M.twist_data i hi).isSmoothStripCoeff
  · have h := M.toCurveModel.isSmoothStripCoeff i
    rw [Strips.CurveModel.lead, Strips.CurveModel.zero, if_neg hi, if_neg hi] at h
    rwa [lead, zero, if_neg hi, if_neg hi]

/-- At the reference the leading coefficient is a complex structure turning one upwards. -/
theorem lead_base (i : Fin M.cover.size) {x : ℝ × ℝ} (hx : x ∈ strip) {w : Fin 1 → ℂ}
    (hw : w ∈ ball 0 M.radius) :
    (∀ z, M.lead i x (M.base, w) (M.lead i x (M.base, w) z) = -z) ∧
      0 < (M.lead i x (M.base, w) (fun _ => 1) 0).im := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · simp only [lead, Strips.CurveModel.base, Strips.CurveModel.map_eq, if_pos hi]
    exact (M.twist_data i hi).chartLead_sq hx hw
  · have h := M.toCurveModel.lead_base i hx hw
    rw [Strips.CurveModel.lead, if_neg hi] at h
    rwa [lead, if_neg hi]

end CurveModel

end BorderedFloer.Isotopy
