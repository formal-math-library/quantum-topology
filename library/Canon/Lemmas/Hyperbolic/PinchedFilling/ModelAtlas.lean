/-
The local parametrisations of the model of a Dehn filling, with their metrics, as one family.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelParam
import Canon.Lemmas.Riemannian.WarpedFields

/-!
# The family of parametrisations of the model of a filling

Let `D` be filling data for a complete hyperbolic structure. The model `D.Model` of the filled
manifold is covered by three kinds of local parametrisations by open subsets of `ℝ³`
(`Canon/Lemmas/Hyperbolic/PinchedFilling/ModelParam.lean`): one of the thick part, and for each
filled cusp one of its tube and one of the core of its solid torus. This file indexes them by
`Unit ⊕ (ι ⊕ ι)` and attaches a metric to each, depending on a radius `ρ`:

* `FillingData.atlasDom D ρ`, `FillingData.atlasParam D`: the domains and the parametrisations;
* `FillingData.atlasMetric D ρ`: the hyperbolic metric `dr² + e^{2r} (dx² + dy²)` for the thick
  part and for the cores, and for the tube of the `i`-th cusp the metric
  `dr² + (c F(r))² dx² + (c H(r))² dy²` with `F = tubeF ρ`, `H = tubeH ρ` and `c` the scale of
  the cusp chart, which is hyperbolic for `r ≤ ρ` and for `r ≥ ρ + 1`;
* the metrics are smooth, symmetric and positive definite on the domains, the domains are open,
  the parametrisations are local homeomorphisms on them and cover the model.
-/

open Metric Set Topology Riemannian
open scoped ContDiff

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

namespace FillingData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
variable {ι : Type} (D : S.FillingData ι) (ρ : ℝ)

/-- The domains of the parametrisations of the model: of the thick part, of the tubes of the
filled cusps, and of the cores of radius `ρ` of the solid tori. -/
def atlasDom : Unit ⊕ (ι ⊕ ι) → Set E3
  | .inl _ => D.domThick
  | .inr (.inl i) => D.domTube i
  | .inr (.inr _) => PinchedFilling.domCore ρ

/-- The parametrisations of the model: of the thick part, of the tubes of the filled cusps, and
of the cores of the solid tori. -/
def atlasParam : Unit ⊕ (ι ⊕ ι) → E3 → D.Model
  | .inl _ => D.paramThick
  | .inr (.inl i) => D.paramTube i
  | .inr (.inr i) => D.paramCore i

/-- The metrics of the parametrisations of the model: hyperbolic in horospherical coordinates for
the thick part and the cores, and for the tube of a cusp the warped metric that is a hyperbolic
tube for `r ≤ ρ` and the cusp for `r ≥ ρ + 1`. -/
def atlasMetric : Unit ⊕ (ι ⊕ ι) → E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  | .inl _ => warpedMetric Real.exp Real.exp
  | .inr (.inl i) =>
    warpedMetric (fun r => (D.chart i).scale * tubeF ρ r) fun r => (D.chart i).scale * tubeH ρ r
  | .inr (.inr _) => warpedMetric Real.exp Real.exp

/-- The metric of the parametrisation of the thick part. -/
theorem atlasMetric_inl (u : Unit) :
    D.atlasMetric ρ (.inl u) = warpedMetric Real.exp Real.exp :=
  rfl

/-- The metric of the parametrisation of the tube of a cusp. -/
theorem atlasMetric_inr_inl (i : ι) :
    D.atlasMetric ρ (.inr (.inl i)) =
      warpedMetric (fun r => (D.chart i).scale * tubeF ρ r)
        fun r => (D.chart i).scale * tubeH ρ r :=
  rfl

/-- The metric of the parametrisation of the core of a solid torus. -/
theorem atlasMetric_inr_inr (i : ι) :
    D.atlasMetric ρ (.inr (.inr i)) = warpedMetric Real.exp Real.exp :=
  rfl

/-- The metrics of the parametrisations are smooth. -/
theorem contDiff_atlasMetric (a : Unit ⊕ (ι ⊕ ι)) : ContDiff ℝ ∞ (D.atlasMetric ρ a) := by
  rcases a with u | i | i
  · rw [atlasMetric_inl]
    exact contDiff_warpedMetric Real.contDiff_exp Real.contDiff_exp
  · rw [atlasMetric_inr_inl]
    exact contDiff_warpedMetric_tube _ ρ
  · rw [atlasMetric_inr_inr]
    exact contDiff_warpedMetric Real.contDiff_exp Real.contDiff_exp

/-- The metrics of the parametrisations are symmetric. -/
theorem atlasMetric_comm (a : Unit ⊕ (ι ⊕ ι)) (y u v : E3) :
    D.atlasMetric ρ a y u v = D.atlasMetric ρ a y v u := by
  rcases a with w | i | i
  · rw [atlasMetric_inl]
    exact warpedMetric_comm _ _ y u v
  · rw [atlasMetric_inr_inl]
    exact warpedMetric_comm _ _ y u v
  · rw [atlasMetric_inr_inr]
    exact warpedMetric_comm _ _ y u v

/-- The metrics of the parametrisations are positive definite on the domains. -/
theorem atlasMetric_self_pos (a : Unit ⊕ (ι ⊕ ι)) {y : E3} (hy : y ∈ D.atlasDom ρ a) {u : E3}
    (hu : u ≠ 0) : 0 < D.atlasMetric ρ a y u u := by
  rcases a with w | i | i
  · rw [atlasMetric_inl]
    exact warpedMetric_self_pos (Real.exp_pos _).ne' (Real.exp_pos _).ne' hu
  · rw [atlasMetric_inr_inl]
    exact warpedMetric_tube_self_pos (D.chart i).scale_pos.ne' ρ hy.1 hu
  · rw [atlasMetric_inr_inr]
    exact warpedMetric_self_pos (Real.exp_pos _).ne' (Real.exp_pos _).ne' hu

/-- The domains of the parametrisations are open. -/
theorem isOpen_atlasDom [Finite ι] (a : Unit ⊕ (ι ⊕ ι)) : IsOpen (D.atlasDom ρ a) := by
  rcases a with _ | i | i
  · exact D.isOpen_domThick
  · exact D.isOpen_domTube i
  · exact PinchedFilling.isOpen_domCore ρ

/-- The parametrisations cover the model. -/
theorem exists_atlasParam_eq (hR : ∀ i, 0 < (D.chart i).seamRadius) (hρ : 0 < ρ) (x : D.Model) :
    ∃ a, ∃ y ∈ D.atlasDom ρ a, D.atlasParam a y = x := by
  rcases D.exists_param_eq hR (ρ := fun _ => ρ) (fun _ => hρ) x with
    ⟨y, hy, h⟩ | ⟨i, y, hy, h⟩ | ⟨i, y, hy, h⟩
  · exact ⟨.inl (), y, hy, h⟩
  · exact ⟨.inr (.inl i), y, hy, h⟩
  · exact ⟨.inr (.inr i), y, hy, h⟩

variable [TopologicalSpace ι] [DiscreteTopology ι]

/-- The parametrisations are local homeomorphisms on their domains, when the radius `ρ` of the
cores is at most the radii of the seams. -/
theorem isLocalHomeomorphOn_atlasParam [Finite ι] (hR : ∀ i, 0 < (D.chart i).seamRadius)
    (hρ : ∀ i, ρ ≤ (D.chart i).seamRadius) (a : Unit ⊕ (ι ⊕ ι)) :
    IsLocalHomeomorphOn (D.atlasParam a) (D.atlasDom ρ a) := by
  rcases a with _ | i | i
  · exact D.isLocalHomeomorphOn_paramThick
  · exact D.isLocalHomeomorphOn_paramTube i (hR i)
  · exact D.isLocalHomeomorphOn_paramCore i (hR i) (hρ i)

end FillingData

end CompleteStructure

end Hyperbolic
