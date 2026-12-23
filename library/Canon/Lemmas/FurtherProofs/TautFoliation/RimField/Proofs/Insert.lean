/-
A flow changed in boxes about discs across it.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Box

/-!
# The flow changed near discs

Given a flow on a closed three-manifold and finitely many disjoint charts in which it is vertical,
each with a box about the unit disc of the horizontal plane, the field is replaced in the boxes by
the space model.

## Main definitions

* `RimField.toModel`, `RimField.ofModel`: the coordinates of the space model;
* `RimField.FlowDiscs`: a flow with discs across it;
* `RimField.FlowBoxes`: such a flow with models to be put in the place of the discs;
* `RimField.FlowBoxes.newField`: the changed field.

## Main results

* `RimField.FlowBoxes.flow_point`: in a box the orbits of the changed flow are those of the model.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- From the coordinates of a chart to those of the model. -/
def toModel (r δ : ℝ) : Space →L[ℝ] ℂ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (⟨r * y 0, r * y 1⟩, 2 / δ * y 2)
      map_add' := fun y z => Prod.ext (Complex.ext (by simp [mul_add]) (by simp [mul_add]))
        (by simp [mul_add])
      map_smul' := fun a y => Prod.ext (Complex.ext (by simp; ring) (by simp; ring))
        (by simp; ring) }

/-- From the coordinates of the model to those of a chart. -/
def ofModel (r δ : ℝ) : ℂ × ℝ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[r⁻¹ * p.1.re, r⁻¹ * p.1.im, δ / 2 * p.2]
      map_add' := fun p q => by ext l; fin_cases l <;> simp [mul_add]
      map_smul' := fun a p => by ext l; fin_cases l <;> simp <;> ring }

variable {r δ ε : ℝ}

theorem toModel_ofModel (hr : r ≠ 0) (hδ : δ ≠ 0) (p : ℂ × ℝ) :
    toModel r δ (ofModel r δ p) = p := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [toModel, ofModel] <;> field_simp

theorem ofModel_toModel (hr : r ≠ 0) (hδ : δ ≠ 0) (y : Space) :
    ofModel r δ (toModel r δ y) = y := by
  ext l
  fin_cases l <;> simp [toModel, ofModel] <;> field_simp

/-- The box of the model in the coordinates of a chart. -/
def chartBox (r δ ε : ℝ) : Set Space := ofModel r δ '' box ε

theorem isCompact_chartBox (r δ ε : ℝ) : IsCompact (chartBox r δ ε) :=
  (isCompact_box ε).image (ofModel r δ).continuous

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- An orbit of the reading of a field in a chart is carried to one of the field. -/
theorem flow_symm {e : OpenPartialHomeomorph M Space} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {Y : M → Space} (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) {ψ : ℝ → M → M} (hψ : IsFlowOf ψ Y)
    {W : Space → Space} (hW : ∀ x ∈ e.source, differential (𝓡 3) (𝓡 3) e x (Y x) = W (e x))
    {g : ℝ → Space} (hg : ∀ τ, HasDerivAt g (W (g τ)) τ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ τ ∈ Icc a b, g τ ∈ e.target) : ψ (b - a) (e.symm (g a)) = e.symm (g b) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun τ => (hg τ).continuousAt
  obtain ⟨η, hη, hsub⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open
    (e.open_target.preimage hgc) h
  have hIoo : ∀ τ ∈ Ioo (a - η) (b + η), g τ ∈ e.target := fun τ hτ => by
    refine hsub (Metric.mem_thickening_iff.2 ⟨max a (min b τ), ⟨le_max_left _ _,
      max_le hab (min_le_left _ _)⟩, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    rcases le_total b τ with h1 | h1
    · rw [min_eq_left h1, max_eq_right hab]
      constructor <;> linarith [hτ.2]
    · rw [min_eq_right h1]
      rcases le_total a τ with h2 | h2
      · rw [max_eq_right h2]
        constructor <;> linarith
      · rw [max_eq_left h2]
        constructor <;> linarith [hτ.1]
  have hcurve := isMIntegralCurveOn_symm_comp he (X := Y) (W := W) hIoo
    (fun τ hτ => by rw [hW _ (e.map_target (hIoo τ hτ)), e.right_inv (hIoo τ hτ)])
    (fun τ _ => (hg τ).hasDerivWithinAt)
  have hflow : IsMIntegralCurve (I := 𝓡 3) (fun τ => ψ (τ - a) (e.symm (g a))) fun x => Y x :=
    IsMIntegralCurve.comp_add (hψ.isIntegralCurve _) (-a)
  refine (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 3)
    (t₀ := a) ⟨by linarith, by linarith⟩ (hY.of_le (by simp))
    (hflow.isMIntegralCurveOn _) hcurve ?_) ⟨by linarith, by linarith⟩
  simp only [sub_self, hψ.map_zero]

end Chart

variable (M : Type*) [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]

/-- A flow on a three-manifold with finitely many disjoint charts in which it is vertical with
speed one.  Each chart contains the disc of radius two of the horizontal plane, thickened. -/
structure FlowDiscs (N : ℕ) where
  /-- The field. -/
  field : M → Space
  /-- Its flow. -/
  flow : ℝ → M → M
  /-- The charts. -/
  chart : Fin N → OpenPartialHomeomorph M Space
  /-- Half the height of the thickened discs. -/
  halfHeight : ℝ
  isFlow : IsFlowOf flow field
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) M)
  chart_mem : ∀ i, chart i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  disjoint : Pairwise fun i j => Disjoint (chart i).source (chart j).source
  vertical : ∀ i, ∀ x ∈ (chart i).source,
    differential (𝓡 3) (𝓡 3) (chart i) x (field x) = EuclideanSpace.single 2 1
  halfHeight_pos : 0 < halfHeight
  disc_subset : ∀ i, {y : Space | y 0 ^ 2 + y 1 ^ 2 ≤ 4 ∧ |y 2| ≤ halfHeight} ⊆ (chart i).target

/-- A flow with discs across it and what is needed to put the space model in their place: functions
by which the model turns about its axis, the thickness of the tubes about the rims, and the
threshold radius of the model, which becomes the radius one of the charts. -/
structure FlowBoxes (N : ℕ) extends FlowDiscs M N where
  /-- The functions by which the model turns. -/
  turning : Fin N → ℂ → ℝ
  /-- The thickness of the tubes about the rims. -/
  thickness : ℝ
  /-- The threshold radius of the model. -/
  radius : ℝ
  isTurning : ∀ i, IsTurning (turning i)
  thickness_pos : 0 < thickness
  thickness_le_one : thickness ≤ 1
  isThreshold : IsThreshold thickness (2 / halfHeight) radius

namespace FlowBoxes

variable {M} {N : ℕ} (B : FlowBoxes M N)

theorem radius_pos : 0 < B.radius := one_pos.trans B.isThreshold.one_lt

theorem speed_pos : 0 < 2 / B.halfHeight := div_pos two_pos B.halfHeight_pos

/-- The coordinates of the model in the `i`-th chart. -/
def coord (i : Fin N) (x : M) : ℂ × ℝ := toModel B.radius B.halfHeight (B.chart i x)

/-- The point with given coordinates of the model in the `i`-th chart. -/
def point (i : Fin N) (p : ℂ × ℝ) : M := (B.chart i).symm (ofModel B.radius B.halfHeight p)

/-- The change of the field in the `i`-th chart. -/
def correction (i : Fin N) (y : Space) : Space :=
  ofModel B.radius B.halfHeight (spaceField B.thickness (2 / B.halfHeight) (B.turning i)
    (toModel B.radius B.halfHeight y)) - EuclideanSpace.single 2 1

/-- The field changed in the boxes. -/
def newField (x : M) : Space := B.field x + ∑ i, chartPush (B.chart i) (B.correction i) x

/-- The union of the boxes. -/
def boxes : Set M := ⋃ i, (B.chart i).symm '' chartBox B.radius B.halfHeight B.thickness

/-- The box lies in the chart. -/
theorem subset_target (i : Fin N) :
    chartBox B.radius B.halfHeight B.thickness ⊆ (B.chart i).target := by
  rintro _ ⟨p, hp, rfl⟩
  have hr := B.isThreshold.one_lt
  have hδ := B.halfHeight_pos
  refine B.disc_subset i ⟨?_, ?_⟩
  · have h1 : p.1.re * p.1.re + p.1.im * p.1.im ≤ 1 + 2 * B.thickness := hp.1
    have h2 : (B.radius⁻¹ * p.1.re) ^ 2 + (B.radius⁻¹ * p.1.im) ^ 2 ≤ 4 := by
      rw [mul_pow, mul_pow, ← mul_add, inv_pow, inv_mul_le_iff₀ (by positivity)]
      nlinarith [B.thickness_le_one]
    simpa [ofModel] using h2
  · have h2 : |B.halfHeight / 2 * p.2| ≤ B.halfHeight := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [abs_le.2 hp.2]
    simpa [ofModel] using h2

theorem ofModel_vertical : ofModel B.radius B.halfHeight (0, 2 / B.halfHeight) =
    EuclideanSpace.single 2 1 := by
  have := B.halfHeight_pos.ne'
  ext l
  fin_cases l <;> simp [ofModel]
  field_simp

theorem contDiff_correction (i : Fin N) : ContDiff ℝ ∞ (B.correction i) :=
  ((ofModel B.radius B.halfHeight).contDiff.comp
    ((contDiff_spaceField _ _ (B.isTurning i).contDiff).comp
      (toModel B.radius B.halfHeight).contDiff)).sub contDiff_const

theorem correction_eq_zero (i : Fin N) {y : Space}
    (hy : y ∉ chartBox B.radius B.halfHeight B.thickness) : B.correction i y = 0 := by
  rw [correction, spaceField_eq_of_notMem B.thickness_pos B.thickness_le_one fun h => hy ?_,
    B.ofModel_vertical, sub_self]
  exact ⟨_, ⟨h.1.le, h.2.1.le, h.2.2.le⟩,
    ofModel_toModel B.radius_pos.ne' B.halfHeight_pos.ne' y⟩

/-- Off the boxes the field is unchanged. -/
theorem newField_eq {x : M} (hx : x ∉ B.boxes) : B.newField x = B.field x := by
  rw [newField, Finset.sum_eq_zero, add_zero]
  exact fun i _ => chartPush_eq_zero (fun y hy => B.correction_eq_zero i hy)
    fun h => hx (mem_iUnion.2 ⟨i, h⟩)

/-- In a chart the changed field is that of the model. -/
theorem differential_newField (i : Fin N) {x : M} (hx : x ∈ (B.chart i).source) :
    differential (𝓡 3) (𝓡 3) (B.chart i) x (B.newField x) =
      ofModel B.radius B.halfHeight (spaceField B.thickness (2 / B.halfHeight) (B.turning i)
        (B.coord i x)) := by
  have h : ∑ j, chartPush (B.chart j) (B.correction j) x =
      chartPush (B.chart i) (B.correction i) x := by
    refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
    rw [chartPush, if_neg (disjoint_left.1 (B.disjoint hj.symm) hx)]
  rw [newField, h]
  refine (map_add (differential (𝓡 3) (𝓡 3) (B.chart i) x) _ _).trans ?_
  rw [B.vertical i x hx, differential_chartPush (B.chart_mem i) _ hx, correction]
  exact add_sub_cancel _ _

variable [T2Space M]

theorem contMDiff_newField : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, B.newField x⟩ : TangentBundle (𝓡 3) M) :=
  B.contMDiff_field.add_section <| ContMDiff.sum_section fun i _ =>
    contMDiff_chartPush (B.chart_mem i) (B.contDiff_correction i) (B.subset_target i)
      (isCompact_chartBox _ _ _) fun _ hy => B.correction_eq_zero i hy

/-- In a box the orbits of the changed flow are those of the model. -/
theorem flow_point {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField) (i : Fin N) {γ : ℝ → ℂ × ℝ}
    (hγ : ∀ τ, HasDerivAt γ
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ τ ∈ Icc a b, γ τ ∈ box B.thickness) :
    ψ (b - a) (B.point i (γ a)) = B.point i (γ b) :=
  flow_symm (B.chart_mem i) B.contMDiff_newField hψ (W := fun y => ofModel B.radius B.halfHeight
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (toModel B.radius B.halfHeight y)))
    (fun _ hx => B.differential_newField i hx)
    (g := fun τ => ofModel B.radius B.halfHeight (γ τ)) (fun τ => by
      rw [toModel_ofModel B.radius_pos.ne' B.halfHeight_pos.ne']
      exact (ofModel B.radius B.halfHeight).hasFDerivAt.comp_hasDerivAt τ (hγ τ)) hab
    fun τ hτ => B.subset_target i ⟨_, h τ hτ, rfl⟩

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
