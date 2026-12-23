/-
The exchange of square integrable sections at finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Chart
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# The exchange of square integrable sections

Near finitely many points the sections of a bundle are carried to functions over models.  A field of
linear maps off the points and its inverse give an exchange of the square integrable sections.

## Main definitions

* `FurtherProofs.InstantonKnot.PointCharts T X ι`: charts round finitely many points.
* `FurtherProofs.InstantonKnot.PointCharts.exchange`: the exchange.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {ι : Type*}

/-- Charts round finitely many points of a manifold, with models in `X`, and cut-off functions round
the points. -/
structure PointCharts (T : MetricFrame I M n) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] (ι : Type*) where
  /-- A gauge near the point. -/
  index : ι → T.Index
  /-- The frame of the model. -/
  frame (p : ι) : Fin n → (x : X) → TangentSpace I x
  isLocalFrameOn_frame (p : ι) : IsLocalFrameOn I E ∞ (frame p) univ
  /-- The chart. -/
  chart (p : ι) : OpenPartialHomeomorph X (T.piece (index p))
  isFrameIdentification (p : ι) :
    IsFrameIdentification (frame p) (T.gaugeFrame (index p)) (chart p)
  /-- The cut-off. -/
  cutoff : ι → X → ℝ
  isBoundedCutoff (p : ι) : IsBoundedCutoff (frame p) (cutoff p)
  hasCompactSupport_cutoff (p : ι) : HasCompactSupport (cutoff p)
  tsupport_subset (p : ι) : tsupport (cutoff p) ⊆ (chart p).source
  ne {p q : ι} : p ≠ q → ∀ y ∈ (chart p).source, ∀ y' ∈ (chart q).source,
    (chart p y : M) ≠ chart q y'

namespace PointCharts

variable (P : PointCharts T X ι)

open Classical in
/-- The cut-off as a function on the manifold. -/
def spread (p : ι) (x : M) : ℝ :=
  if h : ∃ y ∈ (P.chart p).source, (P.chart p y : M) = x then P.cutoff p h.choose else 0

theorem spread_chart {p : ι} {y : X} (hy : y ∈ (P.chart p).source) :
    P.spread p (P.chart p y) = P.cutoff p y := by
  have h : ∃ z ∈ (P.chart p).source, (P.chart p z : M) = P.chart p y := ⟨y, hy, rfl⟩
  rw [spread, dif_pos h, (P.chart p).injOn h.choose_spec.1 hy (Subtype.ext h.choose_spec.2)]

theorem spread_eq_zero {p : ι} {x : M} (h : ∀ y ∈ (P.chart p).source, (P.chart p y : M) ≠ x) :
    P.spread p x = 0 :=
  dif_neg fun ⟨y, hy, hyx⟩ => h y hy hyx

end PointCharts

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricBundle

variable [FiniteDimensional ℝ V] {k : T.Index} {e : Fin n → (x : X) → TangentSpace I x}
  {c : OpenPartialHomeomorph X (T.piece k)} (hc : IsFrameIdentification e (T.gaugeFrame k) c)
  {F : MetricBundle T V} {φ : X → ℝ} (hφ : IsBoundedCutoff e φ) {θ : M → ℝ}

/-- The part of a section near a point. -/
theorem coeFn_ofModel_toModel (h1 : ∀ y ∈ c.source, θ (c y) = φ y)
    (h0 : ∀ x, (∀ y ∈ c.source, (c y : M) ≠ x) → θ x = 0) (f : Lp V 2 T.volume) :
    F.ofModel hc (lpSmul V hφ (lpSmul V hφ (F.toModel hc f))) =ᵐ[T.volume]
      fun x => θ x ^ 2 • f x := by
  filter_upwards [F.coeFn_ofModel hc (lpSmul V hφ (lpSmul V hφ (F.toModel hc f))),
    ae_comp_chart_symm hc (coeFn_lpSmul hφ (lpSmul V hφ (F.toModel hc f))),
    ae_comp_chart_symm hc (coeFn_lpSmul hφ (F.toModel hc f)),
    ae_comp_chart_symm hc (F.coeFn_toModel hc f)] with x h2 h3 h4 h5
  rw [h2]
  by_cases hx : ∃ y ∈ c.source, (c y : M) = x
  · obtain ⟨y, hy, rfl⟩ := hx
    have hy' := c.map_source hy
    rw [ofPiece_apply, indicator_of_mem hy', h1 y hy]
    have h3' := h3 (c y).2 hy'
    have h4' := h4 (c y).2 hy'
    have h5' := h5 (c y).2 hy'
    simp only [Subtype.coe_eta, c.left_inv hy] at h3' h4' h5'
    rw [Function.comp_apply, c.left_inv hy, h3', h4', h5', indicator_of_mem hy, map_smul, map_smul,
      read, LinearIsometryEquiv.symm_apply_apply, smul_smul, sq]
  · push Not at hx
    rw [h0 x hx, zero_pow two_ne_zero, zero_smul]
    by_cases hk : x ∈ T.source k
    · lift x to T.piece k using hk
      have hxc : x ∉ c.target := fun h => hx _ (c.map_target h) (congrArg _ (c.right_inv h))
      rw [ofPiece_apply, indicator_of_notMem hxc, map_zero]
    · exact F.ofPiece_eq_zero _ hk

/-- Both ways from the manifold to the model and back. -/
theorem toModel_ofModel (hs : ∀ y ∉ c.source, φ y = 0) (g : Lp V 2 (frameVolume e)) :
    lpSmul V hφ (F.toModel hc (F.ofModel hc (lpSmul V hφ g))) =ᵐ[frameVolume e]
      fun y => φ y ^ 2 • g y := by
  filter_upwards [coeFn_lpSmul hφ (F.toModel hc (F.ofModel hc (lpSmul V hφ g))),
    F.coeFn_toModel hc (F.ofModel hc (lpSmul V hφ g)),
    ae_comp_chart hc (F.coeFn_ofModel hc (lpSmul V hφ g)), coeFn_lpSmul hφ g] with y h1 h2 h3 h4
  rw [h1, h2]
  by_cases hy : y ∈ c.source
  · rw [indicator_of_mem hy, read, h3 hy, ofPiece_apply, LinearIsometryEquiv.apply_symm_apply,
      indicator_of_mem (c.map_source hy), Function.comp_apply, c.left_inv hy, h4, smul_smul, sq]
  · rw [hs y hy, zero_pow two_ne_zero, zero_smul, zero_smul]

/-- Sections near one point vanish near another one. -/
theorem toModel_ofModel_eq_zero {k' : T.Index} {e' : Fin n → (x : X) → TangentSpace I x}
    {c' : OpenPartialHomeomorph X (T.piece k')}
    (hc' : IsFrameIdentification e' (T.gaugeFrame k') c')
    (h : ∀ y ∈ c.source, ∀ y' ∈ c'.source, (c y : M) ≠ c' y') (g : Lp V 2 (frameVolume e')) :
    F.toModel hc (F.ofModel hc' g) = 0 := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_toModel hc (F.ofModel hc' g), ae_comp_chart hc (F.coeFn_ofModel hc' g),
    Lp.coeFn_zero V 2 (frameVolume e)] with y h1 h2 h3
  rw [h1, h3, Pi.zero_apply]
  by_cases hy : y ∈ c.source
  · rw [indicator_of_mem hy, read, h2 hy]
    by_cases hk : (c y : M) ∈ T.source k'
    · have h4 : (⟨c y, hk⟩ : T.piece k') ∉ c'.target := fun hx =>
        h y hy _ (c'.map_target hx) (congrArg Subtype.val (c'.right_inv hx)).symm
      rw [show (c y : M) = (⟨c y, hk⟩ : T.piece k') from rfl, ofPiece_apply,
        indicator_of_notMem h4, map_zero, map_zero]
    · rw [F.ofPiece_eq_zero _ hk, map_zero]
  · exact indicator_of_notMem hy _

variable {Y : M → V →L[ℝ] V} (hY : MemLp Y ∞ T.volume) {Z : X → V →L[ℝ] V}
  (hZ : MemLp Z ∞ (frameVolume e))
  (h : ∀ y ∈ c.source, ∀ v, F.turn k (c y) (Y (c y) v) = Z y (F.turn k (c y) v))
include h

/-- A field on the manifold and one over the model. -/
theorem toModel_fieldMulL (f : Lp V 2 T.volume) : F.toModel hc (fieldMulL T.volume Y hY f) =
    fieldMulL (frameVolume e) Z hZ (F.toModel hc f) := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_toModel hc (fieldMulL T.volume Y hY f),
    ae_comp_chart hc (coeFn_fieldMulL hY f), coeFn_fieldMulL hZ (F.toModel hc f),
    F.coeFn_toModel hc f] with y h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hy : y ∈ c.source
  · rw [indicator_of_mem hy, indicator_of_mem hy, read, h2 hy, h y hy, read]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]

omit [BoundarylessManifold I X] [SigmaCompactSpace X] in
theorem fieldMulL_ofModel (g : Lp V 2 (frameVolume e)) :
    fieldMulL T.volume Y hY (F.ofModel hc g) =
      F.ofModel hc (fieldMulL (frameVolume e) Z hZ g) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hY (F.ofModel hc g), F.coeFn_ofModel hc g,
    F.coeFn_ofModel hc (fieldMulL (frameVolume e) Z hZ g),
    ae_comp_chart_symm hc (coeFn_fieldMulL hZ g)] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hk : x ∈ T.source k
  · lift x to T.piece k using hk
    rw [ofPiece_apply, ofPiece_apply]
    by_cases hx : x ∈ c.target
    · have h5 := h _ (c.map_target hx) ((F.turn k x).symm (g (c.symm x)))
      rw [c.right_inv hx, LinearIsometryEquiv.apply_symm_apply] at h5
      rw [indicator_of_mem hx, indicator_of_mem hx, Function.comp_apply, Function.comp_apply,
        LinearIsometryEquiv.eq_symm_apply, h5]
      exact (h4 x.2 hx).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero, map_zero]
  · rw [F.ofPiece_eq_zero _ hk, F.ofPiece_eq_zero _ hk, map_zero]

end MetricBundle

namespace PointCharts

/-- The field `Y` of linear maps on the manifold is invertible off the points, with inverse `Y'`,
and near the points both are the fields `Z`, `Z'` over the models. -/
structure IsOuterField (P : PointCharts T X ι) [Fintype ι] (F : MetricBundle T V)
    (Y Y' : M → V →L[ℝ] V) (Z Z' : ι → X → V →L[ℝ] V) : Prop where
  memLp : MemLp Y ∞ T.volume
  memLp' : MemLp Y' ∞ T.volume
  memLp_model (p : ι) : MemLp (Z p) ∞ (frameVolume (P.frame p))
  memLp_model' (p : ι) : MemLp (Z' p) ∞ (frameVolume (P.frame p))
  apply_apply (x : M) (v : V) : Y' x (Y x v) + ∑ p, P.spread p x ^ 2 • v = v
  apply_apply' (x : M) (v : V) : Y x (Y' x v) + ∑ p, P.spread p x ^ 2 • v = v
  model_apply_apply (p : ι) (y : X) (v : V) : Z' p y (Z p y v) + P.cutoff p y ^ 2 • v = v
  model_apply_apply' (p : ι) (y : X) (v : V) : Z p y (Z' p y v) + P.cutoff p y ^ 2 • v = v
  turn (p : ι) (y : X) (v : V) : y ∈ (P.chart p).source →
    F.turn (P.index p) (P.chart p y) (Y (P.chart p y) v) =
      Z p y (F.turn (P.index p) (P.chart p y) v)
  turn' (p : ι) (y : X) (v : V) : y ∈ (P.chart p).source →
    F.turn (P.index p) (P.chart p y) (Y' (P.chart p y) v) =
      Z' p y (F.turn (P.index p) (P.chart p y) v)

variable {P : PointCharts T X ι} [Fintype ι] {F : MetricBundle T V} {Y Y' : M → V →L[ℝ] V}
  {Z Z' : ι → X → V →L[ℝ] V}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [BoundarylessManifold I X]
  [SigmaCompactSpace X] in
/-- The inverse. -/
theorem IsOuterField.symm (h : P.IsOuterField F Y Y' Z Z') : P.IsOuterField F Y' Y Z' Z where
  memLp := h.memLp'
  memLp' := h.memLp
  memLp_model := h.memLp_model'
  memLp_model' := h.memLp_model
  apply_apply := h.apply_apply'
  apply_apply' := h.apply_apply
  model_apply_apply := h.model_apply_apply'
  model_apply_apply' := h.model_apply_apply
  turn := h.turn'
  turn' := h.turn

variable [FiniteDimensional ℝ V]

private theorem IsOuterField.fieldMulL_add_sum (h : P.IsOuterField F Y Y' Z Z')
    (f : Lp V 2 T.volume) : fieldMulL T.volume Y' h.memLp' (fieldMulL T.volume Y h.memLp f) +
      ∑ p, (F.ofModel (P.isFrameIdentification p) ∘L lpSmul V (P.isBoundedCutoff p))
        ((lpSmul V (P.isBoundedCutoff p) ∘L F.toModel (P.isFrameIdentification p)) f) = f := by
  refine Lp.ext ?_
  have h1 (p : ι) := F.coeFn_ofModel_toModel (P.isFrameIdentification p) (P.isBoundedCutoff p)
    (θ := P.spread p) (fun y hy => P.spread_chart hy) (fun x hx => P.spread_eq_zero hx) f
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [coeFn_fieldMulL h.memLp' (fieldMulL T.volume Y h.memLp f),
    coeFn_fieldMulL h.memLp f, Lp.coeFn_finsetSum Finset.univ fun p =>
      F.ofModel (P.isFrameIdentification p) (lpSmul V (P.isBoundedCutoff p)
        (lpSmul V (P.isBoundedCutoff p) (F.toModel (P.isFrameIdentification p) f))),
    ae_all_iff.2 h1] with x h2 h3 h4 h5
  rw [Pi.add_apply, h2, h3]
  refine (congrArg (Y' x (Y x (f x)) + ·) (h4.trans ?_)).trans (h.apply_apply x (f x))
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => h5 p

private theorem IsOuterField.fieldMulL_add (h : P.IsOuterField F Y Y' Z Z') (p : ι)
    (g : Lp V 2 (frameVolume (P.frame p))) :
    fieldMulL _ (Z' p) (h.memLp_model' p) (fieldMulL _ (Z p) (h.memLp_model p) g) +
      (lpSmul V (P.isBoundedCutoff p) ∘L F.toModel (P.isFrameIdentification p))
        ((F.ofModel (P.isFrameIdentification p) ∘L lpSmul V (P.isBoundedCutoff p)) g) = g := by
  refine Lp.ext ((Lp.coeFn_add _ _).trans ?_)
  filter_upwards [coeFn_fieldMulL (h.memLp_model' p) (fieldMulL _ (Z p) (h.memLp_model p) g),
    coeFn_fieldMulL (h.memLp_model p) g, F.toModel_ofModel (P.isFrameIdentification p)
      (P.isBoundedCutoff p) (fun y hy => image_eq_zero_of_notMem_tsupport fun h =>
        hy (P.tsupport_subset p h)) g] with y h1 h2 h3
  rw [Pi.add_apply, h1, h2]
  exact (congrArg (Z' p y (Z p y (g y)) + ·) h3).trans (h.model_apply_apply p y (g y))

omit [BoundarylessManifold I X] [SigmaCompactSpace X] in
private theorem lpSmul_fieldMulL {e : Fin n → (x : X) → TangentSpace I x} {φ : X → ℝ}
    (hφ : IsBoundedCutoff e φ) {B : X → V →L[ℝ] V} (hB : MemLp B ∞ (frameVolume e))
    (g : Lp V 2 (frameVolume e)) : lpSmul V hφ (fieldMulL _ B hB g) =
      fieldMulL _ B hB (lpSmul V hφ g) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hφ (fieldMulL _ B hB g), coeFn_fieldMulL hB g,
    coeFn_fieldMulL hB (lpSmul V hφ g), coeFn_lpSmul hφ g] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

/-- **The exchange of the square integrable sections** of a bundle. -/
def exchange (h : P.IsOuterField F Y Y' Z Z') :
    PointExchange (Lp V 2 T.volume) fun p => Lp V 2 (frameVolume (P.frame p)) where
  outer := fieldMulL T.volume Y h.memLp
  outer' := fieldMulL T.volume Y' h.memLp'
  into p := lpSmul V (P.isBoundedCutoff p) ∘L F.toModel (P.isFrameIdentification p)
  back p := F.ofModel (P.isFrameIdentification p) ∘L lpSmul V (P.isBoundedCutoff p)
  turn p := fieldMulL _ (Z p) (h.memLp_model p)
  turn' p := fieldMulL _ (Z' p) (h.memLp_model' p)
  outer'_outer := h.fieldMulL_add_sum
  outer_outer' := h.symm.fieldMulL_add_sum
  turn'_turn := h.fieldMulL_add
  turn_turn' := h.symm.fieldMulL_add
  into_back p q _ hpq := (congrArg (lpSmul V (P.isBoundedCutoff p)) (F.toModel_ofModel_eq_zero
    (P.isFrameIdentification p) (P.isFrameIdentification q) (P.ne hpq) _)).trans (map_zero _)
  into_outer p f := (congrArg (lpSmul V (P.isBoundedCutoff p)) (F.toModel_fieldMulL
    (P.isFrameIdentification p) h.memLp (h.memLp_model p) (fun y hy v => h.turn p y v hy) f)).trans
      (lpSmul_fieldMulL _ _ _)
  into_outer' p f := (congrArg (lpSmul V (P.isBoundedCutoff p)) (F.toModel_fieldMulL
    (P.isFrameIdentification p) h.memLp' (h.memLp_model' p) (fun y hy v => h.turn' p y v hy)
      f)).trans (lpSmul_fieldMulL _ _ _)
  outer_back p _ := (F.fieldMulL_ofModel (P.isFrameIdentification p) h.memLp (h.memLp_model p)
    (fun y hy v => h.turn p y v hy) _).trans
      (congrArg (F.ofModel (P.isFrameIdentification p)) (lpSmul_fieldMulL _ _ _).symm)
  outer'_back p _ := (F.fieldMulL_ofModel (P.isFrameIdentification p) h.memLp' (h.memLp_model' p)
    (fun y hy v => h.turn' p y v hy) _).trans
      (congrArg (F.ofModel (P.isFrameIdentification p)) (lpSmul_fieldMulL _ _ _).symm)

end PointCharts

end FurtherProofs.InstantonKnot
