/-
Pairs for two Riemannian metrics on a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Constants
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJetField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.MetricBound

/-!
# Other metrics on long necks

Let the metric of a four-manifold with a long neck be changed.  The constant which compares pairs
for the two metrics is that for the metrics on both halves.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.isMetricBound_of_halves`: the constant.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S : SpincBundle T}
  {S' : SpincBundle T'} {G : T.Stretch} {G' : T'.Stretch} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {C : ℝ≥0}

/-- The derivatives of pairs for two metrics on the left half. -/
private theorem orderSize_left_le_and_le (X : LongNeck T' s T'' s' T r)
    (hp : S'.plus.IsIdentification S.plus X.left)
    (hG : ∀ x, s x < 2 * r → G.toFun (X.left x) = G'.toFun x) (hC : S'.IsMetricBound G' C)
    {u : M → PairSpace} (hu : S.pairs.IsSmooth u) {y : M} (hy : X.time y ≤ 0) :
    (S.stretch G).pairs.orderSize 2 (stretchPair G u) y ≤ C * S.pairs.orderSize 2 u y ∧
      S.pairs.orderSize 2 u y ≤ C * (S.stretch G).pairs.orderSize 2 (stretchPair G u) y := by
  have hr := X.pos
  obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (by linarith)
  have hx := X.left.map_target h1
  obtain ⟨v, hv, hvu⟩ := X.exists_isSmooth_left (isIdentification_pairs hp) hu (b := 3 / 2 * r)
    (by linarith)
  have hG' (x : L) (hx : x ∈ X.left.source) : G.toFun (X.left x) = G'.toFun x :=
    hG x (by rwa [X.isNeckHalf_left.source_eq] at hx)
  have h3 : v =ᶠ[𝓝 (X.left.symm y)] u ∘ X.left := by
    filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds
      (show s (X.left.symm y) < 3 / 2 * r by linarith)] with z hz using hvu z (le_of_lt hz)
  have h4 : stretchPair G' v =ᶠ[𝓝 (X.left.symm y)] stretchPair G u ∘ X.left := by
    filter_upwards [h3, X.left.open_source.mem_nhds hx] with z hz hz'
    have h5 : (v z).snd = (u (X.left z)).snd := congrArg WithLp.snd hz
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) h5)
    show G'.components (fun y => (v y).fst) z i = G.components (fun y => (u y).fst) (X.left z) i
    rw [G'.components_apply, G.components_apply, hG' z hz', hz]
    rfl
  have h5 := hC.orderSize_le_and_le hv (X.left.symm y)
  rwa [orderSize_congr_of_eventuallyEq 2 h3, orderSize_congr_of_eventuallyEq 2 h4,
    (isIdentification_pairs hp).orderSize_comp 2 hx (hu.isSmoothAt _),
    (isIdentification_pairs (isIdentification_stretch_plus hp hG')).orderSize_comp 2 hx
      ((S.isSmooth_stretchPair G hu).isSmoothAt _), X.left.right_inv h1] at h5

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [BoundarylessManifold I' L] [T2Space L] [SigmaCompactSpace L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [T2Space R] [SigmaCompactSpace R]
  {S'' : SpincBundle T''} {G'' : T''.Stretch}

/-- **Other metrics on long necks** have the constant of the metrics on both halves. -/
theorem isMetricBound_of_halves (X : LongNeck T' s T'' s' T r)
    (hp' : S'.plus.IsIdentification S.plus X.left)
    (hp'' : S''.plus.IsIdentification S.plus X.right)
    (h' : ∀ x, s x < 2 * r → G.toFun (X.left x) = G'.toFun x)
    (h'' : ∀ x, s' x < 2 * r → G.toFun (X.right x) = G''.toFun x)
    (hC' : S'.IsMetricBound G' C) (hC'' : S''.IsMetricBound G'' C) : S.IsMetricBound G C := by
  have h1 := hp'.toIsIdentification
  have h2 := hp''.toIsIdentification
  have h3 := h1.stretch (G := G) (G' := G') fun x hx =>
    h' x (by rwa [X.isNeckHalf_left.source_eq] at hx)
  have h4 := h2.stretch (G := G) (G' := G'') fun x hx =>
    h'' x (by rwa [X.isNeckHalf_right.source_eq] at hx)
  exact ⟨X.isCurvatureBound h3.trivial.forms h4.trivial.forms hC'.isCurvatureBound
      hC''.isCurvatureBound,
    X.isCurvatureBound h3.trivial.forms.forms h4.trivial.forms.forms hC'.isCurvatureBound_forms
      hC''.isCurvatureBound_forms,
    LongNeck.isJetField (X := X) h1.trivial h3.trivial h2.trivial h4.trivial hC'.isJetField
      hC''.isJetField (fun _ _ => rfl) fun _ _ => rfl,
    LongNeck.isJetField (X := X) h3.trivial h1.trivial h4.trivial h2.trivial hC'.isJetField_symm
      hC''.isJetField_symm (fun _ _ => rfl) fun _ _ => rfl,
    fun hu y => (le_total (X.time y) 0).elim (orderSize_left_le_and_le X hp' h' hC' hu) fun hy =>
      orderSize_left_le_and_le X.swap hp'' h'' hC'' hu (neg_nonpos.2 hy)⟩

end FurtherProofs.MonopoleKnot.SpincBundle
