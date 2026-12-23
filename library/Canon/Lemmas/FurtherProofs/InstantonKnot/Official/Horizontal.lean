/-
Horizontal tangent vectors at the irreducible connections of a bifold bundle.
-/
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Critical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.InnerProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Reference
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Horizontal

/-!
# Horizontal tangent vectors in the charts

The horizontal part of a tangent vector at an irreducible connection and the curvature of the
horizontal vectors, which are given by components in the charts of an atlas, are those of the
quaternion bundle.  So both exist and are unique.

## Main results

* `FurtherProofs.InstantonKnot.Official.toForm_of_isHorizontalPart`,
  `FurtherProofs.InstantonKnot.Official.isHorizontalPart_ofForm`: the horizontal part.
* `FurtherProofs.InstantonKnot.Official.toSection_of_isVerticalCurvature`,
  `FurtherProofs.InstantonKnot.Official.isVerticalCurvature_ofSection`: the curvature.
* `FurtherProofs.InstantonKnot.Official.isIrreducible_toForm_iff`: irreducible connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold InstantonWeb InstantonFloer.Admissible GaugeAnalysis GaugeAnalysis.Marking
  GaugeAnalysis.ConvexCharts FarTopology.Excision FarTopology.Excision.ParallelFrame
  InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B B' b c bh : FrameOneForm A} {γ : FrameZeroForm A} {i : A.Index} {p : M}

omit [I.Boundaryless] [T2Space M] in
/-- The contracted bracket in a chart. -/
theorem spinValue_contractedBracket (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hc : P.IsOneForm c) (hp : p ∈ A.chart i '' A.domain i) :
    spinValue (contractedBracket g b c i (inv A i p)) = chartTurn (I := I) g ho hA P i p
      (∑ j, ⁅toForm (I := I) g ho hA b p j, toForm (I := I) g ho hA c p j⁆) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  have h1 (j : Fin 3) : chartTurn (I := I) g ho hA P i p
      ⁅toForm (I := I) g ho hA b p j, toForm (I := I) g ho hA c p j⁆ = spinValue
        (formValue b i p (T.frame j p) * formValue c i p (T.frame j p) -
          formValue c i p (T.frame j p) * formValue b i p (T.frame j p)) := by
    rw [spin_bracket (star_formValue hb.2.2.1 i p _) (star_formValue hc.2.2.1 i p _),
      ← chartTurn_toForm g ho hA hB hb hp, ← chartTurn_toForm g ho hA hB hc hp, Ring.lie_def,
      map_sub]
    exact congrArg₂ (· - ·) (quaternionTurn_mul _ _ _) (quaternionTurn_mul _ _ _)
  have h2 (j : Fin 3) : formValue b i p (T.frame j p) * formValue c i p (T.frame j p) -
      formValue c i p (T.frame j p) * formValue b i p (T.frame j p) = ∑ μ, ∑ ν,
        (coordinates A i p (T.frame j p) μ * coordinates A i p (T.frame j p) ν) •
          (b i (inv A i p) μ * c i (inv A i p) ν - c i (inv A i p) ν * b i (inv A i p) μ) := by
    simp only [formValue_apply, Finset.sum_mul_sum, smul_mul_end3, mul_smul_end3, smul_smul,
      smul_sub_end3, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      congrArg (· • _) (mul_comm _ _)) Finset.sum_comm
  rw [map_sum]
  simp only [h1, h2, ← spinCLM_apply]
  rw [← map_sum]
  refine congrArg spinCLM ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← sum_coordinates_frame (I := I) g ho hA hp μ ν]
  exact Finset.sum_smul (R := ℝ) (M := End3)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
/-- The covariant adjoint on the domain of a chart depends only on the form there. -/
private theorem covAdjoint_indicator (B b : FrameOneForm A) {x : Coord 3} (hx : x ∈ A.domain i) :
    covAdjoint g B (fun i => (A.domain i).indicator (b i)) i x = covAdjoint g B b i x := by
  have h (μ : Fin 3) : raised g (fun i => (A.domain i).indicator (b i)) i μ =ᶠ[𝓝 x]
      raised g b i μ := by
    filter_upwards [(A.isOpen_domain i).mem_nhds hx] with y hy
    simp only [raised, indicator_of_mem hy]
  unfold covAdjoint
  simp only [(h _).self_of_nhds, pderiv, (h _).fderiv_eq]

variable (hB : P.IsConnection B) (hB' : P.IsConnection B')
include hB'

omit [I.Boundaryless] [T2Space M] in
/-- The covariant adjoint in a chart. -/
theorem spinValue_covAdjoint (hb : P.IsOneForm b) (hp : p ∈ A.chart i '' A.domain i) :
    spinValue (covAdjoint g B' b i (inv A i p)) = -chartTurn (I := I) g ho hA P i p
      ((quaternionBundle (I := I) g ho hA hB).covDivergence (toForm (I := I) g ho hA (B' - B))
        (toForm (I := I) g ho hA b) p) := by
  have h1 := chartTurn_toSection (I := I) g ho hA (isZeroForm_covAdjoint g ho hB' hb) hp
  have h2 : toSection (I := I) g ho hA (fun i => (A.domain i).indicator (covAdjoint g B' b i)) p =
      -(quaternionBundle (I := I) g ho hA hB).covDivergence (toForm (I := I) g ho hA (B' - B))
        (toForm (I := I) g ho hA b) p :=
    (congrArg spinCLM (indicator_of_mem (inv_spec (mem_baseChart (I := I) g ho hA p)).1 _)).trans
      (neg_eq_iff_eq_neg.1 (divergence_toForm_add (I := I) g ho hA hB hB' hb p).symm)
  rw [indicator_of_mem (inv_spec hp).1] at h1
  rw [← h1, h2, map_neg]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] in
private theorem star_covAdjoint (ho : A.IsOriented) (hb : P.IsOneForm b) {x : Coord 3}
    (hx : x ∈ A.domain i) : star (covAdjoint g B' b i x) = -covAdjoint g B' b i x := by
  simpa only [indicator_of_mem hx] using (isZeroForm_covAdjoint g ho hB' hb).2.2.1 i x

omit [I.Boundaryless] [T2Space M] in
/-- **Irreducible connections** are those for which no section of the quaternion bundle is
parallel. -/
theorem isIrreducible_toForm_iff : (quaternionBundle (I := I) g ho hA hB).IsIrreducible
    (toForm (I := I) g ho hA (B' - B)) ↔ P.IsIrreducible B' := by
  have h0 : toForm (I := I) g ho hA (0 : FrameOneForm A) = 0 := by
    have h := toForm_sub (I := I) g ho hA (0 : FrameOneForm A) 0
    rwa [sub_self, sub_self] at h
  refine ⟨fun h => ⟨hB', fun θ hθ h1 => ?_⟩, fun h f hf hre h1 => ?_⟩
  · have h2 : (fun i => (A.domain i).indicator (covDeriv B' θ i)) = (0 : FrameOneForm A) :=
      funext fun i => (indicator_congr (h1 i)).trans (indicator_zero _ _)
    have h3 := h _ (isSmooth_toSection g ho hA hB hθ) (re_toSection g ho hA θ) (by
      rw [covForm_toSection g ho hA hB hB' hθ, ← toForm_indicator, h2, h0])
    funext i x
    by_cases hx : x ∈ A.domain i
    · have h4 := chartTurn_toSection (I := I) g ho hA hθ ⟨x, hx, rfl⟩
      rw [h3, Pi.zero_apply, map_zero,
        inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx] at h4
      exact spinValue_eq_zero (hθ.2.2.1 i x) h4.symm
    · exact hθ.2.1 i x hx
  · have hθ := isZeroForm_ofSection (I := I) g ho hA hB hf
    have h2 := toSection_ofSection (I := I) g ho hA P hre
    have h3 := covForm_toSection g ho hA hB hB' hθ
    have h4 := ofForm_toForm (I := I) g ho hA hB (isOneForm_covDeriv hB' hθ)
    rw [toForm_indicator, ← h3, h2, h1, ← h0,
      ofForm_toForm (I := I) g ho hA hB isOneForm_zero] at h4
    rw [← h2, h.2 _ hθ fun i x hx => ?_]
    · exact funext fun _ => map_zero spinCLM
    · exact (indicator_of_mem hx _).symm.trans (congrFun (congrFun h4 i) x).symm

variable
  (hirr : (quaternionBundle (I := I) g ho hA hB).IsIrreducible (toForm (I := I) g ho hA (B' - B)))
include hirr

/-- **The horizontal part of a tangent vector.** -/
theorem toForm_of_isHorizontalPart (h : IsHorizontalPart g P B' b bh) :
    toForm (I := I) g ho hA bh = (quaternionBundle (I := I) g ho hA hB).horizontalPart
      (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA b) := by
  obtain ⟨hbh, θ, hθ, h⟩ := h
  set F := quaternionBundle (I := I) g ho hA hB
  set a := toForm (I := I) g ho hA (B' - B)
  set f := toSection (I := I) g ho hA θ
  have ha : F.forms.IsSmooth a := isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)
  have hf : F.IsSmooth f := isSmooth_toSection g ho hA hB hθ
  have hs : F.forms.IsSmooth (toForm g ho hA bh) := isSmooth_toForm g ho hA hB hbh
  have h1 : toForm (I := I) g ho hA b = toForm (I := I) g ho hA bh + F.covForm a f := by
    rw [covForm_toSection g ho hA hB hB' hθ, ← toForm_add, ← toForm_indicator,
      ← toForm_indicator g ho hA (bh + covDeriv B' θ)]
    refine congrArg _ (funext fun i => indicator_congr fun x hx => funext fun μ => ?_)
    exact sub_eq_iff_eq_add.1 ((h i x hx).1 μ).symm
  have h2 (p : M) : F.covDivergence a (toForm (I := I) g ho hA bh) p = 0 :=
    (divergence_toForm_add g ho hA hB hB' hbh p).trans (neg_eq_zero.2 ((congrArg spinCLM
      (h _ _ (inv_spec (mem_baseChart (I := I) g ho hA p)).1).2).trans (map_zero spinCLM)))
  have h3 : f = F.gaugePart a (toForm (I := I) g ho hA b) := by
    refine QuaternionBundle.eq_green ha hirr hf (re_toSection g ho hA θ) fun p => ?_
    rw [h1, QuaternionBundle.covDivergence_add (hs.isDiffAt p)
      ((QuaternionBundle.isSmooth_covForm ha hf).isDiffAt p), h2, zero_add]
  funext p
  rw [QuaternionBundle.horizontalPart, ← h3, h1]
  exact (add_sub_cancel_right _ _).symm

/-- **The horizontal part exists.** -/
theorem isHorizontalPart_ofForm (hb : P.IsOneForm b) : IsHorizontalPart g P B' b
    (ofForm (I := I) g ho hA P ((quaternionBundle (I := I) g ho hA hB).horizontalPart
      (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA b))) := by
  set F := quaternionBundle (I := I) g ho hA hB
  set a := toForm (I := I) g ho hA (B' - B)
  set f := F.gaugePart a (toForm (I := I) g ho hA b)
  have ha : F.forms.IsSmooth a := isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)
  have hb' : F.IsConnection (toForm (I := I) g ho hA b) := isConnection_toForm g ho hA hB hb
  have hc := QuaternionBundle.isConnection_horizontalPart ha hb'
  have hθ : P.IsZeroForm (ofSection (I := I) g ho hA P f) :=
    isZeroForm_ofSection g ho hA hB (QuaternionBundle.isSmooth_green _)
  have hc' : P.IsOneForm (ofForm (I := I) g ho hA P (F.horizontalPart a (toForm g ho hA b))) :=
    isOneForm_ofForm g ho hA hB hc.1
  have hD := isOneForm_covDeriv hB' hθ
  have h0 := isOneForm_sub (isConnection_add hB hb) (isConnection_add hB hD)
  rw [add_sub_add_left_eq_sub] at h0
  have h1 := ofForm_toForm (I := I) g ho hA hB h0
  rw [toForm_sub, toForm_indicator, ← covForm_toSection g ho hA hB hB' hθ,
    toSection_ofSection g ho hA P (f := f) (QuaternionBundle.re_green _)] at h1
  refine ⟨hc', _, hθ, fun i x hx => ⟨fun μ => ?_, ?_⟩⟩
  · refine (congrFun (congrFun (congrFun h1 i) x) μ).trans ?_
    exact congrArg (b i x μ - ·) (congrFun (indicator_of_mem hx _) μ)
  · have h2 := spinValue_covAdjoint (I := I) g ho hA hB hB' hc' ⟨x, hx, rfl⟩
    rw [toForm_ofForm g ho hA P hc.2, QuaternionBundle.covDivergence_horizontalPart ha hirr hb',
      map_zero, neg_zero, inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx]
      at h2
    exact spinValue_eq_zero (star_covAdjoint g hB' ho hc' hx) h2

omit [I.Boundaryless] [T2Space M] hirr in
/-- The equation of the curvature of horizontal vectors in a chart. -/
private theorem covAdjoint_covDeriv_eq_iff (hb : P.IsOneForm b) (hc : P.IsOneForm c)
    (hγ : P.IsZeroForm γ) {x : Coord 3} (hx : x ∈ A.domain i) :
    covAdjoint g B' (covDeriv B' γ) i x = (-2 : ℝ) • contractedBracket g b c i x ↔
      (quaternionBundle (I := I) g ho hA hB).covDivergence (toForm (I := I) g ho hA (B' - B))
        ((quaternionBundle (I := I) g ho hA hB).covForm (toForm (I := I) g ho hA (B' - B))
          (toSection (I := I) g ho hA γ)) (A.chart i x) = (2 : ℝ) • ∑ j,
            ⁅toForm (I := I) g ho hA b (A.chart i x) j,
              toForm (I := I) g ho hA c (A.chart i x) j⁆ := by
  have hp : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  have hi := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  have hD := isOneForm_covDeriv hB' hγ
  have h1 := spinValue_covAdjoint (I := I) g ho hA hB hB' hD hp
  have h2 := spinValue_contractedBracket (I := I) g ho hA hB hb hc hp
  rw [toForm_indicator, ← covForm_toSection g ho hA hB hB' hγ, hi, covAdjoint_indicator g _ _ hx]
    at h1
  rw [hi] at h2
  have h3 : spinValue ((-2 : ℝ) • contractedBracket g b c i x) = -chartTurn (I := I) g ho hA P i
      (A.chart i x) ((2 : ℝ) • ∑ j, ⁅toForm (I := I) g ho hA b (A.chart i x) j,
        toForm (I := I) g ho hA c (A.chart i x) j⁆) := by
    rw [map_smul, ← h2, ← neg_smul]
    exact map_smul spinCLM _ _
  have hs : star ((-2 : ℝ) • contractedBracket g b c i x) =
      -((-2 : ℝ) • contractedBracket g b c i x) := by
    simp only [contractedBracket, star_smul_end3, star_sum_end3, star_sub_end3, star_mul,
      hb.2.2.1, hc.2.2.1, neg_mul_neg_end3]
    refine (congrArg _ ?_).trans (smul_neg (A := End3) _ _)
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    exact (congrArg _ (neg_sub _ _).symm).trans (smul_neg (A := End3) _ _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, h3] at h1
    exact ((chartTurn (I := I) g ho hA P i _).injective (neg_injective h1)).symm
  · have h4 := skewOf_spinValue (star_covAdjoint g hB' ho hD hx)
    rw [covAdjoint_indicator g _ _ hx] at h4
    rw [← h4, h1, h, ← h3, skewOf_spinValue hs]

/-- **The curvature of horizontal vectors.** -/
theorem toSection_of_isVerticalCurvature (hb : P.IsOneForm b) (hc : P.IsOneForm c)
    (h : IsVerticalCurvature g P B' b c γ) :
    toSection (I := I) g ho hA γ = (quaternionBundle (I := I) g ho hA hB).verticalCurvature
      (toForm (I := I) g ho hA (B' - B)) (toForm (I := I) g ho hA b)
        (toForm (I := I) g ho hA c) := by
  refine QuaternionBundle.eq_green (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) hirr
    (isSmooth_toSection g ho hA hB h.1) (re_toSection g ho hA γ) fun p => ?_
  have hp := inv_spec (mem_baseChart (I := I) g ho hA p)
  have h1 := (covAdjoint_covDeriv_eq_iff (I := I) g ho hA hB hB' hb hc h.1 hp.1).1 (h.2 _ _ hp.1)
  rwa [hp.2] at h1

/-- **The curvature of horizontal vectors exists.** -/
theorem isVerticalCurvature_ofSection (hb : P.IsOneForm b) (hc : P.IsOneForm c) :
    IsVerticalCurvature g P B' b c (ofSection (I := I) g ho hA P
      ((quaternionBundle (I := I) g ho hA hB).verticalCurvature (toForm (I := I) g ho hA (B' - B))
        (toForm (I := I) g ho hA b) (toForm (I := I) g ho hA c))) := by
  have hγ := isZeroForm_ofSection (I := I) g ho hA hB (QuaternionBundle.isSmooth_green
    (A := toForm (I := I) g ho hA (B' - B)) fun x => (2 : ℝ) • ∑ j,
      ⁅toForm (I := I) g ho hA b x j, toForm (I := I) g ho hA c x j⁆)
  refine ⟨hγ, fun i x hx => (covAdjoint_covDeriv_eq_iff (I := I) g ho hA hB hB' hb hc hγ hx).2 ?_⟩
  rw [toSection_ofSection g ho hA P (QuaternionBundle.re_green _)]
  exact QuaternionBundle.covDivergence_covForm_verticalCurvature
    (isSmooth_toForm g ho hA hB (isOneForm_sub hB' hB)) hirr (isConnection_toForm g ho hA hB hb)
      (isConnection_toForm g ho hA hB hc) _

end FurtherProofs.InstantonKnot.Official
