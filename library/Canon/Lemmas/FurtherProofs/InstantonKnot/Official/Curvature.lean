/-
The curvature of the connections of a bifold bundle, and the Hodge star of its two-forms.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.ThreeJacobian
import Canon.Lemmas.GaugeAnalysis.WebElliptic.ThreeJacobian
import Canon.Lemmas.GaugeAnalysis.WebElliptic.ThreeJacobian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Calculus

/-!
# The curvature in the frames

The curvature of a connection of a bifold bundle is that of the quaternion bundle, and in dimension
three the Hodge star of a two-form consists of its values on pairs of vectors of the frame.

## Main results

* `localForm_toForm`: a connection in a gauge.
* `curvature_toForm`: its curvature.
* `toForm_starTwo`: the Hodge star.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {i j : A.Index} {p : M}
  [LindelofSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B B' : FrameOneForm A}

/-- The potential of the reference connection. -/
theorem potential_eq (hB : P.IsConnection B) (k : (frameCover (I := I) g ho hA).Index)
    (j : Fin n) (p : M) :
    (quaternionBundle (I := I) g ho hA hB).potential k j p =
      spinValue (formValue B k.1 p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p)) := by
  set F := quaternionBundle (I := I) g ho hA hB
  set v := (frameCover (I := I) g ho hA).toMetricFrame.frame j p
  have h1 : (F.potential k j p).re = 0 := F.re_potential k j p
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie ?_ fun q => ?_)
  · exact (Quaternion.re_sub _ _).trans (by rw [h1, spin_re, sub_zero])
  · have h2 : F.potential k j p * q - q * F.potential k j p =
        spinValue (formValue B k.1 p v) * q - q * spinValue (formValue B k.1 p v) :=
      (F.form_apply k j p q).symm.trans (imAction_of_skew (star_formValue hB.2.2.1 k.1 p v) q)
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h2, sub_self]

/-- **A connection in a gauge.** -/
theorem localForm_toForm (hB : P.IsConnection B) (hB' : P.IsConnection B')
    {k : (frameCover (I := I) g ho hA).Index}
    (q : (frameCover (I := I) g ho hA).toMetricFrame.piece k) (i : Fin n) :
    (quaternionBundle (I := I) g ho hA hB).localForm k (toForm (I := I) g ho hA (B' - B)) i q =
      ∑ μ, column g k.1 i (inv A k.1 (q : M)) μ • spinCLM (B' k.1 (inv A k.1 (q : M)) μ) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle (I := I) g ho hA hB
  have hk : (q : M) ∈ A.chart k.1 '' A.domain k.1 := q.2
  have h1 : ∑ j, T.turn k q i j • F.turn k q (toForm (I := I) g ho hA (B' - B) q j) =
      spinValue (∑ μ, column g k.1 i (inv A k.1 (q : M)) μ • (B' - B) k.1 (inv A k.1 (q : M)) μ) :=
    read_toForm g ho hA hB (isOneForm_sub hB' hB) hk i
  have h2 : ∑ j, T.turn k q i j • F.potential k j q =
      spinValue (formValue B k.1 (q : M) (chartFrame g k.1 i (q : M))) := by
    rw [show chartFrame g k.1 i (q : M) = _ from (frameCover (I := I) g ho hA).frame_eq_sum hk i,
      map_sum, ← spinCLM_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [potential_eq]
    exact ((congrArg spinCLM (map_smul (formValue B k.1 (q : M)) _ _)).trans
      (map_smul spinCLM _ _)).symm
  have h3 := formValue_apply B k.1 (q : M) (chartFrame (I := I) g k.1 i (q : M))
  rw [coordinates_chartFrame g (hA k.1) hk] at h3
  rw [h3] at h2
  have h4 : F.localForm k (toForm (I := I) g ho hA (B' - B)) i q =
      ∑ j, T.turn k q i j • F.potential k j q +
        ∑ j, T.turn k q i j • F.turn k q (toForm (I := I) g ho hA (B' - B) q j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
  rw [h4, h1, h2, ← spinCLM_apply, ← spinCLM_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, map_smul, ← smul_add, ← map_add]
  exact congrArg (fun a => _ • spinCLM a) (add_sub_cancel _ _)

/-- **The curvature of a connection.** -/
theorem curvature_toForm [BoundarylessManifold I M] (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (i j : Fin n) (p : M) :
    (quaternionBundle (I := I) g ho hA hB).curvature (toForm (I := I) g ho hA (B' - B)) i j p =
      toTwoForm (I := I) g ho hA (curvature B') i j p := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle (I := I) g ho hA hB
  set k := (frameCover (I := I) g ho hA).first p
  have hk : p ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart g ho hA p
  set a := toForm (I := I) g ho hA (B' - B)
  have hb := isOneForm_sub hB' hB
  have ha : F.forms.IsDiffAt a p := (isSmooth_toForm g ho hA hB hb).isDiffAt p
  have hk' : p ∈ T.piece k := hk
  have h := QuaternionBundle.sum_turn_curvature (F := F) (k := k) (x := ⟨p, hk'⟩) ha i j
  have h1 : T.turn k p = 1 := turn_first g ho hA p
  have h2 : F.turn k p (F.curvature a i j p) = F.curvature a i j p :=
    (turn_eq_chartTurn g ho hA hB hk _).trans (chartTurn_baseChart g ho hA P p _)
  have h3 : ∑ q, ∑ r, (T.turn k p i q * T.turn k p j r) • F.turn k p (F.curvature a q r p) =
      F.curvature a i j p := by
    rw [h1, ← h2]
    simp [Matrix.one_apply]
  set y := inv A k.1 p
  set φ : Fin n → M → ℍ[ℝ] := fun i q =>
    ∑ μ, column g k.1 i (inv A k.1 q) μ • spinCLM (B' k.1 (inv A k.1 q) μ)
  have h4 : F.localForm k a = fun i (q : T.piece k) => φ i q :=
    funext fun i => funext fun q => localForm_toForm g ho hA hB hB' q i
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hk).1
  have hb' (μ : Fin n) : DifferentiableAt ℝ (fun z => B' k.1 z μ) y :=
    ((hB'.1 k.1 μ).contDiffAt hd).differentiableAt (by simp)
  have hβ (μ : Fin n) : HasFDerivAt (fun z => spinCLM (B' k.1 z μ))
      (spinCLM.comp (fderiv ℝ (fun z => B' k.1 z μ) y)) y :=
    spinCLM.hasFDerivAt.comp y (hb' μ).hasFDerivAt
  have hc (i : Fin n) : DifferentiableAt ℝ (column g k.1 i) y :=
    ((contDiffOn_column g k.1 i).contDiffAt hd).differentiableAt (by simp)
  have h5 (i : Fin n) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (φ i) p := by
    have h : DifferentiableAt ℝ (fun z => ∑ μ, column g k.1 i z μ • spinCLM (B' k.1 z μ)) y :=
      DifferentiableAt.fun_sum fun μ _ => (differentiableAt_euclidean.1 (hc i) μ).smul
        (hβ μ).differentiableAt
    exact MDifferentiableAt.comp (f := inv A k.1) p h.mdifferentiableAt
      (((wholeSection (hA k.1)).contMDiffOn_toFun.contMDiffAt
        ((wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hk)).mdifferentiableAt (by simp))
  have h6 (i j : Fin n) : frameDeriv (T.gaugeFrame k) i (fun q : T.piece k => φ j q) ⟨p, hk'⟩ =
      fderiv ℝ (fun z => ∑ μ, column g k.1 j z μ • spinCLM (B' k.1 z μ)) y (column g k.1 i y) :=
    (MetricFrame.frameDeriv_gaugeFrame_eq (x := ⟨p, hk'⟩) (h5 j) i).trans
      (frameDeriv_sum_column g ho hA hk (hB'.1 k.1) i j)
  have h7 := curl_frame (β := fun z μ => spinCLM (B' k.1 z μ)) hc (fun μ => (hβ μ).differentiableAt)
    (sum_bracket_smul_column g ho hA hk i j)
  have h8 : ∑ m, structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m ⟨p, hk'⟩ • φ m p =
      ∑ m, T.bracket k i j m p • φ m p :=
    Finset.sum_congr rfl fun m _ => congrArg (· • φ m p)
      (T.structureFunction_gaugeFrame k i j m ⟨p, hk'⟩)
  have h9 : ⁅φ i p, φ j p⁆ = ∑ μ, ∑ ν, (column g k.1 i y μ * column g k.1 j y ν) •
      spinValue (B' k.1 y μ * B' k.1 y ν - B' k.1 y ν * B' k.1 y μ) := by
    have h (μ ν : Fin n) := spin_bracket (hB'.2.2.1 k.1 y μ) (hB'.2.2.1 k.1 y ν)
    simp only [h, Ring.lie_def, smul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine (Finset.sum_mul_sum _ _ _ _).trans ?_
      simp only [smul_mul_smul_comm]
      rfl
    · refine (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_comm.trans ?_)
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        (smul_mul_smul_comm _ _ _ _).trans (congrArg (· • _) (mul_comm _ _))
  rw [← h3, h, h4, PropertyP.curvature, PropertyP.extDeriv, h6, h6, h8, h7, h9]
  simp only [← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => congrArg _ ?_
  have h10 (μ ν : Fin n) : pderiv μ (fun z => spinCLM (B' k.1 z ν)) y =
      spinCLM (pderiv μ (fun z => B' k.1 z ν) y) :=
    congrArg (fun L : Coord n →L[ℝ] ℍ[ℝ] => L (EuclideanSpace.single μ 1)) (hβ ν).fderiv
  rw [h10, h10]
  simp only [← spinCLM_apply, ← map_sub, ← map_add]
  rfl

section Three

variable {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LindelofSpace M] in
/-- The inverse of the root in terms of the metric. -/
theorem adjugate_root {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (a d : Fin 3) :
    (root g i x).adjugate a d =
      (Real.sqrt (g.gram i x).det)⁻¹ * ∑ μ, root g i x μ a * g.gram i x μ d := by
  have h0 : IsUnit (g.gram i x).det := (g.posDef_gram i x hx).det_pos.ne'.isUnit
  have h1 : root g i x * (root g i x * g.gram i x) = 1 := by
    rw [← mul_assoc, root_mul_root g hx, Matrix.nonsing_inv_mul _ h0]
  have h2 : (root g i x).adjugate = (root g i x).det • (root g i x * g.gram i x) := by
    rw [← mul_one (root g i x).adjugate, ← h1, ← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      one_mul]
  rw [h2, ← inv_det_root g hx, inv_inv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun μ _ => ?_)
  exact congrArg (· * _) (congrFun (congrFun (transpose_root g hx) a) μ).symm

/-- **The Hodge star of a two-form.** -/
theorem toForm_starTwo {β : FrameTwoForm A} (hβ : ∀ i x μ ν, β i x ν μ = -β i x μ ν) (i : Fin 3)
    (p : M) : toForm (I := I) g ho hA (starTwo g β) p i =
      toTwoForm (I := I) g ho hA β (i + 1) (i + 2) p := by
  set k := baseChart (I := I) g ho hA p
  have hk : p ∈ A.chart k '' A.domain k := mem_baseChart g ho hA p
  set y := inv A k p
  have h1 := formValue_apply (starTwo g β) k p (chartFrame (I := I) g k i p)
  rw [coordinates_chartFrame g (hA k) hk] at h1
  have hd (a : Fin 3) : β k y a a = 0 := by
    have h : β k y a a + β k y a a = 0 := eq_neg_iff_add_eq_zero.1 (hβ k y a a)
    exact (smul_right_injective End3 (two_ne_zero (α := ℝ))).eq_iff.1 (by simpa [two_smul] using h)
  have h2 := sum_pullback_pair (root g k y) (β k y) (hβ k y) hd i
  have h3 : formValue (starTwo g β) k p (chartFrame (I := I) g k i p) =
      ∑ a, ∑ b, (root g k y a (i + 1) * root g k y b (i + 2)) • β k y a b := by
    rw [h1, h2]
    simp only [starTwo, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => (Finset.sum_smul).symm.trans (congrArg (· • _) ?_)
    rw [adjugate_root g (inv_spec hk).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => mul_left_comm _ _ _
  refine (congrArg spinCLM h3).trans ((map_sum spinCLM _ _).trans ?_)
  refine Finset.sum_congr rfl fun a _ => (map_sum spinCLM _ _).trans ?_
  exact Finset.sum_congr rfl fun b _ => map_smul spinCLM _ _

end Three

end FurtherProofs.InstantonKnot.Official
