/-
The differential operators on the forms of a bifold bundle as operators on functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EuclideanFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms

/-!
# Differential operators in the frames

The covariant derivative, the exterior derivative and the formal adjoint of the covariant derivative
on the forms of a bifold bundle are those of the quaternion bundle.

## Main definitions

* `toTwoForm`: the components of a two-form in the frames of the cover.

## Main results

* `deriv_toSection`: the covariant derivative of a section.
* `extDeriv_toForm`: the exterior derivative of a one-form.
* `divergence_toForm`: the divergence of a one-form is minus its covariant adjoint.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {i j : A.Index} {p : M}

/-- The derivative of a function of the coordinates. -/
theorem frameDeriv_comp_inv (hA : ∀ i, Convex ℝ (A.domain i)) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (a : ι) {u : Coord n → W}
    (hi : p ∈ A.chart i '' A.domain i) (hu : DifferentiableAt ℝ u (inv A i p)) :
    frameDeriv e a (fun q => u (inv A i q)) p =
      fderiv ℝ u (inv A i p) (coordinates A i p (e a p)) := by
  have h := mfderiv_comp p hu.mdifferentiableAt
    (((wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (I := I) (hA i)).isOpen_baseSet.mem_nhds hi)).mdifferentiableAt (by simp))
  exact (congrArg (fun f : TangentSpace I p →L[ℝ] W => f (e a p)) h).trans (by
    rw [mfderiv_eq_fderiv]; rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The value of the covariant derivative of a section on a tangent vector. -/
theorem formValue_covDeriv {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) (v : TangentSpace I p) :
    spinValue (formValue (covDeriv B γ) i p v) =
      spinValue (fderiv ℝ (γ i) (inv A i p) (coordinates A i p v)) +
        imAction (formValue B i p v) (spinValue (γ i (inv A i p))) := by
  have hs := star_formValue hB.2.2.1 i p v
  rw [imAction_of_skew hs, ← spin_bracket hs (hγ.2.2.1 i _)]
  refine Eq.trans (congrArg spinValue ?_) (map_add spinCLM _ _)
  have h : fderiv ℝ (γ i) (inv A i p) (coordinates A i p v) =
      ∑ μ, coordinates A i p v μ • pderiv μ (γ i) (inv A i p) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (coordinates A i p v)]
    simp [map_sum, pderiv]
  rw [h, formValue_apply, formValue_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_mul_end3, mul_smul_end3, ← smul_sub_end3, covDeriv]
  exact smul_add _ _ _

variable [LindelofSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Only the values of a form on the charts matter. -/
theorem formValue_indicator (b : FrameOneForm A) (hi : p ∈ A.chart i '' A.domain i)
    (v : TangentSpace I p) :
    formValue (fun i => (A.domain i).indicator (b i)) i p v = formValue b i p v := by
  simp only [formValue_apply, indicator_of_mem (inv_spec hi).1]

/-- Only the values of a form on the charts matter. -/
theorem toForm_indicator (b : FrameOneForm A) :
    toForm (I := I) g ho hA (fun i => (A.domain i).indicator (b i)) = toForm (I := I) g ho hA b :=
  funext fun p => PiLp.ext fun _ =>
    congrArg spinValue (formValue_indicator b (mem_baseChart g ho hA p) _)

/-- A section in a gauge. -/
theorem read_toSection (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    {k : (frameCover (I := I) g ho hA).Index} (hk : p ∈ A.chart k.1 '' A.domain k.1) :
    (quaternionBundle g ho hA hB).read k (toSection g ho hA γ) =ᶠ[𝓝 p]
      fun q => spinCLM (γ k.1 (inv A k.1 q)) := by
  filter_upwards [(A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk] with q hq
  exact (turn_eq_chartTurn g ho hA hB hq _).trans (chartTurn_toSection g ho hA hγ hq)

/-- **The covariant derivative of a section.** -/
theorem deriv_toSection (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (p : M) (j : Fin n) :
    (quaternionBundle (I := I) g ho hA hB).deriv j (toSection (I := I) g ho hA γ) p =
      toForm (I := I) g ho hA (covDeriv B γ) p j := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set k := (frameCover (I := I) g ho hA).first p
  have hk : p ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart g ho hA p
  have hr := read_toSection g ho hA hB hγ hk
  have hγk : DifferentiableAt ℝ (γ k.1) (inv A k.1 p) := ((hγ.1 k.1).contDiffAt
    ((A.isOpen_domain k.1).mem_nhds (inv_spec hk).1)).differentiableAt (by simp)
  have h1 : frameDeriv T.frame j ((quaternionBundle g ho hA hB).read k (toSection g ho hA γ)) p =
      fderiv ℝ (fun x => spinCLM (γ k.1 x)) (inv A k.1 p) (coordinates A k.1 p (T.frame j p)) :=
    (congrArg (fun f : TangentSpace I p →L[ℝ] ℍ[ℝ] => f (T.frame j p)) hr.mfderiv_eq).trans
      (frameDeriv_comp_inv hA T.frame j hk (spinCLM.differentiableAt.comp _ hγk))
  have h2 := MetricBundle.turn_deriv hk ((isSmooth_toSection g ho hA hB hγ).isDiffAt p) j
  have h3 : (quaternionBundle g ho hA hB).turn k p (toForm g ho hA (covDeriv B γ) p j) =
      spinValue (formValue (covDeriv B γ) k.1 p (T.frame j p)) := by
    rw [← toForm_indicator, ← formValue_indicator _ hk]
    exact (turn_eq_chartTurn g ho hA hB hk _).trans
      (chartTurn_toForm g ho hA hB (isOneForm_covDeriv hB hγ) hk j)
  refine ((quaternionBundle g ho hA hB).turn k p).injective ?_
  rw [h2, h3, formValue_covDeriv hB hγ, h1, hr.self_of_nhds]
  refine congrArg (· + _) ?_
  have h4 := spinCLM.hasFDerivAt.comp (inv A k.1 p) hγk.hasFDerivAt
  exact congrArg (fun f : Coord n →L[ℝ] ℍ[ℝ] => f _) h4.fderiv

omit [LindelofSpace M] in
/-- The bracket of the vector fields of a chart. -/
theorem coordinates_mlieBracket (hA : ∀ i, Convex ℝ (A.domain i)) (hi : p ∈ A.chart i '' A.domain i)
    (a b : Fin n) :
    coordinates A i p (VectorField.mlieBracket I (chartFrame (I := I) g i a) (chartFrame g i b) p) =
      fderiv ℝ (column g i b) (inv A i p) (column g i a (inv A i p)) -
        fderiv ℝ (column g i a) (inv A i p) (column g i b (inv A i p)) := by
  have hd (a : Fin n) : DifferentiableAt ℝ (column g i a) (inv A i p) :=
    ((contDiffOn_column g i a).contDiffAt
      ((A.isOpen_domain i).mem_nhds (inv_spec hi).1)).differentiableAt (by simp)
  have hV (a : Fin n) : MDifferentiableAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n).tangent
      (fun x => (⟨x, column g i a x⟩ : TangentBundle 𝓘(ℝ, Coord n) (Coord n))) (inv A i p) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 (((contDiffOn_column g i a).contDiffAt
      ((A.isOpen_domain i).mem_nhds (inv_spec hi).1)))).mdifferentiableAt (by simp)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have h := VectorField.mpullback_mlieBracket (I := I) (n := ∞) (hV a) (hV b)
    ((wholeSection (hA i)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA i)).isOpen_baseSet.mem_nhds hi)) (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  obtain ⟨L, hL, -⟩ := exists_equiv_coordinates (I := I) (hA i) hi
  have h1 : (coordinates A i p).inverse = L.symm := by
    rw [← hL]
    exact ContinuousLinearMap.inverse_equiv L
  have h2 (v : Coord n) : coordinates A i p (L.symm v) = v :=
    (congrArg (fun f : TangentSpace I p →L[ℝ] Coord n => f (L.symm v)) hL.symm).trans
      (L.apply_symm_apply v)
  exact (congrArg (coordinates A i p) (h.symm.trans (DFunLike.congr_fun h1 _))).trans
    ((h2 _).trans (congrFun (VectorField.mlieBracketWithin_univ.symm.trans
      (VectorField.mlieBracketWithin_eq_lieBracketWithin.trans
        VectorField.lieBracketWithin_univ)) _))

/-- The frame of a gauge is that of its chart. -/
theorem gauge_eq {k : (frameCover (I := I) g ho hA).Index} (hk : p ∈ A.chart k.1 '' A.domain k.1)
    (i : Fin n) : (frameCover (I := I) g ho hA).toMetricFrame.gauge k i p = chartFrame g k.1 i p :=
  ((frameCover (I := I) g ho hA).frame_eq_sum hk i).symm

/-- **The structure functions of a gauge** in the coordinates of its chart. -/
theorem sum_bracket_smul_column {k : (frameCover (I := I) g ho hA).Index}
    (hk : p ∈ A.chart k.1 '' A.domain k.1) (i j : Fin n) :
    ∑ m, (frameCover (I := I) g ho hA).toMetricFrame.bracket k i j m p •
        column g k.1 m (inv A k.1 p) =
      fderiv ℝ (column g k.1 j) (inv A k.1 p) (column g k.1 i (inv A k.1 p)) -
        fderiv ℝ (column g k.1 i) (inv A k.1 p) (column g k.1 j (inv A k.1 p)) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  have he (i : Fin n) : T.gauge k i =ᶠ[𝓝 p] chartFrame g k.1 i := by
    filter_upwards [(A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk] with q hq
    exact gauge_eq g ho hA hq i
  have h := (T.isLocalFrameOn_gauge k).coeff_sum_eq
    (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j)) hk
  have h1 := congrArg (coordinates A k.1 p) h
  rw [(he i).mlieBracket_vectorField_eq (he j), coordinates_mlieBracket g hA hk, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, gauge_eq g ho hA hk, coordinates_chartFrame g (hA k.1) hk]
  refine congrArg (· • _) ?_
  exact congrArg ((T.isLocalFrameOn_gauge k).coeff m p) ((he i).mlieBracket_vectorField_eq (he j))

/-- The frame at a point is that of the first gauge. -/
theorem turn_first (p : M) : (frameCover (I := I) g ho hA).turn
    ((frameCover (I := I) g ho hA).first p) p = 1 := by
  ext a b
  have hk := (frameCover (I := I) g ho hA).mem_source_first p
  rw [(frameCover (I := I) g ho hA).turn_eq_coeff hk, IsLocalFrameOn.coeff_self _ hk,
    Matrix.one_apply]

/-- The value of a two-form on two vectors of the frame. -/
def toTwoForm (β : FrameTwoForm A) (i j : Fin n) (p : M) : ℍ[ℝ] :=
  ∑ μ, ∑ ν, (column g (baseChart (I := I) g ho hA p) i
      (inv A (baseChart (I := I) g ho hA p) p) μ *
    column g (baseChart (I := I) g ho hA p) j (inv A (baseChart (I := I) g ho hA p) p) ν) •
      spinValue (β (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p) μ ν)

/-- The derivative along a gauge of a component of a form of its chart. -/
theorem frameDeriv_sum_column {k : (frameCover (I := I) g ho hA).Index}
    (hk : p ∈ A.chart k.1 '' A.domain k.1) {β : Coord n → Fin n → End3}
    (hβ : ∀ μ, ContDiffOn ℝ ∞ (fun z => β z μ) (A.domain k.1)) (i j : Fin n) :
    frameDeriv ((frameCover (I := I) g ho hA).toMetricFrame.gauge k) i
        (fun q => ∑ μ, column g k.1 j (inv A k.1 q) μ • spinCLM (β (inv A k.1 q) μ)) p =
      fderiv ℝ (fun z => ∑ μ, column g k.1 j z μ • spinCLM (β z μ)) (inv A k.1 p)
        (column g k.1 i (inv A k.1 p)) := by
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hk).1
  have h1 : DifferentiableAt ℝ (fun z => ∑ μ, column g k.1 j z μ • spinCLM (β z μ))
      (inv A k.1 p) :=
    (ContDiffAt.sum fun μ _ => ((contDiffAt_euclidean.1 ((contDiffOn_column g k.1 j).contDiffAt hd)
      μ).smul (spinCLM.contDiff.contDiffAt.comp _ ((hβ μ).contDiffAt hd)))).differentiableAt
        (by simp)
  refine (frameDeriv_comp_inv hA _ i hk h1).trans ?_
  rw [gauge_eq g ho hA hk, coordinates_chartFrame g (hA k.1) hk]

/-- The derivative of a component of a one-form in a gauge. -/
theorem frameDeriv_read_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    {k : (frameCover (I := I) g ho hA).Index} (hk : p ∈ A.chart k.1 '' A.domain k.1) (i j : Fin n) :
    frameDeriv ((frameCover (I := I) g ho hA).toMetricFrame.gauge k) i
        (fun q => (quaternionBundle g ho hA hB).forms.read k (toForm g ho hA b) q j) p =
      fderiv ℝ (fun z => ∑ μ, column g k.1 j z μ • spinCLM (b k.1 z μ)) (inv A k.1 p)
        (column g k.1 i (inv A k.1 p)) := by
  have h : (fun q => (quaternionBundle g ho hA hB).forms.read k (toForm g ho hA b) q j) =ᶠ[𝓝 p]
      fun q => ∑ μ, column g k.1 j (inv A k.1 q) μ • spinCLM (b k.1 (inv A k.1 q) μ) := by
    filter_upwards [(A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk] with q hq
    rw [read_toForm g ho hA hB hb hq, ← spinCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _
  exact (congrArg (fun f : TangentSpace I p →L[ℝ] ℍ[ℝ] => f _) h.mfderiv_eq).trans
    (frameDeriv_sum_column g ho hA hk (hb.1 k.1) i j)

/-- The potential of the connection in a gauge. -/
theorem sum_turn_form (hB : P.IsConnection B) {k : (frameCover (I := I) g ho hA).Index}
    (hk : p ∈ A.chart k.1 '' A.domain k.1) (i : Fin n) {a : End3} (ha : star a = -a) :
    ∑ j, (frameCover (I := I) g ho hA).toMetricFrame.turn k p i j •
        (quaternionBundle g ho hA hB).form k j p (spinValue a) =
      ∑ μ, column g k.1 i (inv A k.1 p) μ •
        spinValue (B k.1 (inv A k.1 p) μ * a - a * B k.1 (inv A k.1 p) μ) := by
  have h := formValue_apply B k.1 p (chartFrame (I := I) g k.1 i p)
  rw [coordinates_chartFrame g (hA k.1) hk] at h
  have h1 : ∑ j, (frameCover (I := I) g ho hA).toMetricFrame.turn k p i j •
      (quaternionBundle g ho hA hB).form k j p (spinValue a) =
        imAction (formValue B k.1 p (chartFrame g k.1 i p)) (spinValue a) := by
    have h2 := (frameCover (I := I) g ho hA).frame_eq_sum hk i
    rw [show chartFrame g k.1 i p = _ from h2, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]; rfl
  rw [h1, h, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, LinearMap.smul_apply, imAction_of_skew (hB.2.2.1 _ _ _), spin_bracket
    (hB.2.2.1 _ _ _) ha]

/-- **The exterior derivative of a one-form.** -/
theorem extDeriv_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (i j : Fin n) (p : M) :
    (quaternionBundle (I := I) g ho hA hB).extDeriv (toForm (I := I) g ho hA b) i j p =
      toTwoForm (I := I) g ho hA (covCurl B b) i j p := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle (I := I) g ho hA hB
  set k := (frameCover (I := I) g ho hA).first p
  have hk : p ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart g ho hA p
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := MetricBundle.sum_turn_extDeriv (F := F.toMetricBundle) hk
    ((isSmooth_toForm g ho hA hB hb).isDiffAt p) i j
  have h1 : T.turn k p = 1 := turn_first g ho hA p
  have h2 : F.turn k p (F.extDeriv (toForm g ho hA b) i j p) =
      F.extDeriv (toForm g ho hA b) i j p :=
    (turn_eq_chartTurn g ho hA hB hk _).trans (chartTurn_baseChart g ho hA P p _)
  have h3 : ∑ q, ∑ r, (T.turn k p i q * T.turn k p j r) •
      F.turn k p (F.extDeriv (toForm g ho hA b) q r p) = F.extDeriv (toForm g ho hA b) i j p := by
    rw [h1, ← h2]
    simp [Matrix.one_apply]
  set y := inv A k.1 p
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hk).1
  have hb' (μ : Fin n) : DifferentiableAt ℝ (fun z => b k.1 z μ) y :=
    ((hb.1 k.1 μ).contDiffAt hd).differentiableAt (by simp)
  have hβ (μ : Fin n) : HasFDerivAt (fun z => spinCLM (b k.1 z μ))
      (spinCLM.comp (fderiv ℝ (fun z => b k.1 z μ) y)) y :=
    spinCLM.hasFDerivAt.comp y (hb' μ).hasFDerivAt
  have hc (i : Fin n) : DifferentiableAt ℝ (column g k.1 i) y :=
    ((contDiffOn_column g k.1 i).contDiffAt hd).differentiableAt (by simp)
  have hr (i : Fin n) : F.forms.read k (toForm g ho hA b) p i =
      ∑ μ, column g k.1 i y μ • spinCLM (b k.1 y μ) := by
    rw [read_toForm g ho hA hB hb hk, ← spinCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _
  have h4 := curl_frame (β := fun z μ => spinCLM (b k.1 z μ)) hc (fun μ => (hβ μ).differentiableAt)
    (sum_bracket_smul_column g ho hA hk i j)
  rw [← frameDeriv_read_toForm g ho hA hB hb hk, ← frameDeriv_read_toForm g ho hA hB hb hk] at h4
  simp only [← hr] at h4
  have h5 (i j : Fin n) :
      ∑ q, T.turn k p i q • F.form k q p (F.forms.read k (toForm g ho hA b) p j) =
      ∑ μ, ∑ ν, (column g k.1 i y μ * column g k.1 j y ν) •
        spinValue (B k.1 y μ * b k.1 y ν - b k.1 y ν * B k.1 y μ) := by
    have hs : star (∑ ν, column g k.1 j y ν • b k.1 y ν) =
        -∑ ν, column g k.1 j y ν • b k.1 y ν := by
      rw [star_sum_end3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => by rw [star_smul_end3, hb.2.2.1, smul_neg]
    rw [read_toForm g ho hA hB hb hk, sum_turn_form g ho hA hB hk i hs]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (congrArg _ (map_sum spinCLM _ Finset.univ)).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_mul_end3, mul_smul_end3, ← smul_sub_end3, map_smul, smul_smul]
    rfl
  have h6 : ∑ μ, ∑ ν, (column g k.1 j y μ * column g k.1 i y ν) •
      spinValue (B k.1 y μ * b k.1 y ν - b k.1 y ν * B k.1 y μ) =
      ∑ μ, ∑ ν, (column g k.1 i y μ * column g k.1 j y ν) •
        spinValue (B k.1 y ν * b k.1 y μ - b k.1 y μ * B k.1 y ν) := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [← h3, h, h4, h5, h5, h6]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← smul_sub, ← smul_add]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => congrArg _ ?_
  have h7 (μ ν : Fin n) : pderiv μ (fun z => spinCLM (b k.1 z ν)) y =
      spinCLM (pderiv μ (fun z => b k.1 z ν) y) :=
    congrArg (fun L : Coord n →L[ℝ] ℍ[ℝ] => L (EuclideanSpace.single μ 1)) (hβ ν).fderiv
  rw [h7, h7]
  simp only [← spinCLM_apply, ← map_sub, ← map_add]
  exact congrArg spinCLM (add_sub_assoc _ _ _).symm

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The root is symmetric. -/
theorem transpose_root {x : Coord n} (hx : x ∈ A.domain i) : (root g i x)ᵀ = root g i x := by
  have h : (root g i x).PosDef := ((exists_root g i).choose_spec.2 x hx).1
  simpa using h.isHermitian.eq

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The square of the root. -/
theorem root_mul_root {x : Coord n} (hx : x ∈ A.domain i) :
    root g i x * root g i x = (g.gram i x)⁻¹ :=
  ((exists_root g i).choose_spec.2 x hx).2

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The metric on covectors is the sum of the squares of the frame. -/
theorem inv_gram_apply {x : Coord n} (hx : x ∈ A.domain i) (μ ν : Fin n) :
    (g.gram i x)⁻¹ μ ν = ∑ a, root g i x μ a * root g i x ν a := by
  rw [← root_mul_root g hx, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg _ (congrFun (congrFun (transpose_root g hx) ν) a)

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The determinant of the root is positive. -/
theorem det_root_pos {x : Coord n} (hx : x ∈ A.domain i) : 0 < (root g i x).det :=
  ((exists_root g i).choose_spec.2 x hx).1.det_pos

omit [LindelofSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The volume density of a chart. -/
theorem inv_det_root {x : Coord n} (hx : x ∈ A.domain i) :
    (root g i x).det⁻¹ = Real.sqrt (g.gram i x).det := by
  have h := congrArg Matrix.det (root_mul_root g hx)
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h
  rw [← inv_inv (g.gram i x).det, ← h, Real.sqrt_inv, Real.sqrt_mul_self (det_root_pos g hx).le]

/-- **The formal adjoint of the covariant derivative.** -/
theorem divergence_toForm (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (p : M) : (quaternionBundle (I := I) g ho hA hB).divergence (toForm (I := I) g ho hA b) p =
      -toSection (I := I) g ho hA (covAdjoint g B b) p := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle (I := I) g ho hA hB
  set k := (frameCover (I := I) g ho hA).first p
  have hk : p ∈ A.chart k.1 '' A.domain k.1 := mem_baseChart g ho hA p
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := MetricBundle.turn_divergence (F := F.toMetricBundle) hk
    ((isSmooth_toForm g ho hA hB hb).isDiffAt p)
  have h2 : F.turn k p (F.divergence (toForm g ho hA b) p) = F.divergence (toForm g ho hA b) p :=
    (turn_eq_chartTurn g ho hA hB hk _).trans (chartTurn_baseChart g ho hA P p _)
  rw [← h2, h]
  set y := inv A k.1 p
  have hy : y ∈ A.domain k.1 := (inv_spec hk).1
  have hd := (A.isOpen_domain k.1).mem_nhds hy
  have hb' (μ : Fin n) : DifferentiableAt ℝ (fun z => b k.1 z μ) y :=
    ((hb.1 k.1 μ).contDiffAt hd).differentiableAt (by simp)
  have hβ (μ : Fin n) : DifferentiableAt ℝ (fun z => spinCLM (b k.1 z μ)) y :=
    spinCLM.differentiableAt.comp y (hb' μ)
  have hR (μ i : Fin n) : DifferentiableAt ℝ (fun z => root g k.1 z μ i) y :=
    (((exists_root g k.1).choose_spec.1 μ i).contDiffAt hd).differentiableAt (by simp)
  have hr (i : Fin n) : F.forms.read k (toForm g ho hA b) p i =
      ∑ μ, column g k.1 i y μ • spinCLM (b k.1 y μ) := by
    rw [read_toForm g ho hA hB hb hk, ← spinCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun μ _ => map_smul _ _ _
  have h4 := divergence_frame (R := root g k.1) (c := column g k.1)
    (β := fun z μ => spinCLM (b k.1 z μ)) (fun _ _ _ => rfl) hR (det_root_pos g hy).ne'.isUnit
    (fun m i => sum_bracket_smul_column g ho hA hk m i) hβ
  have h5 (i : Fin n) : frameDeriv (T.gauge k) i
      (fun q => F.forms.read k (toForm g ho hA b) q i) p =
        fderiv ℝ (fun z => ∑ μ, column g k.1 i z μ • spinCLM (b k.1 z μ)) y (column g k.1 i y) :=
    frameDeriv_read_toForm g ho hA hB hb hk i i
  simp only [← h5, ← hr] at h4
  have h6 (μ : Fin n) : pderiv μ (fun z => (root g k.1 z).det⁻¹ •
      ∑ ν, (root g k.1 z * (root g k.1 z)ᵀ) μ ν • spinCLM (b k.1 z ν)) y =
        spinCLM (pderiv μ (raised g b k.1 μ) y) := by
    have h8 : (fun z => (root g k.1 z).det⁻¹ •
        ∑ ν, (root g k.1 z * (root g k.1 z)ᵀ) μ ν • spinCLM (b k.1 z ν)) =ᶠ[𝓝 y]
          fun z => spinCLM (raised g b k.1 μ z) := by
      filter_upwards [hd] with z hz
      rw [transpose_root g hz, root_mul_root g hz, inv_det_root g hz, raised, map_smul, map_sum]
      simp only [map_smul]
    have h9 : DifferentiableAt ℝ (raised g b k.1 μ) y := by
      have h10 : DifferentiableAt ℝ (fun z => (root g k.1 z).det⁻¹ •
          ∑ ν, (∑ i, root g k.1 z μ i * root g k.1 z ν i) • b k.1 z ν) y := by
        have hdet : DifferentiableAt ℝ (fun z => (root g k.1 z).det) y := by
          simp only [Matrix.det_apply]
          fun_prop
        exact (hdet.fun_inv (det_root_pos g hy).ne').fun_smul (by fun_prop)
      refine h10.congr_of_eventuallyEq ?_
      filter_upwards [hd] with z hz
      simp only [raised, ← inv_det_root g hz, inv_gram_apply g hz]
    have h10 := (spinCLM.hasFDerivAt.comp y h9.hasFDerivAt).fderiv
    exact congrArg (fun L : Coord n →L[ℝ] ℍ[ℝ] => L (EuclideanSpace.single μ 1))
      (h8.fderiv_eq.trans h10)
  have h7 : ∑ i, ∑ q, T.turn k p i q • F.form k q p (F.forms.read k (toForm g ho hA b) p i) =
      (root g k.1 y).det • ∑ μ, spinCLM (B k.1 y μ * raised g b k.1 μ y -
        raised g b k.1 μ y * B k.1 y μ) := by
    have h8 (i : Fin n) : star (∑ ν, column g k.1 i y ν • b k.1 y ν) =
        -∑ ν, column g k.1 i y ν • b k.1 y ν := by
      rw [star_sum_end3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => by rw [star_smul_end3, hb.2.2.1, smul_neg]
    have h9 (μ : Fin n) : (root g k.1 y).det • raised g b k.1 μ y =
        ∑ i, column g k.1 i y μ • ∑ ν, column g k.1 i y ν • b k.1 y ν := by
      rw [raised, ← inv_det_root g hy, smul_smul, mul_inv_cancel₀ (det_root_pos g hy).ne', one_smul]
      have h10 (ν : Fin n) : (g.gram k.1 y)⁻¹ μ ν • b k.1 y ν =
          ∑ i, column g k.1 i y μ • column g k.1 i y ν • b k.1 y ν := by
        rw [inv_gram_apply g hy]
        exact Finset.sum_smul.trans (Finset.sum_congr rfl fun i _ => mul_smul _ _ (b k.1 y ν))
      simp only [h10, Finset.smul_sum]
      exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    have h10 (i : Fin n) := (congrArg (fun q => ∑ j, T.turn k p i j • F.form k j p q)
      (read_toForm g ho hA hB hb hk i)).trans (sum_turn_form g ho hA hB hk i (h8 i))
    refine (Finset.sum_congr rfl fun i _ => h10 i).trans ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← map_smul, smul_sub_end3, ← mul_smul_end3, ← smul_mul_end3, h9, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_end3, smul_mul_end3, ← smul_sub_end3, map_smul]
    rfl
  rw [Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) h4 h7).trans ?_
  simp only [h6]
  rw [← smul_add, ← Finset.sum_add_distrib]
  have h11 : covAdjoint g B b k.1 y = -((root g k.1 y).det • ∑ μ, (pderiv μ (raised g b k.1 μ) y +
      (B k.1 y μ * raised g b k.1 μ y - raised g b k.1 μ y * B k.1 y μ))) := by
    rw [covAdjoint, ← inv_det_root g hy, inv_inv]
  have h12 : toSection g ho hA (covAdjoint g B b) p = spinCLM (covAdjoint g B b k.1 y) := rfl
  rw [h12, h11, map_neg, neg_neg, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun μ _ => (map_add spinCLM _ _).symm)

end FurtherProofs.InstantonKnot.Official
