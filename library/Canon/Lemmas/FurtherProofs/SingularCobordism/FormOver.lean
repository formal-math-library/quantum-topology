/-
Self-dual two-forms of almost complex structures in orthonormal frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.OperatorFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Rotor
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.SingularCobordism.LiftBounds
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalOver

/-!
# Two-forms of almost complex structures in all frames

An almost complex structure over `ℝ × S³` which is locally Lipschitz on the orbifold of a surface is
the product with a self-dual two-form, in all orthonormal frames along a map which is a branched
double cover near the points over the surface.  This two-form has bounded derivatives off the
surface.  These are computed from the product of the two-form with the differentials of functions on
`ℝ × S³`, which are the components of the images of tangent vectors.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsFormOver`: the two-form in given frames.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsFormOver.exists_norm_gradient_le`: the bounds.
-/

open scoped Manifold ContDiff Matrix NNReal Quaternion Topology
open Filter Manifold Set
open SingularInstanton hiding frameDeriv symbolMatrix
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (fieldForm formProduct formProduct_apply productMatrix symbolMatrix)
open InstantonKnot.MetricBundle (trivial gradient_apply deriv_trivial isSmoothAt_iff isDiffAt_iff
  isSmoothAt_trivial forms_read_gradient isParallelPairing_formProduct)
open OrbifoldSpace

attribute [local instance] fact_finrank_four

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

section Manifold

variable {T : InstantonKnot.MetricFrame I (Cover I X) 4}
  {p : Cover I X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {J : Gram4} {y : Cover I X}

/-- **The product of the two-form with a differential** is the differential on the images of the
frame. -/
private theorem formProduct_gradient_apply {s : PiLp 2 fun _ : Fin 4 => ℝ}
    (hp : MDifferentiableAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y)
    (h : productMatrix s * T.derivMatrix sphereFrame.cylinder p y =
      T.derivMatrix sphereFrame.cylinder p y * (J (p y).1 (toQuaternion (p y).2))ᵀ)
    (l : ℝ × ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (μ : Fin 4) :
    formProduct ℍ[ℝ] s ((trivial T ℍ[ℝ]).gradient (l ∘ cylinderPoint ∘ p) y) μ =
      l (structureVector J (cylinderPoint (p y)) (T.derivMatrix sphereFrame.cylinder p y μ)) := by
  set D := T.derivMatrix sphereFrame.cylinder p y
  let e : Fin 4 → ℝ × ℍ[ℝ] := Fin.cons (1, 0) fun a => (0, toQuaternion (p y).2 * imUnit a)
  have he (c : Fin 4 → ℝ) : ∑ ν, c ν • e ν =
      (c 0, ∑ a : Fin 3, c a.succ • (toQuaternion (p y).2 * imUnit a)) := by
    rw [Fin.sum_univ_succ]
    refine Prod.ext ?_ ?_ <;> simp [e, Prod.fst_sum, Prod.snd_sum]
  have h1 (ν : Fin 4) : (trivial T ℍ[ℝ]).gradient (l ∘ cylinderPoint ∘ p) y ν =
      ∑ k, D ν k • l (e k) := by
    have h2 := contMDiff_cylinderPoint.mdifferentiable (by simp) (p y)
    have h3 : frameDeriv T.frame ν (cylinderPoint ∘ p) y = ∑ k, D ν k • e k := by
      rw [he, ← mfderiv_cylinderPoint_sum_frame]
      exact (mfderiv_comp_apply y h2 hp _).trans
        (congrArg _ (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T _ _ y ν))
    rw [gradient_apply, deriv_trivial]
    refine (frameDeriv_clm_apply T.frame ν l (h2.comp y hp)).trans ((congrArg l h3).trans ?_)
    simp only [map_sum, map_smul]
  refine Eq.trans ?_ (congrArg l (he (J (p y).1 (toQuaternion (p y).2) *ᵥ D μ)))
  simp only [formProduct_apply, h1, InstantonKnot.sum_smul_sum_smul, h, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => congrArg (· • l (e k)) ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun ν _ => mul_comm _ _

/-- **The two-form is smooth** off the surface. -/
private theorem isSmoothAt_form {S : Set (ℝ × ℍ[ℝ])} (hJ : IsOrbifoldComplex S J)
    (hp : ∀ᶠ z in 𝓝 y, ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ p z)
    {s : Cover I X → PiLp 2 fun _ : Fin 4 => ℝ} (hS : ∀ᶠ z in 𝓝 y, cylinderPoint (p z) ∉ S)
    (hD : ∀ᶠ z in 𝓝 y, (T.derivMatrix sphereFrame.cylinder p z).det ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, productMatrix (s z) * T.derivMatrix sphereFrame.cylinder p z =
      T.derivMatrix sphereFrame.cylinder p z * (J (p z).1 (toQuaternion (p z).2))ᵀ) :
    (trivial T ℝ).values.IsSmoothAt s y := by
  have hk := T.mem_source_index y
  set k := T.index y
  let A (z) := T.turn k z * T.derivMatrix sphereFrame.cylinder p z
  have hR (z) := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k z)).2
  have hA (i j : Fin 4) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => A z i j) y := by
    refine contMDiffAt_turn_mul (S := sphereFrame.cylinder)
      (fun _ => ⟨(), mem_univ _, fun _ _ => ?_⟩) T hp hk i j
    show InstantonKnot.cylinderTurn (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  have hA' (z) (hz : (T.derivMatrix sphereFrame.cylinder p z).det ≠ 0) : (A z).det ≠ 0 := by
    rw [Matrix.det_mul, hR, one_mul]
    exact hz
  have hJ' (i j : Fin 4) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun z => J (p z).1 (toQuaternion (p z).2) i j) y := by
    have hn (z) : ‖(cylinderPoint (p z)).2‖ = 1 := norm_toQuaternion_coe (p z).2
    have h1 (z) (hz : cylinderPoint (p z) ∉ S) : cylinderPoint (p z) ∈
        {q : ℝ × ℍ[ℝ] | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∉ S} := by
      refine ⟨norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero), ?_⟩
      rw [hn, inv_one, one_smul]
      exact hz
    have h2 := ((hJ.contDiffOn i j).contMDiffOn _ (h1 y hS.self_of_nhds)).comp y
      (contMDiff_cylinderPoint.contMDiffAt.comp y hp.self_of_nhds).contMDiffWithinAt h1
    refine (h2.contMDiffAt hS).congr_of_eventuallyEq (.of_forall fun z => ?_)
    show _ = J (cylinderPoint (p z)).1 (‖(cylinderPoint (p z)).2‖⁻¹ • (cylinderPoint (p z)).2) i j
    rw [hn, inv_one, one_smul]
    rfl
  have h1 (i : Fin 4) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z =>
      (A z * (J (p z).1 (toQuaternion (p z).2))ᵀ * (A z)⁻¹) i 0) y := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact .sum fun k _ => (ContMDiffAt.sum fun l _ => (hA i l).mul (hJ' k l)).mul
      (InstantonKnot.contMDiffAt_matrix_inv_apply hA (hA' y hD.self_of_nhds) k 0)
  refine (isSmoothAt_iff hk).2 (((PiLp.contDiff_toLp (p := 2)
    (n := ∞)).contMDiff.contMDiffAt.comp y (contMDiffAt_pi_space.2 h1)).congr_of_eventuallyEq ?_)
  filter_upwards [hD, h] with z hz h
  set w : Fin 4 → ℝ := (PropertyP.valueTurn (T.turn k z)).mulVec (s z)
  have h2 : productMatrix w * A z = A z * (J (p z).1 (toQuaternion (p z).2))ᵀ := by
    rw [← Matrix.mul_assoc, ← InstantonKnot.mul_productMatrix (T.turn_mem k z), Matrix.mul_assoc, h,
      Matrix.mul_assoc]
  refine PiLp.ext fun i => ((trivial T ℝ).values_turn_apply k z _ i).trans ?_
  show w i = (A z * (J (p z).1 (toQuaternion (p z).2))ᵀ * (A z)⁻¹) i 0
  rw [← h2, Matrix.mul_nonsing_inv_cancel_right _ _ (hA' z hz).isUnit]
  simp [productMatrix, symbolMatrix, Matrix.one_apply]

private theorem norm_le_sum {V : Type*} [NormedAddCommGroup V] {n : ℕ}
    (a : PiLp 2 fun _ : Fin n => V) : ‖a‖ ≤ ∑ i, ‖a i‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

/-- Covariant derivatives are bounded by the derivatives in a gauge. -/
private theorem exists_norm_gradient_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : InstantonKnot.MetricBundle T V)
    {k : T.Index} (hk : y ∈ T.source k) (C : Fin 4 → ℝ) (C' : ℝ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝 y, ∀ f : Cover I X → V, F.IsDiffAt f z → ‖f z‖ ≤ C' →
      (∀ i, ‖frameDeriv (T.gauge k) i (F.read k f) z‖ ≤ C i) → ‖F.gradient f z‖ ≤ B := by
  have h1 (i : Fin 4) : ∀ᶠ z in 𝓝 y, ‖F.gaugeForm k i z‖ < ‖F.gaugeForm k i y‖ + 1 :=
    (F.contMDiffAt_gaugeForm hk i).continuousAt.norm.eventually_lt_const (lt_add_one _)
  refine ⟨∑ i, (C i + (‖F.gaugeForm k i y‖ + 1) * C'), ?_⟩
  filter_upwards [(T.isOpen_source k).mem_nhds hk, eventually_all.2 h1] with z hz h2 f hf h3 h4
  rw [← (F.forms.turn k z).norm_map]
  refine (norm_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (congrArg norm (forms_read_gradient hz hf i)).trans_le ((norm_add_le _ _).trans
    (add_le_add (h4 i) (ContinuousLinearMap.le_of_opNorm_le_of_le _ (h2 i).le ?_)))
  exact ((F.turn k z).norm_map _).trans_le h3

/-- The projection of a branched double cover has a derivative which is not zero. -/
private theorem exists_frameDeriv_ne_zero {f : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    {w : Cover I X → ℂ} (hw : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p f w y)
    (T : InstantonKnot.MetricFrame I (Cover I X) 4) :
    ∃ μ, frameDeriv T.frame μ (cylinderPoint ∘ p) y ≠ 0 := by
  by_contra! h
  have hk := T.mem_source_index y
  set k := T.index y
  have h1 : (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y).toLinearMap = 0 := by
    refine ((T.isLocalFrameOn_gauge k).toBasisAt hk).ext fun i =>
      eq_zero_of_mfderiv_cylinderPoint ?_
    have h2 : frameDeriv (T.gauge k) i (cylinderPoint ∘ p) y = 0 :=
      (map_sum _ _ _).trans (Finset.sum_eq_zero fun μ _ => (map_smul _ _ _).trans
        ((congrArg _ (h μ)).trans (smul_zero _)))
    rw [frameDeriv, mfderiv_comp y (contMDiff_cylinderPoint.mdifferentiable (by simp) _)
      (hw.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))] at h2
    exact Eq.trans (by simp) h2
  have h2 : LinearIndependent ℝ fun i => frameDeriv (T.gauge k) i w y :=
    ((T.isLocalFrameOn_gauge k).linearIndependent hk).map' (mfderiv I 𝓘(ℝ, ℂ) w y).toLinearMap
      (LinearMap.ker_eq_bot'.2 fun v hv => hw.eq_zero v (congrArg (· v) h1) hv)
  simpa using h2.fintype_card_le_finrank

/-- Products with two-forms are bounded below. -/
private theorem norm_mul_norm_le {w : PiLp 2 fun _ : Fin 4 => ℝ} (hw : w 0 = 0)
    (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : ‖w‖ * ‖a‖ ≤
      ‖(formProduct ℍ[ℝ]).toContinuousBilinearMap‖ * ‖formProduct ℍ[ℝ] w a‖ := by
  obtain h0 | h0 := (norm_nonneg w).eq_or_lt
  · rw [← h0, zero_mul]
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    have h1 := (formProduct ℍ[ℝ]).toContinuousBilinearMap.le_opNorm₂ w (formProduct ℍ[ℝ] w a)
    rw [LinearMap.toContinuousBilinearMap_apply, InstantonKnot.formProduct_formProduct hw, norm_neg,
      norm_smul, norm_pow, norm_norm] at h1
    linarith

/-- A two-form which is a complex structure has length one. -/
private theorem norm_eq_one {w : PiLp 2 fun _ : Fin 4 => ℝ} (hw : w 0 = 0)
    {D A : Matrix (Fin 4) (Fin 4) ℝ} (hD : D.det ≠ 0) (hA : A * A = -1)
    (h : productMatrix w * D = D * Aᵀ) : ‖w‖ = 1 := by
  have h1 : productMatrix w * productMatrix w = -1 := by
    rw [← Matrix.mul_nonsing_inv_cancel_right D (productMatrix w * productMatrix w) hD.isUnit,
      Matrix.mul_assoc (productMatrix w), h, ← Matrix.mul_assoc, h, Matrix.mul_assoc D,
      ← Matrix.transpose_mul, hA]
    simp [Matrix.mul_nonsing_inv _ hD.isUnit]
  have h2 := congrFun (congrFun h1 0) 0
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp [Matrix.mul_apply, productMatrix, symbolMatrix, Fin.sum_univ_four, hw] at h2 ⊢
  linarith

/-- The derivatives of the map to `ℝ × S³` along the frame. -/
private theorem frameDeriv_cylinderPoint (hp : MDifferentiableAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y)
    (μ : Fin 4) : frameDeriv T.frame μ (cylinderPoint ∘ p) y =
      structureVector (fun _ _ => 1) (cylinderPoint (p y))
        (T.derivMatrix sphereFrame.cylinder p y μ) := by
  have h1 := contMDiff_cylinderPoint.mdifferentiable (by simp) (p y)
  refine ((mfderiv_comp_apply y h1 hp _).trans ((congrArg _
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T _ _ y μ)).trans
      (mfderiv_cylinderPoint_sum_frame _ _))).trans ?_
  simp only [structureVector, Matrix.one_mulVec]
  rfl

/-- The bounds on a branched double cover. -/
private theorem exists_norm_gradient_form_le [I.Boundaryless] {S U : Set (ℝ × ℍ[ℝ])}
    {ζ : ℝ → ℍ[ℝ] → ℂ} {v : Cover I X → ℂ} (hJ : IsOrbifoldComplex S J)
    (hζ : IsSurfaceFunctionOn S U ζ) (hU : cylinderPoint (p y) ∈ U)
    (hv : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ) v y)
    {s : Cover I X → PiLp 2 fun _ : Fin 4 => ℝ} (hs0 : ∀ z, s z 0 = 0) {O : Set (Cover I X)}
    (hO : IsOpen O) (h : ∀ z ∈ O, cylinderPoint (p z) ∉ S ∧
      (T.derivMatrix sphereFrame.cylinder p z).det ≠ 0 ∧
        productMatrix (s z) * T.derivMatrix sphereFrame.cylinder p z =
          T.derivMatrix sphereFrame.cylinder p z * (J (p z).1 (toQuaternion (p z).2))ᵀ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, z ∈ O → (trivial T ℝ).values.IsSmoothAt s z ∧
      ‖(trivial T ℝ).values.gradient s z‖ ≤ C := by
  set r := cylinderPoint ∘ p
  have hp := hv.eventually_contMDiffAt_proj
  have hr {z} (hz : ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ p z) :
      ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ r z := contMDiff_cylinderPoint.contMDiffAt.comp z hz
  obtain ⟨μ, hμ⟩ := exists_frameDeriv_ne_zero hv T
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hμ
  set l : ℝ × ℍ[ℝ] →L[ℝ] ℍ[ℝ] := φ.smulRight 1
  set u := (trivial T ℍ[ℝ]).gradient (l ∘ r)
  have hu {z} (hz : ContMDiffAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ p z) :
      (trivial T ℍ[ℝ]).forms.IsSmoothAt u z :=
    InstantonKnot.MetricBundle.IsSmoothAt.gradient (isSmoothAt_trivial.2
      (l.contMDiff.contMDiffAt.comp z (hr hz)))
  have hpy := hp.self_of_nhds
  have hu0 : 0 < ‖u y‖ := norm_pos_iff.2 fun h0 => hφ (by
    have h1 : u y μ = l (frameDeriv T.frame μ r y) := (deriv_trivial ..).trans
      (frameDeriv_clm_apply T.frame μ l ((hr hpy).mdifferentiableAt (by simp)))
    rw [h0] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right one_ne_zero)
  set c := fun z => formProduct ℍ[ℝ] (s z) (u z)
  have hk := T.mem_source_index y
  set k := T.index y
  have hX : ∀ᶠ z in 𝓝 y, ∀ i, ContMDiffAt I I.tangent ∞
      (fun z => (⟨z, T.gauge k i z⟩ : TangentBundle I (Cover I X))) z := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz i using
      (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hz i
  choose C hC using fun i j => exists_norm_frameDeriv_le hJ.isOrbifoldLipschitz hζ hU hv hX l i j
  set M := ‖(formProduct ℍ[ℝ]).toContinuousBilinearMap‖
  have hM (w a) : ‖formProduct ℍ[ℝ] w a‖ ≤ M * ‖w‖ * ‖a‖ :=
    (formProduct ℍ[ℝ]).toContinuousBilinearMap.le_opNorm₂ w a
  obtain ⟨B, hB⟩ := exists_norm_gradient_le (trivial T ℍ[ℝ]).forms hk (fun i => ∑ j, C i j)
    (M * (‖u y‖ + 1))
  set m := ‖(trivial T ℍ[ℝ]).forms.gradient u y‖ + 1
  refine ⟨∑ _i : Fin 4, M * (B + M * m) / (‖u y‖ / 2), ?_⟩
  filter_upwards [hB, eventually_all.2 fun i => eventually_all.2 (hC i),
    (hu hpy).continuousAt_norm.eventually_lt_const (lt_add_one _),
    (hu hpy).continuousAt_norm.eventually_const_lt (half_lt_self hu0),
    (hu hpy).gradient.continuousAt_norm.eventually_lt_const (lt_add_one _),
    (T.isOpen_source k).mem_nhds hk, hp.eventually_nhds] with z h1 h2 h3 h4 h5 h6 hpz hz
  have hOz := hO.mem_nhds hz
  have hu := hu hpz.self_of_nhds
  have hs : (trivial T ℝ).values.IsSmoothAt s z :=
    isSmoothAt_form hJ hpz (mem_of_superset hOz fun z hz => (h z hz).1)
      (mem_of_superset hOz fun z hz => (h z hz).2.1) (mem_of_superset hOz fun z hz => (h z hz).2.2)
  refine ⟨hs, ?_⟩
  have hc : (trivial T ℍ[ℝ]).forms.IsSmoothAt c z :=
    (isParallelPairing_formProduct _).isSmoothAt hs hu
  have hs1 : ‖s z‖ = 1 := norm_eq_one (hs0 z) (h z hz).2.1 (hJ.mul_self _ _ (norm_toQuaternion_coe _))
    (h z hz).2.2
  have h7 : ‖(trivial T ℍ[ℝ]).forms.gradient c z‖ ≤ B := by
    refine h1 c hc.isDiffAt ?_ fun i => (norm_le_sum _).trans (Finset.sum_le_sum fun j _ => ?_)
    · exact (hM _ _).trans (by rw [hs1, mul_one]; gcongr)
    · have h8 := (isDiffAt_iff h6).1 hc.isDiffAt
      have h9 := frameDeriv_clm_apply (T.gauge k) i (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j) h8
      refine (congrArg norm h9).symm.trans_le ?_
      refine h2 i j (h z hz).1 _
        ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j).mdifferentiableAt.comp z h8) ?_
      filter_upwards [hOz, hpz] with z' hz' hpz'
      have hpz' := hpz'.mdifferentiableAt (by simp)
      refine ⟨Matrix.vecMul (T.turn k z' j) (T.derivMatrix sphereFrame.cylinder p z'), ?_, ?_⟩
      · have h10 := structureVector_vecMul (fun _ _ => 1) (r z') (T.turn k z' j)
          (T.derivMatrix sphereFrame.cylinder p z')
        refine ((map_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => (map_smul _ _ _).trans
          (congrArg _ (frameDeriv_cylinderPoint hpz' μ)))).trans (h10.symm.trans ?_)
        simp only [structureVector, Matrix.one_mulVec]
        rfl
      · rw [structureVector_vecMul, map_sum]
        refine ((trivial T ℍ[ℝ]).forms_turn_apply k z' _ j).trans
          (Finset.sum_congr rfl fun μ _ => ?_)
        rw [map_smul]
        exact congrArg _ (formProduct_gradient_apply hpz' (h z' hz').2.2 l μ)
  refine (norm_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [gradient_apply]
  have h8 : (trivial T ℝ).values.deriv i s z 0 = 0 :=
    ((trivial T ℝ).isParallel_values_proj.deriv hs.isDiffAt i).symm.trans
      ((deriv_trivial ..).trans ((congrArg (fun f => frameDeriv T.frame i f z) (funext hs0)).trans
        (frameDeriv_fun_const ..)))
  have h9 := (isParallelPairing_formProduct (trivial T ℍ[ℝ])).deriv hs.isDiffAt hu.isDiffAt i
  have h10 : ‖formProduct ℍ[ℝ] ((trivial T ℝ).values.deriv i s z) (u z)‖ ≤ B + M * m := by
    rw [← sub_eq_iff_eq_add.2 h9]
    refine (norm_sub_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ i).trans h7)
      ((hM _ _).trans ?_))
    rw [hs1, mul_one]
    gcongr
    exact (PiLp.norm_apply_le _ i).trans h5.le
  refine (le_div_iff₀ (half_pos hu0)).2 ((mul_le_mul_of_nonneg_left h4.le (norm_nonneg _)).trans
    ((norm_mul_norm_le h8 (u z)).trans ?_))
  gcongr

end Manifold

namespace MetricFrame

/-- In the frames `T`, over the set `O`, the self-dual two-form with the components `w` is the
two-form on `M` with the matrices `B`, pulled back along the map `r`. -/
def IsFormOver {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold J ∞ M] (T : MetricFrame I X 4) (S : InstantonKnot.MetricFrame J M 4)
    (B : M → Matrix (Fin 4) (Fin 4) ℝ) (r : X → M) (w : X → PiLp 2 fun _ : Fin 3 => ℝ)
    (O : Set X) : Prop :=
  ∀ y ∈ (regular : Set (Cover I X)), proj y ∈ O → productMatrix (fieldForm (w (proj y))) =
    (T.cover.derivMatrix S (r ∘ proj) y * B (r (proj y)) *
      (T.cover.derivMatrix S (r ∘ proj) y)ᵀ)ᵀ

variable {T : MetricFrame I X 4} {r : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S U : Set (ℝ × ℍ[ℝ])} {G J : Gram4} {w : X → PiLp 2 fun _ : Fin 3 => ℝ} {O : Set X}
  {ζ : ℝ → ℍ[ℝ] → ℂ} {v : Cover I X → ℂ} {x : X}

/-- **The two-form of a locally Lipschitz almost complex structure** has bounded derivatives near
each point, off the surface. -/
theorem IsFormOver.exists_norm_gradient_le [I.Boundaryless]
    (h : T.IsFormOver sphereFrame.cylinder
      (fun p => G p.1 (toQuaternion p.2) * J p.1 (toQuaternion p.2)) r w O)
    (hT : T.IsOrthonormalOver sphereFrame.cylinder (fun p => G p.1 (toQuaternion p.2)) r O)
    (hO : IsOpen O) (hOS : ∀ x ∈ O, cylinderPoint (r x) ∉ S)
    (hr : ∀ y : Cover I X, proj y ∈ O → y ∈ regular) (hJ : IsOrbifoldComplex S J)
    (hζ : IsSurfaceFunctionOn S U ζ) (hU : cylinderPoint (r x) ∈ U)
    (hv : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) (r ∘ proj) (onCylinder ζ) v (lift x)) :
    ∃ C : ℝ≥0, ∀ᶠ z in 𝓝 x, z ∈ O →
      (MetricBundle.trivial T ℝ).values.IsSmoothAt (fun z => fieldForm (w z)) z ∧
        ‖(MetricBundle.trivial T ℝ).values.gradient (fun z => fieldForm (w z)) z‖ ≤ C := by
  have h1 (y : Cover I X) (hy : proj y ∈ O) : cylinderPoint (r (proj y)) ∉ S ∧
      (T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj) y).det ≠ 0 ∧
        productMatrix (fieldForm (w (proj y))) *
          T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj) y =
            T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj) y *
              (J (r (proj y)).1 (toQuaternion (r (proj y)).2))ᵀ := by
    have h2 := hT y (hr y hy) hy
    rw [h y (hr y hy) hy]
    set D := T.cover.derivMatrix sphereFrame.cylinder (r ∘ proj) y
    refine ⟨hOS _ hy, fun h3 => ?_, ?_⟩
    · have h4 := congrArg Matrix.det h2
      rw [Matrix.det_mul, Matrix.det_mul, h3, zero_mul, zero_mul, Matrix.det_one] at h4
      exact zero_ne_one h4
    · have h3 := congrArg Matrix.transpose h2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_one, mul_eq_one_comm] at h3
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h3 ⊢
      rw [h3, Matrix.mul_one]
  set s : X → PiLp 2 fun _ : Fin 4 => ℝ := fun z => fieldForm (w z)
  obtain ⟨C, hC⟩ := exists_norm_gradient_form_le (p := r ∘ proj) (s := s ∘ proj) hJ hζ
    (by rwa [Function.comp_apply, proj_lift]) hv (fun _ => rfl) (hO.preimage continuous_proj) h1
  refine ⟨C.toNNReal, ?_⟩
  rw [← proj_lift (I := I) x, ← map_proj_nhds, eventually_map]
  filter_upwards [hC] with z hz hzO
  have h2 : (MetricBundle.trivial T ℝ).values.cover.IsSmoothAt (s ∘ proj) z := (hz hzO).1
  have h3 : ‖(MetricBundle.trivial T ℝ).values.cover.gradient (s ∘ proj) z‖ ≤ C := (hz hzO).2
  have h4 := MetricBundle.isSmoothAt_proj.2 h2
  exact ⟨h4, (congrArg norm h4.isDiffAt.gradient_eventuallyEq.self_of_nhds).trans_le
    (h3.trans C.le_coe_toNNReal)⟩

end MetricFrame

end FurtherProofs.Orbifold
