/-
Developing maps of flat connections on star-shaped parts of the cone over the 3-sphere.
-/
import Canon.InstantonFloer.Frame
import Canon.Lemmas.Analysis.LineTransport
import Canon.Lemmas.InstantonFloer.HolonomySeries
import Canon.Lemmas.InstantonFloer.HopfModel.Homotopy
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Star

/-!
# Developing maps of flat connections on the 3-sphere

A connection form on an open subset `V` of the sphere pulls back along `y ↦ y / |y|` to a 1-form
`radialForm B` on the cone over `V` in `ℍ`, which is flat if the connection is.  Over an open
star-shaped part `O` of the cone the transport along the segments from the centre is then a
developing map: a smooth function `W` with unit values and `dW = -ω W`.

## Main results

* `GaugeAnalysis.HopfFlat.radialForm_flat`: the pullback of a flat connection is flat.
* `GaugeAnalysis.HopfFlat.exists_isDeveloping`: developing maps on star-shaped open sets.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Metric Filter SingularInstanton

noncomputable section

namespace GaugeAnalysis.HopfFlat

/-- The pullback along `y ↦ y / |y|` of the coframe of the left-invariant frame: the value at a
vector `v` at `y` is `⟪y u_a, v⟫ / |y|²`. -/
def coframe (a : Fin 3) (y : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℝ :=
  (‖y‖ ^ 2)⁻¹ • innerSL ℝ (y * imUnit a)

/-- The pullback along `y ↦ y / |y|` of a connection form of the sphere. -/
def radialForm (B : Form) (y : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ a, (coframe a y).smulRight (B a (‖y‖⁻¹ • y))

variable {B : Form} {V O : Set ℍ[ℝ]} {y : ℍ[ℝ]}

/-- Left multiplication by `y` multiplies inner products by `|y|²`. -/
theorem inner_mul_mul_left (y p q : ℍ[ℝ]) : ⟪y * p, y * q⟫ = ‖y‖ ^ 2 * ⟪p, q⟫ := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', inner_eq_components,
    inner_eq_components]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- At `y P` the coframe takes the components of `P`. -/
theorem coframe_mul (a : Fin 3) (hy : y ≠ 0) (P : ℍ[ℝ]) :
    coframe a y (y * P) = ⟪imUnit a, P⟫ := by
  have h : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
  simp only [coframe, smul_apply, innerSL_apply_apply, inner_mul_mul_left, smul_eq_mul]
  field_simp

/-- The value of the pullback on a vector. -/
theorem radialForm_apply (B : Form) (y v : ℍ[ℝ]) :
    radialForm B y v = ∑ a, coframe a y v • B a (‖y‖⁻¹ • y) := by
  simp [radialForm]

/-- The pullback takes imaginary values where the form does. -/
theorem re_radialForm (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) (hy : ‖y‖⁻¹ • y ∈ V) (v : ℍ[ℝ]) :
    (radialForm B y v).re = 0 := by
  simp [radialForm_apply, Fin.sum_univ_three, hre _ _ hy]

/-- Along a curve on the sphere the pullback gives the value of the form on the velocity. -/
theorem alongCurve_eq_radialForm (B : Form) (c : ℝ → ℍ[ℝ]) {τ : ℝ} (hc : ‖c τ‖ = 1) :
    alongCurve B c τ = radialForm B (c τ) (deriv c τ) := by
  simp only [alongCurve, radialForm_apply, Fin.sum_univ_three, coframe,
    innerSL_apply_apply, hc, one_pow, inv_one, one_smul]
  congr 2
  · congr 1
    simp [inner_eq_components, re_imUnit, imUnit_coords]
    ring
  · congr 1
    simp [inner_eq_components, re_imUnit, imUnit_coords]
    ring
  · simp [inner_eq_components, re_imUnit, imUnit_coords]
    ring

/-- At a point of the sphere the pullback takes the components of the form on the frame. -/
theorem radialForm_frame (B : Form) (b : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    radialForm B x (x * imUnit b) = B b x := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  simp only [radialForm_apply, coframe_mul _ hx0, hx, inv_one, one_smul, Fin.sum_univ_three]
  fin_cases b <;> simp [norm_imUnit, inner_eq_components, re_imUnit, imUnit_coords]

/-- The extension along rays of a smooth component is smooth over an open part of the cone. -/
theorem contDiffAt_component (hB : ∀ a, SmoothOn (B a) V) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) (hy : y ∈ O) (a : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => B a (‖z‖⁻¹ • z)) y :=
  (hB a y (hOV y hy).2).contDiffAt (mem_of_superset (hO.mem_nhds hy) fun z hz => (hOV z hz).2)

/-- The pullback is smooth over an open part of the cone. -/
theorem contDiffAt_radialForm (hB : ∀ a, SmoothOn (B a) V) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) (hy : y ∈ O) :
    ContDiffAt ℝ ∞ (radialForm B) y := by
  refine ContDiffAt.sum fun a _ => ContDiffAt.smulRight ?_ (contDiffAt_component hB hO hOV hy a)
  exact ((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero _ (norm_ne_zero_iff.2 (hOV y hy).1))).smul
    ((innerSL ℝ (E := ℍ[ℝ])).contDiff.contDiffAt.comp y
      (contDiffAt_id.mul contDiffAt_const))

/-- The extension along rays of a component has the frame derivatives as differential. -/
theorem fderiv_component (hB : ∀ a, SmoothOn (B a) V) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) (hy : y ∈ O) (a : Fin 3) (P : ℍ[ℝ]) :
    fderiv ℝ (fun z => B a (‖z‖⁻¹ • z)) y (y * P) =
      ∑ b, ⟪imUnit b, P⟫ • frameDeriv b (B a) (‖y‖⁻¹ • y) := by
  set f : ℍ[ℝ] → ℍ[ℝ] := fun z => B a (‖z‖⁻¹ • z) with hfdef
  have hf := ((contDiffAt_component hB hO hOV hy a).differentiableAt (by simp)).hasFDerivAt
  have hy0 := (hOV y hy).1
  have hb : ∀ b, fderiv ℝ f y (y * imUnit b) = frameDeriv b (B a) (‖y‖⁻¹ • y) := fun b => by
    rw [← frameDeriv_eq_of_hasFDerivAt b hf, frameDeriv, frameDeriv]
    congr 1
    funext s
    rw [smul_mul_assoc]
    simp only [norm_frameCurve]
  have hr : fderiv ℝ f y y = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => y + s • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add y
    have h2 := hf.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h3 : (f ∘ fun s : ℝ => y + s • y) =ᶠ[𝓝 0] fun _ => f y := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      have hp : 0 < 1 + s := by linarith
      simp only [hfdef, Function.comp_apply, show y + s • y = (1 + s) • y by
        rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos hp, smul_smul, mul_inv]
      congr 2
      field_simp
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (f y)).congr_of_eventuallyEq h3)
  have hP : P = P.re • (1 : ℍ[ℝ]) + ∑ b, ⟪imUnit b, P⟫ • imUnit b := by
    ext <;> simp [Fin.sum_univ_three, inner_eq_components, re_imUnit, imUnit_coords]
  conv_lhs => rw [hP]
  simp [mul_add, Finset.mul_sum, map_add, map_sum, hb, hr]

/-- The differential of the pullback, evaluated on the vector `y Q`, in the direction `y P`. -/
theorem fderiv_radialForm (hB : ∀ a, SmoothOn (B a) V) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) (hy : y ∈ O) (P Q : ℍ[ℝ]) :
    fderiv ℝ (radialForm B) y (y * P) (y * Q) =
      ∑ a, ((-2 * P.re * ⟪imUnit a, Q⟫ + ⟪P * imUnit a, Q⟫) • B a (‖y‖⁻¹ • y) +
        ⟪imUnit a, Q⟫ • ∑ b, ⟪imUnit b, P⟫ • frameDeriv b (B a) (‖y‖⁻¹ • y)) := by
  have hy0 := (hOV y hy).1
  set v := y * P with hv
  set w := y * Q with hw
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hd := ((contDiffAt_radialForm hB hO hOV hy).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => radialForm B (y + s • v) w)
      (fderiv ℝ (radialForm B) y v w) 0 :=
    (ContinuousLinearMap.apply ℝ ℍ[ℝ] w).hasFDerivAt.comp_hasDerivAt 0
      (hd.comp_hasDerivAt_of_eq 0 hline (by simp))
  have hn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy0)
  refine h1.unique ?_
  simp only [radialForm_apply]
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hk : HasDerivAt (fun s : ℝ => coframe a (y + s • v) w)
      (-(2 * ⟪y, v⟫) / (‖y‖ ^ 2) ^ 2 * ⟪y * imUnit a, w⟫ +
        (‖y‖ ^ 2)⁻¹ * ⟪v * imUnit a, w⟫) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (‖y + s • v‖ ^ 2)⁻¹)
        (-(2 * ⟪y, v⟫) / (‖y‖ ^ 2) ^ 2) 0 := by
      simpa [Pi.inv_def] using hline.norm_sq.inv (by simpa using hn)
    have h3 : HasDerivAt (fun s : ℝ => ⟪(y + s • v) * imUnit a, w⟫) ⟪v * imUnit a, w⟫ 0 := by
      simpa using (hline.mul_const (imUnit a)).inner ℝ (hasDerivAt_const (0 : ℝ) w)
    simpa [coframe, Pi.mul_def] using h2.mul h3
  have hf := ((contDiffAt_component hB hO hOV hy a).differentiableAt (by simp)).hasFDerivAt
  refine (hk.smul (hf.comp_hasDerivAt_of_eq 0 hline (by simp))).congr_deriv ?_
  simp only [zero_smul, add_zero, Function.comp_apply]
  rw [hv, hw, fderiv_component hB hO hOV hy, mul_assoc, inner_mul_mul_left,
    inner_mul_mul_left, coframe_mul _ hy0]
  have e : ⟪y, y * P⟫ = ‖y‖ ^ 2 * P.re := by
    conv_lhs => rw [show ⟪y, y * P⟫ = ⟪y * 1, y * P⟫ by rw [mul_one]]
    rw [inner_mul_mul_left]
    simp [inner_eq_components]
  rw [e, add_comm]
  congr 2
  field_simp

/-- **The pullback of a flat connection is flat.** -/
theorem radialForm_flat (hB : ∀ a, SmoothOn (B a) V)
    (hflat : ∀ a, ∀ x ∈ V, curvatureForm B a x = 0) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) (hy : y ∈ O) (v w : ℍ[ℝ]) :
    fderiv ℝ (radialForm B) y v w - fderiv ℝ (radialForm B) y w v =
      radialForm B y w * radialForm B y v - radialForm B y v * radialForm B y w := by
  have hy0 := (hOV y hy).1
  obtain ⟨P, rfl⟩ : ∃ P, v = y * P := ⟨y⁻¹ * v, (mul_inv_cancel_left₀ hy0 v).symm⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, w = y * Q := ⟨y⁻¹ * w, (mul_inv_cancel_left₀ hy0 w).symm⟩
  have hc : ∀ a : Fin 3, frameDeriv (a + 1) (B (a + 2)) (‖y‖⁻¹ • y) =
      frameDeriv (a + 2) (B (a + 1)) (‖y‖⁻¹ • y) + (2 : ℝ) • B a (‖y‖⁻¹ • y) -
        (B (a + 1) (‖y‖⁻¹ • y) * B (a + 2) (‖y‖⁻¹ • y) -
          B (a + 2) (‖y‖⁻¹ • y) * B (a + 1) (‖y‖⁻¹ • y)) := fun a => by
    have h := hflat a _ (hOV y hy).2
    rw [curvatureForm, Ring.lie_def] at h
    rw [← sub_eq_zero, ← h]
    abel
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Fin.reduceAdd, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    at h0 h1 h2
  simp only [fderiv_radialForm hB hO hOV hy, radialForm_apply, coframe_mul _ hy0,
    Fin.sum_univ_three, h0, h1, h2, smul_add, smul_sub, smul_smul, add_mul, mul_add,
    smul_mul_smul_comm, inner_eq_components, re_imUnit, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, imUnit_coords]
  module

/-- A developing map of the connection form `B` over the part `O` of the cone: a smooth function
with unit values whose differential is `-ω W` for the pullback `ω` of the form. -/
structure IsDeveloping (B : Form) (O : Set ℍ[ℝ]) (W : ℍ[ℝ] → ℍ[ℝ]) : Prop where
  /-- The map is smooth. -/
  smooth : ContDiffOn ℝ ∞ W O
  /-- The values are unit quaternions. -/
  norm_eq : ∀ y ∈ O, ‖W y‖ = 1
  /-- The map is parallel. -/
  fderiv_apply : ∀ y ∈ O, ∀ v, fderiv ℝ W y v = -(radialForm B y v * W y)

/-- The field of transport along segments. -/
def segmentField (B : Form) (p : ℍ[ℝ] × ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] × ℍ[ℝ] :=
  (ContinuousLinearMap.id ℝ ℍ[ℝ]).prod
    (-((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p.2).comp (radialForm B p.1))

/-- The value of the field of transport along segments on a vector. -/
theorem segmentField_apply (B : Form) (p : ℍ[ℝ] × ℍ[ℝ]) (v : ℍ[ℝ]) :
    segmentField B p v = (v, -(radialForm B p.1 v * p.2)) := by
  simp [segmentField]

/-- The field of transport along segments is smooth. -/
theorem contDiffOn_segmentField (hB : ∀ a, SmoothOn (B a) V) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) :
    ContDiffOn ℝ ∞ (segmentField B) (O ×ˢ Set.univ) := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [segmentField_apply]
  intro p hp
  exact (contDiffAt_const.prodMk ((((contDiffAt_radialForm hB hO hOV hp.1).comp p
    contDiffAt_fst).clm_apply contDiffAt_const).mul contDiffAt_snd).neg).contDiffWithinAt

/-- On a star-shaped part of the cone the transport along the segments from the centre is smooth,
has unit values and is parallel along the segments. -/
theorem exists_segmentTransport (hB : ∀ a, SmoothOn (B a) V)
    (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) {c : ℍ[ℝ]} (hc : StarConvex ℝ c O) :
    ∃ W : ℍ[ℝ] → ℍ[ℝ], ContDiffOn ℝ ∞ W O ∧ (∀ y ∈ O, ‖W y‖ = 1) ∧
      ∀ y ∈ O, fderiv ℝ W y (y - c) = -(radialForm B y (y - c) * W y) := by
  have hseg : ∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1, c + t • (y - c) ∈ O := fun y hy t ht =>
    hc.add_smul_sub_mem hy ht.1 ht.2
  let β : ℍ[ℝ] → ℝ → Unit → ℍ[ℝ] := fun y t _ =>
    radialForm B (c + (Set.projIcc 0 1 zero_le_one t : ℝ) • (y - c)) (y - c)
  have hu : ∀ y ∈ O, ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ (∀ t, ‖u t‖ = 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt u (-(radialForm B (c + t • (y - c)) (y - c) * u t)) t := by
    intro y hy
    have hin : ∀ t : ℝ, c + (Set.projIcc 0 1 zero_le_one t : ℝ) • (y - c) ∈ O := fun t =>
      hseg y hy _ (Set.projIcc 0 1 zero_le_one t).2
    have hω : ContinuousOn (fun z => radialForm B z (y - c)) O := fun z hz =>
      (((contDiffAt_radialForm hB hO hOV hz).clm_apply contDiffAt_const).continuousAt
        ).continuousWithinAt
    have hcont : Continuous (Function.uncurry (β y)) :=
      (hω.comp_continuous (continuous_const.add ((continuous_subtype_val.comp
        continuous_projIcc).smul continuous_const)) hin).comp continuous_fst
    have hline : Continuous fun t : ℝ => c + t • (y - c) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hω.comp hline.continuousOn fun t ht => hseg y hy t ht)
    have hM' : ∀ t, ‖β y t ()‖ ≤ M := fun t => hM _ (Set.projIcc 0 1 zero_le_one t).2
    refine ⟨fun t => seriesTransport (β y) 1 t (), seriesTransport_zero _ _,
      norm_seriesTransport_one hcont hM' fun t => re_radialForm hre (hOV _ (hin t)).2 _,
      fun t ht => ?_⟩
    refine (hasDerivAt_seriesTransport hcont hM' 1 t).congr_deriv ?_
    simp only [β, one_smul, Set.projIcc_of_mem zero_le_one ht, neg_mul]
  choose! u h0 hn hd using hu
  have hL := contDiffOn_segmentField hB hO hOV
  have hOo : IsOpen (O ×ˢ (Set.univ : Set ℍ[ℝ])) := hO.prod isOpen_univ
  have hcurve : ∀ y ∈ O, ∀ k ∈ Set.Icc (0 : ℝ) 1,
      LineTransport.IsCurve (O ×ˢ Set.univ) (segmentField B) (k • (y - c))
        fun t => (c + t • k • (y - c), u y (k * t)) := by
    intro y hy k hk t ht
    have hkt : k * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hk.1 ht.1, mul_le_one₀ hk.2 ht.1 ht.2⟩
    have e : c + t • k • (y - c) = c + (k * t) • (y - c) := by rw [smul_smul, mul_comm t k]
    refine ⟨⟨by simpa [e] using hseg y hy _ hkt, trivial⟩, ?_⟩
    rw [segmentField_apply]
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id t).smul_const (k • (y - c))).const_add c
    have hsc := (hd y hy (k * t) hkt).scomp t ((hasDerivAt_id t).const_mul k)
    refine hsc.congr_deriv ?_
    simp only [mul_one, e, map_smul, smul_mul_assoc, smul_neg]
  let W : ℍ[ℝ] → ℍ[ℝ] := fun y =>
    (LineTransport.endPoint (O ×ˢ Set.univ) (segmentField B) (c, 1) (y - c)).2
  have hW : ∀ y ∈ O, ∀ t ∈ Set.Icc (0 : ℝ) 1, W (c + t • (y - c)) = u y t := fun y hy t ht => by
    simp only [W, add_sub_cancel_left]
    rw [LineTransport.endPoint_eq hOo hL (hcurve y hy t ht) (x := (c, 1))
      (by simp [h0 y hy])]
    simp
  have hW1 : ∀ y ∈ O, W y = u y 1 := fun y hy => by
    simpa using hW y hy 1 (Set.right_mem_Icc.2 zero_le_one)
  have hsm : ContDiffOn ℝ ∞ W O := fun y hy => by
    have h1 := LineTransport.contDiffAt_endPoint hOo hL
      (hcurve y hy 1 (Set.right_mem_Icc.2 zero_le_one))
    simp only [zero_smul, add_zero, one_smul, one_mul, h0 y hy] at h1
    exact ((h1.comp y (f := fun z : ℍ[ℝ] => ((c, (1 : ℍ[ℝ])), z - c))
      (contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const))).snd).contDiffWithinAt
  refine ⟨W, hsm, fun y hy => (hW1 y hy) ▸ hn y hy 1, fun y hy => ?_⟩
  have hWd := ((hsm.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => c + t • (y - c)) (y - c) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (y - c)).const_add c
  have h1 := (hWd.comp_hasDerivAt_of_eq 1 hline (by simp)).hasDerivWithinAt (s := Set.Icc 0 1)
  have h2 : HasDerivWithinAt (W ∘ fun t : ℝ => c + t • (y - c))
      (-(radialForm B y (y - c) * u y 1)) (Set.Icc 0 1) 1 := by
    refine HasDerivWithinAt.congr ?_ (fun t ht => hW y hy t ht)
      (hW y hy 1 (Set.right_mem_Icc.2 zero_le_one))
    simpa using (hd y hy 1 (Set.right_mem_Icc.2 zero_le_one)).hasDerivWithinAt
  rw [hW1 y hy]
  exact (uniqueDiffOn_Icc zero_lt_one 1 (Set.right_mem_Icc.2 zero_le_one)).eq_deriv _ h1 h2

/-- **Developing maps.**  A flat connection has a developing map over every open star-shaped
part of the cone over its domain. -/
theorem exists_isDeveloping (hB : ∀ a, SmoothOn (B a) V)
    (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) (hflat : ∀ a, ∀ x ∈ V, curvatureForm B a x = 0)
    (hO : IsOpen O) (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) {c : ℍ[ℝ]} (hc : StarConvex ℝ c O) :
    ∃ W : ℍ[ℝ] → ℍ[ℝ], IsDeveloping B O W := by
  obtain ⟨W, hsm, hn, hrad⟩ := exists_segmentTransport hB hre hO hOV hc
  refine ⟨W, hsm, hn, fun y hy h => ?_⟩
  set v := y - c with hvdef
  set γ : ℝ → ℍ[ℝ] := fun t => c + t • v with hγdef
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ O := fun t ht =>
    hc.add_smul_sub_mem hy ht.1 ht.2
  set Φ : ℍ[ℝ] → ℍ[ℝ] := fun z => fderiv ℝ W z h + radialForm B z h * W z with hΦdef
  have hΦ : ∀ z ∈ O, ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasFDerivAt Φ L z ∧
      L (z - c) = -Φ z - radialForm B z (z - c) * Φ z := by
    intro z hz
    have hW2 : ContDiffAt ℝ ∞ W z := hsm.contDiffAt (hO.mem_nhds hz)
    have hWd := (hW2.differentiableAt (by simp)).hasFDerivAt
    have hDW := ((hW2.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
    have hω := ((contDiffAt_radialForm hB hO hOV hz).differentiableAt (by simp)).hasFDerivAt
    have happ : ∀ u, HasFDerivAt (fun z => fderiv ℝ W z u)
        ((ContinuousLinearMap.apply ℝ ℍ[ℝ] u).comp (fderiv ℝ (fderiv ℝ W) z)) z := fun u =>
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] u).hasFDerivAt.comp z hDW
    have hωu := (ContinuousLinearMap.apply ℝ ℍ[ℝ] h).hasFDerivAt.comp z hω
    have hL := (happ h).add (hωu.mul' hWd)
    refine ⟨_, hL, ?_⟩
    -- the derivative of the radial identity in the direction `h`
    have hl : HasFDerivAt (fun z => fderiv ℝ W z (z - c))
        ((fderiv ℝ W z).comp (ContinuousLinearMap.id ℝ ℍ[ℝ]) +
          (fderiv ℝ (fderiv ℝ W) z).flip (z - c)) z :=
      hDW.clm_apply ((hasFDerivAt_id z).sub_const c)
    have hr := ((hω.clm_apply ((hasFDerivAt_id z).sub_const c)).mul' hWd).neg
    have key := hl.unique (hr.congr_of_eventuallyEq
      (mem_of_superset (hO.mem_nhds hz) fun w hw => hrad w hw))
    have key' := congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L h) key
    simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.flip_apply, smul_apply,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at key'
    have hsym : fderiv ℝ (fderiv ℝ W) z (z - c) h = fderiv ℝ (fderiv ℝ W) z h (z - c) :=
      (hW2.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _
    simp only [hΦdef, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Function.comp_apply]
    rw [hsym, hrad z hz, eq_sub_of_add_eq' key', mul_neg]
    have hfl := eq_add_of_sub_eq (radialForm_flat hB hflat hO hOV hz (z - c) h)
    rw [hfl]
    simp only [mul_add, add_mul, sub_mul, mul_assoc]
    abel
  set ψ : ℝ → ℍ[ℝ] := fun t => star (W (γ t)) * (t • Φ (γ t)) with hψdef
  have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ 0 (Set.Icc 0 1) t := by
    intro t ht
    have hz := hmem t ht
    have hγ : HasDerivAt γ v t := by
      simpa [hγdef] using ((hasDerivAt_id t).smul_const v).const_add c
    have hWγ : HasDerivWithinAt (fun s => W (γ s))
        (fderiv ℝ W (γ t) v) (Set.Icc 0 1) t :=
      (((hsm.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        hγ).hasDerivWithinAt
    obtain ⟨L, hL, hLv⟩ := hΦ _ hz
    have e : γ t - c = t • v := add_sub_cancel_left _ _
    have hstar : HasDerivAt (fun s => star (W (γ s))) (star (fderiv ℝ W (γ t) v)) t :=
      hasDerivAt_star (((hsm.contDiffAt (hO.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t hγ)
    refine ((hstar.mul ((hasDerivAt_id' t).smul (hL.comp_hasDerivAt t hγ))).congr_deriv
      ?_).hasDerivWithinAt
    rw [e, map_smul, map_smul, smul_mul_assoc] at hLv
    simp only [Pi.smul_apply', one_smul, Function.comp_apply, hLv]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_smul] at hLv
      simp [eq_comm] at hLv
      rw [← hLv]
      simp
    · have hWv : fderiv ℝ W (γ t) v = -(radialForm B (γ t) v * W (γ t)) := by
        have h1 := hrad _ hz
        rw [e, map_smul, map_smul, smul_mul_assoc, ← smul_neg] at h1
        exact smul_right_injective _ ht0 h1
      rw [hWv, star_neg, star_mul,
        Quaternion.star_eq_neg.2 (re_radialForm hre (hOV _ hz).2 v)]
      simp only [mul_add, mul_sub, mul_neg, neg_neg, mul_assoc, mul_smul_comm]
      abel
  have h10 : ψ 1 = ψ 0 := constant_of_has_deriv_right_zero
    (fun t ht => (hψ t ht).continuousWithinAt)
    (fun t ht => ((hψ t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))) 1 (Set.right_mem_Icc.2 zero_le_one)
  have hγ1 : γ 1 = y := by simp [hγdef, hvdef]
  simp only [hψdef, zero_smul, mul_zero, one_smul, hγ1, mul_eq_zero, star_eq_zero] at h10
  have hne : W y ≠ 0 := fun e => by simpa [e] using hn y hy
  exact eq_neg_of_add_eq_zero_left (h10.resolve_left hne)

end GaugeAnalysis.HopfFlat
