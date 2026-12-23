/-
Parallel frames along a parallel section of a flat connection of a bifold bundle.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.WebLiftCalculus

/-!
# Frames along a parallel section

A flat connection of an `SO(3)` bifold bundle has on each small ball of a chart a gauge by unit
quaternions which carries it to zero.  A parallel section of the adjoint bundle is then constant,
and where it does not vanish the gauge may be chosen so that the section points along the first
axis.  The change between two such gauges, through a quaternion over the change of frames, commutes
with that axis and is locally constant up to sign, and locally constant where the quaternion
depends continuously on the point.

## Main definitions

* `GaugeAnalysis.AxisFrame`: a gauge in which a parallel section points along the first axis.
* `GaugeAnalysis.AxisFrame.twist`: the change between two gauges.

## Main results

* `GaugeAnalysis.exists_axisFrame`: gauges near a point where the section does not vanish.
* `GaugeAnalysis.AxisFrame.twist_sign`, `GaugeAnalysis.AxisFrame.twist_const`: the changes are constant.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

/-! ### Quaternions -/

/-- The conjugate of a real multiple of a quaternion is that multiple of the conjugate. -/
local instance starModule_quaternion : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r q => by simp [Quaternion.star_smul]⟩

/-- The first axis of the imaginary quaternions. -/
def axisUnit : ℍ[ℝ] := imQuaternion (EuclideanSpace.single 0 1)

/-- A quaternion that commutes with the first axis has no other components. -/
theorem imJ_imK_of_commute_axis {q : ℍ[ℝ]} (h : q * axisUnit = axisUnit * q) :
    q.imJ = 0 ∧ q.imK = 0 := by
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp [axisUnit, im_re, im_imI, im_imJ, im_imK] at hj hk
  constructor <;> linarith

/-- An imaginary quaternion is turned by a unit quaternion onto the first axis. -/
theorem exists_conj_eq_axis {n : ℍ[ℝ]} (hn : n.re = 0) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ p * n * star p = ‖n‖ • axisUnit := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨1, norm_one, by simp⟩
  have hsq : n * n = -((‖n‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    have h1 : star n = -n := Quaternion.star_eq_neg.2 hn
    have h2 := Quaternion.self_mul_star n
    rw [h1, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h2
    rw [sq, ← h2, neg_neg]
  by_cases hd : ‖n‖ • axisUnit + n = 0
  · have hax : ‖axisUnit‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def']
      simp [axisUnit, im_re, im_imI, im_imJ, im_imK]
    refine ⟨imQuaternion (EuclideanSpace.single 1 1), ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def']
      simp [im_re, im_imI, im_imJ, im_imK]
    · rw [eq_neg_of_add_eq_zero_right hd, norm_neg, norm_smul, norm_norm, hax, mul_one]
      ext <;> simp [axisUnit, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
  · set d := ‖n‖ • axisUnit + n with hdd
    have hax : axisUnit * axisUnit = -1 := by
      ext <;> simp [axisUnit, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
    have hcomm : d * n = (‖n‖ • axisUnit) * d := by
      have h1 : (‖n‖ • axisUnit) * (‖n‖ • axisUnit) = -((‖n‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
        rw [smul_mul_smul_comm, hax, ← sq, smul_neg, ← Quaternion.coe_mul_eq_smul, mul_one]
      rw [hdd, add_mul, mul_add, hsq, h1, add_comm]
    have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
    refine ⟨‖d‖⁻¹ • d, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd0], ?_⟩
    have hu : (‖d‖⁻¹ • d) * star (‖d‖⁻¹ • d) = 1 :=
      (unit_mul_star (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd0])).1
    rw [smul_mul_assoc _ d n, hcomm, ← mul_smul_comm, mul_assoc, hu, mul_one]

/-- Two unit quaternions with the same conjugation are equal up to sign. -/
theorem eq_or_neg_of_conj_eq {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h : ∀ v, p * imQuaternion v * star p = q * imQuaternion v * star q) : p = q ∨ p = -q := by
  set r := star q * p with hr
  have hqs := unit_mul_star hq
  have hps := unit_mul_star hp
  have hc : ∀ v, r * imQuaternion v = imQuaternion v * r := fun v => by
    have e := congrArg (fun z => star q * z * p) (h v)
    simp only [mul_assoc, hps.2, mul_one] at e
    rw [← mul_assoc (star q) q, hqs.2, one_mul, ← mul_assoc (star q) p] at e
    simpa [hr, mul_assoc] using e
  have h0 := hc (EuclideanSpace.single 0 1)
  have h1 := hc (EuclideanSpace.single 1 1)
  have a := congrArg QuaternionAlgebra.imJ h0
  have b := congrArg QuaternionAlgebra.imK h0
  have c := congrArg QuaternionAlgebra.imK h1
  simp [im_re, im_imI, im_imJ, im_imK, Quaternion.imJ_mul, Quaternion.imK_mul] at a b c
  have hrr : r = (r.re : ℍ[ℝ]) := by ext <;> simp <;> linarith
  have hn : ‖r‖ = 1 := by rw [hr, norm_mul, norm_star, hp, hq, one_mul]
  rw [hrr, Quaternion.norm_coe, Real.norm_eq_abs] at hn
  have hpr : p = q * r := by rw [hr, ← mul_assoc, hqs.1, one_mul]
  rcases (abs_eq zero_le_one).1 hn with e | e
  · left; rw [hpr, hrr, e]; simp
  · right; rw [hpr, hrr, e]; simp

/-- The spin value of a skew map vanishes only with the map. -/
theorem spinValue_eq_zero {a : End3} (ha : star a = -a) (h : spinValue a = 0) : a = 0 := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  rw [spin_commutator ha v, h]
  ext <;> simp [im_re, im_imI, im_imJ, im_imK]

/-! ### The gauge -/

/-- The connection in a chart as a one-form with values in the imaginary quaternions. -/
def spinForm (B : FrameOneForm A) (i : A.Index) (x : Coord 3) : Coord 3 →L[ℝ] ℍ[ℝ] :=
  ∑ μ, (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (spinCLM (B i x μ))

/-- Its values. -/
theorem spinForm_apply (B : FrameOneForm A) (i : A.Index) (x v : Coord 3) :
    spinForm B i x v = ∑ μ, v μ • spinValue (B i x μ) := by
  simp [spinForm, spinCLM_apply]

/-- The one-form is skew. -/
theorem star_spinForm (B : FrameOneForm A) (i : A.Index) (x v : Coord 3) :
    star (spinForm B i x v) = -spinForm B i x v :=
  Quaternion.star_eq_neg.2 (by simp [spinForm_apply, Fin.sum_univ_three, spin_re])

/-- The gauge `g` carries the connection to zero on the set `D` of the chart `i`. -/
def IsFlatGauge (B : FrameOneForm A) (i : A.Index) (D : Set (Coord 3)) (g : Coord 3 → ℍ[ℝ]) :
    Prop :=
  ∀ x ∈ D, ‖g x‖ = 1 ∧
    HasFDerivAt g ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (g x)).comp (spinForm B i x)) x

/-- A connection which is flat near a point of a chart has a flat gauge there. -/
theorem exists_flatGauge_of_mem_nhds {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) {i : A.Index} {x₀ : Coord 3} {W : Set (Coord 3)} (hW : W ∈ 𝓝 x₀)
    (hflat : ∀ x ∈ A.domain i ∩ W, ∀ μ ν, curvature B i x μ ν = 0) (hx₀ : x₀ ∈ A.domain i) :
    ∃ r > 0, ∃ g, ball x₀ r ⊆ A.domain i ∩ W ∧ IsFlatGauge B i (ball x₀ r) g ∧
      ContDiff ℝ ∞ g := by
  obtain ⟨R, hR, hsub⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem ((A.isOpen_domain i).mem_nhds hx₀) hW)
  have hball : ball x₀ R ⊆ A.domain i := fun x hx => (hsub hx).1
  have hc : ∀ μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (ball x₀ R) := fun μ => (hB.1 i μ).mono hball
  have hac : ContDiffOn ℝ ∞ (spinForm B i) (ball x₀ R) := ContDiffOn.sum fun μ _ =>
    (ContinuousLinearMap.smulRightL ℝ (Coord 3) ℍ[ℝ]
      (EuclideanSpace.proj μ)).contDiff.comp_contDiffOn (spinCLM.contDiff.comp_contDiffOn (hc μ))
  have hfl : ∀ x ∈ ball x₀ R, ∀ u v, fderiv ℝ (spinForm B i) x u v -
      fderiv ℝ (spinForm B i) x v u + (spinForm B i x u * spinForm B i x v -
        spinForm B i x v * spinForm B i x u) = 0 := by
    intro x hx u v
    have hnh := isOpen_ball.mem_nhds hx
    have hcd : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x := fun μ =>
      ((hc μ).contDiffAt hnh).differentiableAt (by simp)
    have hd : ∀ p q : Coord 3, fderiv ℝ (spinForm B i) x p q =
        ∑ μ, q μ • ∑ ν, p ν • spinValue (pderiv ν (fun y => B i y μ) x) := by
      intro p q
      have e : (fun y => spinForm B i y q) = fun y => ∑ μ, q μ • spinCLM (B i y μ) :=
        funext fun y => by simp [spinForm_apply, spinCLM_apply]
      have h1 : fderiv ℝ (fun y => spinForm B i y q) x p = fderiv ℝ (spinForm B i) x p q := by
        rw [fderiv_clm_apply ((hac.contDiffAt hnh).differentiableAt (by simp))
          (differentiableAt_const q)]
        simp
      rw [← h1, e]
      have h2 : HasFDerivAt (fun y => ∑ μ, q μ • spinCLM (B i y μ))
          (∑ μ, q μ • spinCLM.comp (fderiv ℝ (fun y => B i y μ) x)) x :=
        HasFDerivAt.fun_sum fun μ _ =>
          (spinCLM.hasFDerivAt.comp x (hcd μ).hasFDerivAt).const_smul (q μ)
      rw [h2.fderiv]
      simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun μ _ => congrArg (q μ • ·) ?_
      have ep : p = ∑ ν, p ν • EuclideanSpace.single ν (1 : ℝ) := coord_ext fun k => by
        simp [Pi.single_apply]
      conv_lhs => rw [ep]
      simp [map_sum, map_smul, pderiv, spinCLM_apply]
    have hsk : ∀ μ, star (B i x μ) = -B i x μ := fun μ => hB.2.2.1 i x μ
    have hbr : ∀ μ ν, spinValue (pderiv μ (fun y => B i y ν) x) -
        spinValue (pderiv ν (fun y => B i y μ) x) +
          (spinValue (B i x μ) * spinValue (B i x ν) -
            spinValue (B i x ν) * spinValue (B i x μ)) = 0 := fun μ ν => by
      rw [← spin_bracket (hsk μ) (hsk ν), ← spinCLM_apply, ← spinCLM_apply, ← spinCLM_apply,
        ← map_sub, ← map_add]
      exact (congrArg spinCLM (hflat x (hsub hx) μ ν)).trans (map_zero _)
    simp only [hd, spinForm_apply, Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul]
    linear_combination (norm := module) (u 0 * v 1 - u 1 * v 0) • hbr 0 1 +
      (u 0 * v 2 - u 2 * v 0) • hbr 0 2 + (u 1 * v 2 - u 2 * v 1) • hbr 1 2
  obtain ⟨g, hgc, hg⟩ := Gauge.exists_unitary_primitive (c := x₀) (half_lt_self hR) hac
    (fun x _ => star_spinForm B i x) hfl
  refine ⟨R / 2, half_pos hR, g,
    (ball_subset_ball (half_le_self hR.le)).trans hsub, fun x hx => ⟨?_, (hg x hx).2.2⟩, hgc⟩
  have h := congrArg norm (hg x hx).1
  rw [norm_mul, norm_star, norm_one] at h
  nlinarith [norm_nonneg (g x)]

/-- A flat connection has a flat gauge near each point of a chart. -/
theorem exists_flatGauge {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i : A.Index} (hflat : ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) {x₀ : Coord 3}
    {W : Set (Coord 3)} (hW : W ∈ 𝓝 x₀) (hx₀ : x₀ ∈ A.domain i) :
    ∃ r > 0, ∃ g, ball x₀ r ⊆ A.domain i ∩ W ∧ IsFlatGauge B i (ball x₀ r) g ∧
      ContDiff ℝ ∞ g :=
  exists_flatGauge_of_mem_nhds hB hW (fun x hx => hflat x hx.1) hx₀

/-! ### Parallel sections -/

/-- The spin value of a section is turned by a quaternion over the change of frames. -/
theorem spinValue_eq_conj {P : BifoldBundle A} {u : FrameZeroForm A} (hu : P.IsZeroForm u)
    {i j : A.Index} {x y : Coord 3} (hx : A.IsRegularPoint i x) (hy : y ∈ A.domain j)
    (hxy : A.chart i x = A.chart j y) {q : ℍ[ℝ]}
    (hq : LiftsRotation q (P.transition i j x y)) :
    spinValue (u j y) = q * spinValue (u i x) * star q := by
  obtain ⟨U, ψ, hU, hxU, hUi, rfl, hψj, hψ, hch⟩ := A.exists_lift i j x hx.1 y hy hxy
  have hlaw := hu.2.2.2 i j U ψ ⟨hU, hUi, hψj, hψ, hch⟩ x hxU hx.2
  refine sub_eq_zero.1 (eq_zero_of_commute ?_ fun v => ?_)
  · simp [spin_re, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  obtain ⟨w, rfl⟩ : ∃ w, P.transition i j x (ψ x) w = v :=
    ⟨star (P.transition i j x (ψ x)) v, by
      rw [show P.transition i j x (ψ x) (star (P.transition i j x (ψ x)) v) =
        (P.transition i j x (ψ x) * star (P.transition i j x (ψ x))) v from rfl,
        (lifts_star hq).2]
      rfl⟩
  have h1 : imQuaternion (u j (ψ x) (P.transition i j x (ψ x) w)) =
      imQuaternion (P.transition i j x (ψ x) (u i x w)) :=
    congrArg (fun T : End3 => imQuaternion (T w)) hlaw
  rw [spin_commutator (hu.2.2.1 j _), hq.2 (u i x w), spin_commutator (hu.2.2.1 i x), hq.2] at h1
  rw [hq.2]
  have hs := (unit_mul_star hq.1).2
  rw [sub_mul, mul_sub]
  have e : q * spinValue (u i x) * star q * (q * imQuaternion w * star q) -
      q * imQuaternion w * star q * (q * spinValue (u i x) * star q) =
        q * (spinValue (u i x) * imQuaternion w - imQuaternion w * spinValue (u i x)) * star q := by
    have hc (a b : ℍ[ℝ]) : q * a * star q * (q * b * star q) = q * (a * b) * star q := by
      simp only [mul_assoc]
      rw [← mul_assoc (star q) q, hs, one_mul]
    rw [hc, hc, mul_sub, sub_mul]
  rw [← e] at h1
  exact sub_eq_sub_iff_sub_eq_sub.1 h1

/-- The section vanishes at all representatives of a point or at none. -/
theorem section_ne_zero {P : BifoldBundle A} {u : FrameZeroForm A} (hu : P.IsZeroForm u)
    {i j : A.Index} {x y : Coord 3} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (hxy : A.chart i x = A.chart j y) (h : u i x ≠ 0) : u j y ≠ 0 := fun h0 => by
  obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j x y hx hy hxy)
  have e := spinValue_eq_conj hu hx hy.1 hxy hq
  rw [h0, show spinValue (0 : End3) = 0 from map_zero spinCLM] at e
  refine h (spinValue_eq_zero (hu.2.2.1 i x) ?_)
  calc spinValue (u i x) = star q * (q * spinValue (u i x) * star q) * q := by
        simp only [← mul_assoc, (unit_mul_star hq.1).2, one_mul]
        rw [mul_assoc, (unit_mul_star hq.1).2, mul_one]
    _ = 0 := by rw [← e, mul_zero, zero_mul]

/-- In a flat gauge a parallel section is constant. -/
theorem flatGauge_section_const {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) {u : FrameZeroForm A} (hu : P.IsZeroForm u) {i : A.Index}
    {x₀ : Coord 3} {r : ℝ} (hpar : ∀ x ∈ ball x₀ r, ∀ μ, covDeriv B u i x μ = 0)
    {g : Coord 3 → ℍ[ℝ]} (hsub : ball x₀ r ⊆ A.domain i)
    (hg : IsFlatGauge B i (ball x₀ r) g) {x y : Coord 3} (hx : x ∈ ball x₀ r)
    (hy : y ∈ ball x₀ r) :
    g x * spinValue (u i x) * star (g x) = g y * spinValue (u i y) * star (g y) := by
  set m : Coord 3 → ℍ[ℝ] := fun t => g t * spinCLM (u i t) * star (g t)
  have hm : ∀ t ∈ ball x₀ r, HasFDerivAt m (0 : Coord 3 →L[ℝ] ℍ[ℝ]) t := fun t ht => by
    have hud : DifferentiableAt ℝ (u i) t :=
      ((hu.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds (hsub ht))).differentiableAt (by simp)
    refine (((hg t ht).2.mul' (spinCLM.hasFDerivAt.comp t hud.hasFDerivAt)).mul'
      (hg t ht).2.star).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hder : spinValue (fderiv ℝ (u i) t v) =
        -(spinForm B i t v * spinValue (u i t) - spinValue (u i t) * spinForm B i t v) := by
      have ev : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := coord_ext fun k => by
        simp [Pi.single_apply]
      have hμ : ∀ μ, spinValue (fderiv ℝ (u i) t (EuclideanSpace.single μ 1)) =
          -(spinValue (B i t μ) * spinValue (u i t) - spinValue (u i t) * spinValue (B i t μ)) := by
        intro μ
        rw [← spin_bracket (hB.2.2.1 i t μ) (hu.2.2.1 i t), ← spinCLM_apply, ← spinCLM_apply,
          ← map_neg]
        exact congrArg spinCLM (eq_neg_of_add_eq_zero_left (hpar t ht μ))
      rw [spinForm_apply, ← spinCLM_apply]
      conv_lhs => rw [ev]
      simp only [map_sum, map_smul, spinCLM_apply, hμ, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
        ← smul_sub, ← smul_neg]
    simp [spinCLM_apply, hder, star_spinForm, mul_assoc]
    noncomm_ring
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (hm t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hm t ht).fderiv)
    hx hy

/-- Conjugation of fixed imaginary quaternions by the change between two flat gauges is constant
along any family `h` of rotations which carries the connection to itself. -/
theorem conj_transport_const {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i j : A.Index} {ψ : Coord 3 → Coord 3} {h : Coord 3 → End3}
    {D D' : Set (Coord 3)} {g g' : Coord 3 → ℍ[ℝ]} (hg : IsFlatGauge B i D g)
    (hg' : IsFlatGauge B j D' g') {V : Set (Coord 3)} (hVo : IsOpen V) (hV : IsPreconnected V)
    (hVs : ∀ t ∈ V, t ∈ D ∧ ψ t ∈ D' ∧ DifferentiableAt ℝ ψ t ∧ DifferentiableAt ℝ h t)
    (hμ : ∀ t ∈ V, ∀ μ, fderiv ℝ h t (EuclideanSpace.single μ 1) =
      h t * B i t μ - (∑ ν, jacobian ψ t ν μ • B j (ψ t) ν) * h t)
    {q : Coord 3 → ℍ[ℝ]} (hq : ∀ t ∈ V, LiftsRotation (q t) (h t)) {r s : Coord 3} (hr : r ∈ V)
    (hs : s ∈ V) (w : EuclideanSpace ℝ (Fin 3)) :
    (g' (ψ r) * q r * star (g r)) * imQuaternion w * star (g' (ψ r) * q r * star (g r)) =
      (g' (ψ s) * q s * star (g s)) * imQuaternion w * star (g' (ψ s) * q s * star (g s)) := by
  let T : End3 →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ]
      (LinearMap.toContinuousLinearMap
        { toFun := imQuaternion
          map_add' := fun a b => by ext <;> simp [im_re, im_imI, im_imJ, im_imK]
          map_smul' := fun c a => by ext <;> simp [im_re, im_imI, im_imJ, im_imK] })
  let V' : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := vecPart
      map_add' := fun p q => coord_ext fun k => by fin_cases k <;> simp [vecPart]
      map_smul' := fun c q => coord_ext fun k => by fin_cases k <;> simp [vecPart] }
  set z : Coord 3 → ℍ[ℝ] := fun t => star (g t) * imQuaternion w * g t with hz
  set F : Coord 3 → ℍ[ℝ] := fun t => g' (ψ t) * T (h t) (V' (z t)) * star (g' (ψ t)) with hF
  have hval : ∀ t ∈ V, F t = (g' (ψ t) * q t * star (g t)) * imQuaternion w *
      star (g' (ψ t) * q t * star (g t)) := fun t ht => by
    have hz0 : imQuaternion (V' (z t)) = z t := by
      refine imQuaternion_vecPart ?_
      have := re_conj (star (g t)) w
      rwa [star_star] at this
    have hT : T (h t) (V' (z t)) = q t * z t * star (q t) := by
      show imQuaternion (h t (V' (z t))) = _
      rw [(hq t ht).2, hz0]
    rw [show F t = g' (ψ t) * T (h t) (V' (z t)) * star (g' (ψ t)) from rfl, hT]
    simp only [hz, star_mul, star_star, mul_assoc]
  have hG : ∀ t ∈ V, HasFDerivAt F (0 : Coord 3 →L[ℝ] ℍ[ℝ]) t := fun t ht => by
    obtain ⟨htD, htD', hψ, hh⟩ := hVs t ht
    have hzd : HasFDerivAt z (_ : Coord 3 →L[ℝ] ℍ[ℝ]) t :=
      ((hg t htD).2.star.mul_const' (imQuaternion w)).mul' (hg t htD).2
    have hc := (hg' (ψ t) htD').2.comp t hψ.hasFDerivAt
    have hF1 := (hc.mul' ((T.hasFDerivAt.comp t hh.hasFDerivAt).clm_apply
      (V'.hasFDerivAt.comp t hzd))).mul' hc.star
    refine hF1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have hsn := unit_mul_star (hg t htD).1
    set J : ℍ[ℝ] := spinForm B j (ψ t) (fderiv ℝ ψ t v) with hJ
    set a : ℍ[ℝ] := spinForm B i t v with ha
    set x := V' (z t) with hx
    have hzx : imQuaternion x = z t := by
      refine imQuaternion_vecPart ?_
      have := re_conj (star (g t)) w
      rwa [star_star] at this
    set Bv : End3 := ∑ μ, v μ • B i t μ with hBv
    set Jv : End3 := ∑ ν, fderiv ℝ ψ t v ν • B j (ψ t) ν with hJv
    have hBs : spinValue Bv = a := by
      simp only [hBv, ha, spinForm_apply, ← spinCLM_apply, map_sum, map_smul]
    have hJs : spinValue Jv = J := by
      simp only [hJv, hJ, spinForm_apply, ← spinCLM_apply, map_sum, map_smul]
    have hskew : ∀ (k : A.Index) (p y : Coord 3),
        star (∑ μ, y μ • B k p μ) = -∑ μ, y μ • B k p μ := fun k p y => by
      have h1 := map_sum (starL' ℝ : End3 ≃L[ℝ] End3) (fun μ => y μ • B k p μ) Finset.univ
      simp only [map_smul, starL'_apply, hB.2.2.1, smul_neg, Finset.sum_neg_distrib] at h1
      exact h1
    have hlaw : fderiv ℝ h t v = h t * Bv - Jv * h t := by
      have ev : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := coord_ext fun k => by
        simp [Pi.single_apply]
      have hJe : Jv = ∑ μ, v μ • ∑ ν, jacobian ψ t ν μ • B j (ψ t) ν := by
        have eν : ∀ ν, fderiv ℝ ψ t v ν = ∑ μ, v μ * jacobian ψ t ν μ := fun ν => by
          conv_lhs => rw [ev]
          simp [map_sum, jacobian, Finset.sum_apply]
        simp only [hJv, eν, Finset.smul_sum, smul_smul]
        exact (Finset.sum_congr rfl fun ν _ => Finset.sum_smul).trans Finset.sum_comm
      conv_lhs => rw [ev]
      simp only [map_sum, map_smul, hμ t ht, hBv, hJe, Finset.mul_sum, Finset.sum_mul, smul_sub,
        Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ContinuousLinearMap.ext fun y => ?_
      exact (map_smul (h t) (v μ) (B i t μ y)).symm
    have hT : T (fderiv ℝ h t v) x =
        imQuaternion (h t (Bv x)) - imQuaternion (Jv (h t x)) := by
      rw [hlaw, map_sub, _root_.sub_apply]
      rfl
    have hBx : V' (a * z t - z t * a) = Bv x := by
      rw [← hzx, ← hBs, ← spin_commutator (hskew i t v) x]
      exact imQuaternion_injective (imQuaternion_vecPart (im_re _))
    have hJx : imQuaternion (Jv (h t x)) = J * T (h t) x - T (h t) x * J := by
      rw [spin_commutator (hskew j (ψ t) (fderiv ℝ ψ t v)), hJs]
      rfl
    have hTB : T (h t) (Bv x) = imQuaternion (h t (Bv x)) := rfl
    have hsJ : star J = -J := star_spinForm B j _ _
    have hsa : star a = -a := star_spinForm B i _ _
    have hdz : star (g t) * imQuaternion w * (g t * a) +
        -a * star (g t) * imQuaternion w * g t = -(a * z t - z t * a) := by
      simp only [hz, neg_mul, mul_assoc]
      abel
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe,
      starL'_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, _root_.zero_apply, star_mul, hsJ, hsa,
      ← hJ, ← ha, ← hx]
    rw [hdz, map_neg, hBx, map_neg, hT, hTB, hJx]
    noncomm_ring
  rw [← hval r hr, ← hval s hs]
  exact hVo.is_const_of_fderiv_eq_zero hV
    (fun t ht => (hG t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hG t ht).fderiv)
    hr hs

/-- Conjugation of fixed imaginary quaternions by the change between two flat gauges is constant
where the change of charts is defined. -/
theorem conj_change_const {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j U ψ)
    {D D' : Set (Coord 3)} {g g' : Coord 3 → ℍ[ℝ]} (hg : IsFlatGauge B i D g)
    (hg' : IsFlatGauge B j D' g') {V : Set (Coord 3)} (hVo : IsOpen V) (hV : IsPreconnected V)
    (hVs : ∀ t ∈ V, t ∈ U ∧ t ∈ D ∧ ψ t ∈ D' ∧ IsFree (A.axes i) t) {q : Coord 3 → ℍ[ℝ]}
    (hq : ∀ t ∈ V, LiftsRotation (q t) (P.transition i j t (ψ t))) {r s : Coord 3} (hr : r ∈ V)
    (hs : s ∈ V) (w : EuclideanSpace ℝ (Fin 3)) :
    (g' (ψ r) * q r * star (g r)) * imQuaternion w * star (g' (ψ r) * q r * star (g r)) =
      (g' (ψ s) * q s * star (g s)) * imQuaternion w * star (g' (ψ s) * q s * star (g s)) := by
  obtain ⟨h, hhd, hhe⟩ := P.exists_extension i j U ψ hl
  refine conj_transport_const hB (h := h) hg hg' hVo hV (fun t ht => ?_) (fun t ht μ => ?_)
    (fun t ht => by rw [hhe t (hVs t ht).1 (hVs t ht).2.2.2]; exact hq t ht) hr hs w
  · obtain ⟨htU, htD, htD', -⟩ := hVs t ht
    exact ⟨htD, htD', (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds htU)).differentiableAt (by simp),
      (hhd.contDiffAt (hl.1.mem_nhds htU)).differentiableAt (by simp)⟩
  · have he : (fun t => P.transition i j t (ψ t)) =ᶠ[𝓝 t] h := by
      filter_upwards [hVo.mem_nhds ht] with p hp
      exact (hhe p (hVs p hp).1 (hVs p hp).2.2.2).symm
    have hlw := hB.2.2.2 i j U ψ hl t (hVs t ht).1 (hVs t ht).2.2.2 μ
    rw [← hhe t (hVs t ht).1 (hVs t ht).2.2.2,
      show pderiv μ (fun t => P.transition i j t (ψ t)) t = pderiv μ h t by
        rw [pderiv, pderiv, he.fderiv_eq]] at hlw
    rw [hlw, pderiv]
    abel

/-! ### Axis frames -/

/-- A flat gauge on an open set of a chart, on which the chart is injective, in which the section
`u` points along the first axis. -/
structure AxisFrame (B : FrameOneForm A) (u : FrameZeroForm A) where
  /-- The chart. -/
  index : A.Index
  /-- The part of the chart. -/
  dom : Set (Coord 3)
  /-- It is open. -/
  isOpen_dom : IsOpen dom
  /-- It lies in the domain of the chart. -/
  subset_domain : dom ⊆ A.domain index
  /-- The chart is injective on it. -/
  injOn_chart : InjOn (A.chart index) dom
  /-- The gauge. -/
  gauge : Coord 3 → ℍ[ℝ]
  /-- It carries the connection to zero. -/
  isFlat : IsFlatGauge B index dom gauge
  /-- It carries the section to the first axis. -/
  axis : ∀ x ∈ dom, ∃ a : ℝ, 0 < a ∧
    gauge x * spinValue (u index x) * star (gauge x) = a • axisUnit

/-- A chart is injective near each free point. -/
theorem exists_injOn_chart {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) :
    ∃ W ∈ 𝓝 x, InjOn (A.chart i) (W ∩ A.domain i) := by
  have hfin : ((signGroup (A.axes i)) \ {1}).Finite := Set.toFinite _
  have hcont : ∀ s : Fin 3 → ℤˣ, Continuous (signAct s) := fun s => by
    unfold signAct
    fun_prop
  have hex : ∀ s ∈ (signGroup (A.axes i)) \ {1}, ∃ W ∈ 𝓝 x, ∀ y ∈ W, signAct s y ∉ W := by
    intro s hs
    have hne : signAct s x ≠ x := fun h => hs.2 (hx.2 s hs.1 h)
    obtain ⟨O₁, O₂, h₁, h₂, m₁, m₂, hd⟩ := t2_separation hne
    refine ⟨O₂ ∩ signAct s ⁻¹' O₁, inter_mem (h₂.mem_nhds m₂)
      ((hcont s).continuousAt.preimage_mem_nhds (h₁.mem_nhds m₁)), fun y hy hy' => ?_⟩
    exact Set.disjoint_left.1 hd hy.2 hy'.1
  choose! W hW hWs using hex
  refine ⟨⋂ s ∈ (signGroup (A.axes i)) \ {1}, W s, (biInter_mem hfin).2 hW, ?_⟩
  rintro y ⟨hy, hyd⟩ y' ⟨hy', hyd'⟩ he
  obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y hyd y' hyd').1 he
  by_cases h1 : s = 1
  · simp [h1]
  · exact absurd (mem_iInter₂.1 hy' s ⟨hs, h1⟩) (hWs s ⟨hs, h1⟩ y (mem_iInter₂.1 hy s ⟨hs, h1⟩))

/-- Near a point where a parallel section does not vanish there is a gauge on a ball inside a given
neighbourhood which carries the connection to zero and the section to the first axis. -/
theorem exists_axisGauge {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i : A.Index} {u : FrameZeroForm A} (hu : P.IsZeroForm u) {x : Coord 3} {W : Set (Coord 3)}
    (hW : W ∈ 𝓝 x) (hflat : ∀ y ∈ A.domain i ∩ W, ∀ μ ν, curvature B i y μ ν = 0)
    (hpar : ∀ y ∈ A.domain i ∩ W, ∀ μ, covDeriv B u i y μ = 0) (hx : x ∈ A.domain i)
    (hne : u i x ≠ 0) : ∃ r > 0, ∃ g, ball x r ⊆ A.domain i ∩ W ∧ IsFlatGauge B i (ball x r) g ∧
      ∀ y ∈ ball x r, ∃ a : ℝ, 0 < a ∧
        g y * spinValue (u i y) * star (g y) = a • axisUnit := by
  obtain ⟨r, hr, g, hsub, hg, -⟩ := exists_flatGauge_of_mem_nhds hB hW hflat hx
  have hn0 : spinValue (u i x) ≠ 0 := fun h => hne (spinValue_eq_zero (hu.2.2.1 i x) h)
  set n := g x * spinValue (u i x) * star (g x) with hn
  have hxb := mem_ball_self (α := Coord 3) (x := x) hr
  have hre : n.re = 0 := by
    simp [hn, spin_re, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    ring
  obtain ⟨p, hp, hpn⟩ := exists_conj_eq_axis hre
  refine ⟨r, hr, fun y => p * g y, hsub,
    fun y hy => ⟨by rw [norm_mul, hp, (hg y hy).1, one_mul], ?_⟩, fun y hy => ⟨‖n‖, ?_, ?_⟩⟩
  · refine ((hg y hy).2.const_mul p).congr_fderiv ?_
    ext v : 1
    simp [mul_assoc]
  · rw [hn, norm_mul, norm_mul, norm_star, (hg x hxb).1, one_mul, mul_one]
    exact norm_pos_iff.2 hn0
  · rw [← hpn, hn, flatGauge_section_const hB hu (fun y hy => hpar y (hsub hy))
      (fun y hy => (hsub hy).1) hg hxb hy, star_mul]
    simp only [mul_assoc]

/-- Near a free point where a parallel section does not vanish there is an axis frame on a
ball inside a given neighbourhood. -/
theorem exists_axisFrame {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i : A.Index} (hflat : ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0)
    {u : FrameZeroForm A} (hu : P.IsZeroForm u)
    (hpar : ∀ x ∈ A.domain i, ∀ μ, covDeriv B u i x μ = 0) {x : Coord 3}
    (hx : A.IsRegularPoint i x) (hne : u i x ≠ 0) {W : Set (Coord 3)} (hW : W ∈ 𝓝 x) :
    ∃ k : AxisFrame B u, k.index = i ∧ x ∈ k.dom ∧ k.dom ⊆ W := by
  obtain ⟨W', hW', hinj⟩ := exists_injOn_chart hx
  obtain ⟨r, hr, g, hsub, hg, ha⟩ := exists_axisGauge hB hu (inter_mem hW hW')
    (fun y hy => hflat y hy.1) (fun y hy => hpar y hy.1) hx.1 hne
  have h : ball x r ⊆ W' ∩ A.domain i := fun y hy => ⟨(hsub hy).2.2, (hsub hy).1⟩
  exact ⟨⟨i, ball x r, isOpen_ball, fun y hy => (hsub hy).1, hinj.mono h, g, hg, ha⟩, rfl,
    mem_ball_self hr, fun y hy => (hsub hy).2.1⟩

namespace AxisFrame

variable {P : BifoldBundle A} {B : FrameOneForm A} {u : FrameZeroForm A}

/-- The change between two frames at representatives of one point, through a quaternion `q` over
the change of frames of the bundle. -/
def twist (k l : AxisFrame B u) (q : ℍ[ℝ]) (x y : Coord 3) : ℍ[ℝ] :=
  l.gauge y * q * star (k.gauge x)

/-- A change is a unit quaternion. -/
theorem norm_twist {k l : AxisFrame B u} {q : ℍ[ℝ]} {x y : Coord 3} (hx : x ∈ k.dom)
    (hy : y ∈ l.dom) (hq : ‖q‖ = 1) : ‖k.twist l q x y‖ = 1 := by
  rw [twist, norm_mul, norm_mul, norm_star, (k.isFlat x hx).1, (l.isFlat y hy).1, hq, one_mul,
    one_mul]

/-- A change commutes with the first axis. -/
theorem twist_commute_axis (hu : P.IsZeroForm u) {k l : AxisFrame B u} {q : ℍ[ℝ]}
    {x y : Coord 3} (hx : x ∈ k.dom) (hy : y ∈ l.dom) (hfree : IsFree (A.axes k.index) x)
    (hxy : A.chart k.index x = A.chart l.index y)
    (hq : LiftsRotation q (P.transition k.index l.index x y)) :
    k.twist l q x y * axisUnit = axisUnit * k.twist l q x y := by
  obtain ⟨a, ha, hka⟩ := k.axis x hx
  obtain ⟨b, hb, hlb⟩ := l.axis y hy
  have hks := unit_mul_star (k.isFlat x hx).1
  rw [spinValue_eq_conj hu ⟨k.subset_domain hx, hfree⟩ (l.subset_domain hy) hxy hq] at hlb
  have hQ := unit_mul_star (norm_twist (k := k) (l := l) hx hy hq.1)
  have hconj : k.twist l q x y * (a • axisUnit) * star (k.twist l q x y) = b • axisUnit := by
    rw [← hka, ← hlb, twist]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (k.gauge x)) (k.gauge x), hks.2, one_mul, ← mul_assoc (star (k.gauge x))
      (k.gauge x), hks.2, one_mul]
  have hab : a = b := by
    have h := congrArg norm hconj
    rw [norm_mul, norm_mul, norm_star, norm_twist hx hy hq.1, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, one_mul, mul_one] at h
    have hax : ‖axisUnit‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => by
      simpa [axisUnit, im_imI] using congrArg (fun q : ℍ[ℝ] => q.imI) h0
    exact mul_right_cancel₀ hax h
  rw [← hab] at hconj
  have h2 := congrArg (fun z => z * k.twist l q x y) hconj
  simp only [mul_assoc, hQ.2, mul_one, mul_smul_comm, smul_mul_assoc] at h2
  exact smul_right_injective _ ha.ne' h2

/-- Where a change of charts is defined the change of frames is constant up to sign, whatever
quaternions are taken over the change of frames of the bundle. -/
theorem twist_sign (hB : P.IsConnection B) {k l : AxisFrame B u} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift k.index l.index U ψ) {V : Set (Coord 3)}
    (hVo : IsOpen V) (hV : IsPreconnected V)
    (hVs : ∀ t ∈ V, t ∈ U ∧ t ∈ k.dom ∧ ψ t ∈ l.dom ∧ IsFree (A.axes k.index) t)
    {q : Coord 3 → ℍ[ℝ]}
    (hq : ∀ t ∈ V, LiftsRotation (q t) (P.transition k.index l.index t (ψ t))) {r s : Coord 3}
    (hr : r ∈ V) (hs : s ∈ V) :
    k.twist l (q r) r (ψ r) = k.twist l (q s) s (ψ s) ∨
      k.twist l (q r) r (ψ r) = -k.twist l (q s) s (ψ s) :=
  eq_or_neg_of_conj_eq (norm_twist (hVs r hr).2.1 (hVs r hr).2.2.1 (hq r hr).1)
    (norm_twist (hVs s hs).2.1 (hVs s hs).2.2.1 (hq s hs).1)
    fun w => conj_change_const hB hl k.isFlat l.isFlat hVo hV hVs hq hr hs w

/-- Where moreover the quaternions are continuous the change of frames is constant. -/
theorem twist_const (hB : P.IsConnection B) {k l : AxisFrame B u} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift k.index l.index U ψ) {V : Set (Coord 3)}
    (hVo : IsOpen V) (hV : IsPreconnected V)
    (hVs : ∀ t ∈ V, t ∈ U ∧ t ∈ k.dom ∧ ψ t ∈ l.dom ∧ IsFree (A.axes k.index) t)
    {q : Coord 3 → ℍ[ℝ]}
    (hq : ∀ t ∈ V, LiftsRotation (q t) (P.transition k.index l.index t (ψ t)))
    (hqc : ContinuousOn q V) {r s : Coord 3} (hr : r ∈ V) (hs : s ∈ V) :
    k.twist l (q r) r (ψ r) = k.twist l (q s) s (ψ s) := by
  set Q : Coord 3 → ℍ[ℝ] := fun t => k.twist l (q t) t (ψ t) with hQ
  have hcont : ContinuousOn Q V := by
    have h1 : ContinuousOn (fun t => l.gauge (ψ t)) V :=
      fun t ht => ((l.isFlat _ (hVs t ht).2.2.1).2.continuousAt.comp
        ((hl.2.2.2.1.continuousOn).continuousAt (hl.1.mem_nhds (hVs t ht).1))).continuousWithinAt
    have h2 : ContinuousOn (fun t => star (k.gauge t)) V := fun t ht =>
      ((k.isFlat t (hVs t ht).2.1).2.continuousAt.star).continuousWithinAt
    exact (h1.mul hqc).mul h2
  have hmaps : MapsTo Q V {Q s, -Q s} := fun t ht => twist_sign hB hl hVo hV hVs hq ht hs
  exact hV.constant_of_mapsTo (T := ({Q s, -Q s} : Set ℍ[ℝ]))
    (Set.toFinite ({Q s, -Q s} : Set ℍ[ℝ])).isDiscrete hcont hmaps hr hs

end AxisFrame

end GaugeAnalysis
