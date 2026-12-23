/-
A connection on the complement of the Hopf link with its arc that is the sum of two abelian
pieces with disjoint supports, and its flatness.
-/
import Canon.InstantonFloer.ArcLink
import Canon.InstantonFloer.Frame
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.HopfModel.Potential
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A flat connection on the complement of the Hopf link with its arc

In the complex coordinates `x = z₁ + z₂ j` the complement of `SingularInstanton.greatHopf` is the
intersection of the sphere with `SingularInstanton.twoCone`.  The connection
`SingularInstanton.hopfModel` is `(π/2) α(z₁, z₂) j + (π/2) α(z₂, z₁) i` for the closed 1-form
`α = potentialForm`: its two summands have disjoint supports and each has values in one line, so
it is flat, smooth and imaginary on the complement.
-/

open scoped Quaternion ContDiff Topology
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The pair `(z₁, z₂)` of complex coordinates of a quaternion. -/
def coordPair : ℍ[ℝ] →L[ℝ] ℂ × ℂ := coordOne.prod coordTwo

/-- The pair `(z₂, z₁)` of complex coordinates of a quaternion. -/
def coordPairSwap : ℍ[ℝ] →L[ℝ] ℂ × ℂ := coordTwo.prod coordOne

/-- The pair `(z₁, z₂)` at a quaternion. -/
theorem coordPair_apply (x : ℍ[ℝ]) : coordPair x = (coordOne x, coordTwo x) := rfl

/-- The pair `(z₂, z₁)` at a quaternion. -/
theorem coordPairSwap_apply (x : ℍ[ℝ]) : coordPairSwap x = (coordTwo x, coordOne x) := rfl

/-- The abelian connection form with values in the line of `u` of the pullback by `T` of the
1-form of the potential, times `π/2`. -/
def twistForm (T : ℍ[ℝ] →L[ℝ] ℂ × ℂ) (u : ℍ[ℝ]) : Form :=
  fun a x => (Real.pi / 2 * potentialForm (T x) (T (x * imUnit a))) • u

/-- The connection form of the two abelian pieces, with values in the lines of `j` and of `i`. -/
def hopfModel : Form :=
  fun a x => twistForm coordPair (imUnit 1) a x + twistForm coordPairSwap (imUnit 0) a x

/-- A unit quaternion lies in the complement of the Hopf link with its arc exactly when its pair
of complex coordinates lies in the domain of the potential. -/
theorem mem_complement_greatHopf_iff {x : ℍ[ℝ]} :
    x ∈ greatHopf.complement ↔ ‖x‖ = 1 ∧ coordPair x ∈ twoCone := by
  refine and_congr_right fun hx => ?_
  constructor
  · intro hns
    have hlink : hopfFn x ≠ 0 := fun h =>
      hns (Or.inl ((exists_eq_greatHopf_link_iff hx).2 h))
    rw [hopfFn, mul_ne_zero_iff] at hlink
    refine ⟨hlink.1, hlink.2, ?_⟩
    by_contra h
    simp only [coordPair_apply, coordOne_apply, coordTwo_apply, not_or, not_not, not_lt] at h
    obtain ⟨hI, hre, hK, hJ⟩ := h
    have hn : x.re ^ 2 + x.imJ ^ 2 = 1 := by
      have e : ‖x‖ * ‖x‖ = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      rw [hx, hI, hK] at e
      linarith
    have hle : x.re ≤ 1 := by nlinarith
    have hpi : (0 : ℝ) < Real.pi / 2 := by positivity
    refine hns (Or.inr ⟨Real.arccos x.re / (Real.pi / 2), ⟨?_, ?_⟩, ?_⟩)
    · exact div_nonneg (Real.arccos_nonneg _) hpi.le
    · rw [div_le_one hpi]
      exact Real.arccos_le_pi_div_two.2 hre
    · have e : Real.pi / 2 * (Real.arccos x.re / (Real.pi / 2)) = Real.arccos x.re := by
        field_simp
      rw [greatHopf_arcCoe]
      ext
      · show x.re = Real.cos (Real.pi / 2 * _)
        rw [e, Real.cos_arccos (by linarith) hle]
      · exact hI
      · show x.imJ = Real.sin (Real.pi / 2 * _)
        rw [e, Real.sin_arccos, ← Real.sqrt_sq hJ]
        congr 1
        linarith
      · exact hK
  · rintro ⟨h1, h2, h3⟩ (hlink | ⟨s, hs, rfl⟩)
    · have h := (exists_eq_greatHopf_link_iff hx).1 hlink
      exact mul_ne_zero h1 h2 h
    · rw [greatHopf_arcCoe] at h3
      simp only [coordPair_apply, coordOne_greatArc, coordTwo_greatArc, ne_eq, not_true_eq_false,
        false_or] at h3
      have hcos : 0 ≤ Real.cos (Real.pi / 2 * s) := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [(greatArc_angle_mem hs).1, Real.pi_pos], (greatArc_angle_mem hs).2⟩
      have hsin : 0 ≤ Real.sin (Real.pi / 2 * s) := Real.sin_nonneg_of_nonneg_of_le_pi
        (greatArc_angle_mem hs).1 (by linarith [(greatArc_angle_mem hs).2, Real.pi_pos])
      rcases h3 with h | h <;> linarith

/-- The swapped pair of a point of the complement also lies in the domain. -/
theorem coordPairSwap_mem_twoCone {x : ℍ[ℝ]} (hx : coordPair x ∈ twoCone) :
    coordPairSwap x ∈ twoCone :=
  swap_mem_twoCone hx

/-- An abelian piece is smooth where its pair lies in the domain. -/
theorem contDiffAt_twistForm {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ} {x : ℍ[ℝ]} (hx : T x ∈ twoCone) (u : ℍ[ℝ])
    (a : Fin 3) : ContDiffAt ℝ ∞ (twistForm T u a) x :=
  (contDiffAt_const.mul (((contDiffAt_potentialForm hx).comp x T.contDiff.contDiffAt).clm_apply
    (T.contDiff.contDiffAt.comp x (contDiffAt_id.mul contDiffAt_const)))).smul contDiffAt_const

/-- The model is smooth near every point of the complement. -/
theorem contDiffAt_hopfModel {x : ℍ[ℝ]} (hx : coordPair x ∈ twoCone) (a : Fin 3) :
    ContDiffAt ℝ ∞ (hopfModel a) x :=
  (contDiffAt_twistForm hx _ a).add (contDiffAt_twistForm (coordPairSwap_mem_twoCone hx) _ a)

/-- The model is smooth on the complement of the link and the arc. -/
theorem smoothOn_hopfModel (a : Fin 3) : SmoothOn (hopfModel a) greatHopf.complement :=
  SmoothOn.of_contDiffOn (U := {x | coordPair x ∈ twoCone})
    (fun _ hx => (contDiffAt_hopfModel hx a).contDiffWithinAt)
    (fun _ hx => (mem_complement_greatHopf_iff.1 hx).2)
    fun _ hx => mem_sphere_zero_iff_norm.2 hx.1

/-- The model has imaginary values. -/
theorem re_hopfModel (a : Fin 3) (x : ℍ[ℝ]) : (hopfModel a x).re = 0 := by
  simp [hopfModel, twistForm, re_imUnit]

/-- An abelian piece satisfies the equation of a closed 1-form in the frame. -/
theorem frameDeriv_twistForm_sub {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ} {x : ℍ[ℝ]} (hx : T x ∈ twoCone)
    (u : ℍ[ℝ]) (a : Fin 3) :
    frameDeriv (a + 1) (twistForm T u (a + 2)) x - frameDeriv (a + 2) (twistForm T u (a + 1)) x =
      (2 : ℝ) • twistForm T u a x := by
  rcases potential_cases hx with h | h
  · have h' : ∀ b, twistForm T u b =ᶠ[𝓝 x] fun _ => 0 := fun b => by
      filter_upwards [(T.continuous.tendsto x).eventually h] with y hy
      simp [twistForm, hy.2]
    have hz : ∀ b c, frameDeriv c (twistForm T u b) x = 0 := fun b c => by
      rw [frameDeriv_eq_of_hasFDerivAt c ((hasFDerivAt_const (0 : ℍ[ℝ]) x).congr_of_eventuallyEq
        (h' b))]
      rfl
    rw [hz, hz, (h' a).self_of_nhds, smul_zero, sub_zero]
  · have hd := (contDiffAt_potentialForm hx).differentiableAt (by simp)
    set f'' := fderiv ℝ potentialForm (T x)
    have hsymm : ∀ v w, f'' v w = f'' w v :=
      second_derivative_symmetric_of_eventually h hd.hasFDerivAt
    have hfr : ∀ b c, frameDeriv c (twistForm T u b) x = (Real.pi / 2 *
        (f'' (T (x * imUnit c)) (T (x * imUnit b)) +
          potentialForm (T x) (T (x * imUnit c * imUnit b)))) • u := by
      intro b c
      have hγ := hasDerivAt_frameCurve x (imUnit c)
      have h0 := frameCurve_zero x (imUnit c)
      have h1 : HasDerivAt (fun s : ℝ => potentialForm (T (x * (Real.cos s • (1 : ℍ[ℝ]) +
          Real.sin s • imUnit c)))) (f'' (T (x * imUnit c))) 0 :=
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (T.hasFDerivAt.comp_hasDerivAt 0 hγ)
          (by rw [h0])
      have h2 : HasDerivAt (fun s : ℝ => T (x * (Real.cos s • (1 : ℍ[ℝ]) +
          Real.sin s • imUnit c) * imUnit b)) (T (x * imUnit c * imUnit b)) 0 :=
        T.hasFDerivAt.comp_hasDerivAt 0 (hγ.mul_const _)
      have h3 := ((h1.clm_apply h2).const_mul (Real.pi / 2)).smul_const u
      simp only [h0] at h3
      exact h3.deriv
    rw [hfr, hfr, hsymm (T (x * imUnit (a + 1))), ← sub_smul, twistForm, smul_smul]
    congr 1
    rw [mul_assoc x, mul_assoc x, imUnit_mul_succ, imUnit_mul_pred, mul_neg, map_neg, map_neg]
    ring

/-- One of the two abelian pieces vanishes near every point of the domain. -/
theorem twistForm_eventually_eq_zero {x : ℍ[ℝ]} (hx : coordPair x ∈ twoCone) :
    (∀ᶠ y in 𝓝 x, ∀ u a, twistForm coordPair u a y = 0) ∨
      ∀ᶠ y in 𝓝 x, ∀ u a, twistForm coordPairSwap u a y = 0 := by
  rcases offBand_or_offBand_swap hx with h | h
  · refine Or.inl ?_
    filter_upwards [(coordPair.continuous.tendsto x).eventually (h.eventually hx)] with y hy u a
    simp [twistForm, hy.2]
  · refine Or.inr ?_
    filter_upwards [(coordPairSwap.continuous.tendsto x).eventually
      (OffBand.eventually (p := coordPairSwap x) (coordPairSwap_mem_twoCone hx) h)] with y hy u a
    simp [twistForm, hy.2]

/-- The model is flat on the complement. -/
theorem curvatureForm_hopfModel {x : ℍ[ℝ]} (hx : coordPair x ∈ twoCone) (a : Fin 3) :
    curvatureForm hopfModel a x = 0 := by
  have hadd : ∀ b c, frameDeriv c (hopfModel b) x =
      frameDeriv c (twistForm coordPair (imUnit 1) b) x +
      frameDeriv c (twistForm coordPairSwap (imUnit 0) b) x := fun b c => by
    have h1 := (contDiffAt_twistForm hx (imUnit 1) b).differentiableAt (by simp)
    have h2 := (contDiffAt_twistForm (coordPairSwap_mem_twoCone hx) (imUnit 0) b).differentiableAt
      (by simp)
    rw [frameDeriv_eq_of_hasFDerivAt c h1.hasFDerivAt,
      frameDeriv_eq_of_hasFDerivAt c h2.hasFDerivAt,
      frameDeriv_eq_of_hasFDerivAt (f := hopfModel b) c (h1.hasFDerivAt.add h2.hasFDerivAt)]
    rfl
  have hlie : ⁅hopfModel (a + 1) x, hopfModel (a + 2) x⁆ = 0 := by
    rcases twistForm_eventually_eq_zero hx with h | h <;>
      simp only [hopfModel, h.self_of_nhds, zero_add, add_zero] <;>
      simp [twistForm, Ring.lie_def, smul_smul, mul_comm]
  rw [curvatureForm, hadd, hadd, add_sub_add_comm, frameDeriv_twistForm_sub hx,
    frameDeriv_twistForm_sub (coordPairSwap_mem_twoCone hx), hlie, hopfModel, smul_add]
  abel

end SingularInstanton
