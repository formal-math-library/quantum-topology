/-
The stabiliser in the gauge group of a connection on the complement of the Hopf link with its arc.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.HopfModel.Homotopy
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Stabilisers of connections on the complement of the Hopf link with its arc

A gauge transformation `g` that fixes a connection `B` satisfies `e_a(g) = g B_a - B_a g`, so
its real part is constant on a connected open subset of the sphere, and so is the length of its
imaginary part, and it commutes with the holonomies of `B`.  The complement of the Hopf link
with its arc is connected.
-/

open scoped Quaternion ContDiff Topology Real RealInnerProductSpace
open Metric Filter

noncomputable section

namespace SingularInstanton

/-! ### The complement of the Hopf link with its arc is connected -/

/-- The domain of the potential is preconnected: it is the union of two products of connected
sets that share the pair `(-1, -1)`. -/
theorem isPreconnected_twoCone : IsPreconnected twoCone := by
  have hA : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  have hW : IsPreconnected ((fun z : ℂ => -z) '' Complex.slitPlane) :=
    ((Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected).image _
      continuous_neg.continuousOn
  have heq : twoCone = (({0}ᶜ : Set ℂ) ×ˢ ((fun z : ℂ => -z) '' Complex.slitPlane)) ∪
      (((fun z : ℂ => -z) '' Complex.slitPlane) ×ˢ ({0}ᶜ : Set ℂ)) := by
    ext ⟨z, w⟩
    simp only [twoCone, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.image_neg_eq_neg, Set.mem_neg, Complex.mem_slitPlane_iff,
      Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero, ne_eq]
    constructor
    · rintro ⟨hz, hw, h | h | h | h⟩ <;> tauto
    · rintro (⟨hz, h⟩ | ⟨h, hw⟩)
      · refine ⟨hz, fun e => ?_, by tauto⟩
        simp [e] at h
      · refine ⟨fun e => ?_, hw, by tauto⟩
        simp [e] at h
  rw [heq]
  refine (hA.prod hW).union' ⟨(-1, -1), ?_, ?_⟩ (hW.prod hA) <;>
    simp [Complex.one_mem_slitPlane]

/-- The quaternion with a given pair of complex coordinates. -/
def ofCoordPair (p : ℂ × ℂ) : ℍ[ℝ] :=
  p.1.re • 1 + p.1.im • imUnit 0 + p.2.re • imUnit 1 + p.2.im • imUnit 2

/-- The components of the quaternion with a given pair of coordinates. -/
theorem ofCoordPair_coordPair (x : ℍ[ℝ]) : ofCoordPair (coordPair x) = x := by
  ext <;> simp [ofCoordPair, coordPair_apply, coordOne_apply, coordTwo_apply, re_imUnit,
    imUnit_coords]

/-- The pair of coordinates of that quaternion. -/
theorem coordPair_ofCoordPair (p : ℂ × ℂ) : coordPair (ofCoordPair p) = p := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [ofCoordPair, coordPair_apply, coordOne_apply, coordTwo_apply, re_imUnit, imUnit_coords]

/-- The cone over the complement of the Hopf link with its arc is preconnected. -/
theorem isPreconnected_hopfCone : IsPreconnected {y : ℍ[ℝ] | coordPair y ∈ twoCone} := by
  have h : {y : ℍ[ℝ] | coordPair y ∈ twoCone} = ofCoordPair '' twoCone := by
    ext y
    constructor
    · exact fun hy => ⟨coordPair y, hy, ofCoordPair_coordPair y⟩
    · rintro ⟨p, hp, rfl⟩
      simpa [coordPair_ofCoordPair] using hp
  rw [h]
  exact isPreconnected_twoCone.image _ (by unfold ofCoordPair; fun_prop)

/-- The cone over the complement is open. -/
theorem isOpen_hopfCone : IsOpen {y : ℍ[ℝ] | coordPair y ∈ twoCone} :=
  isOpen_twoCone.preimage coordPair.continuous

/-- The complement of the Hopf link with its arc is the part of the cone on the sphere. -/
theorem complement_greatHopf_eq :
    greatHopf.complement = {y : ℍ[ℝ] | coordPair y ∈ twoCone} ∩ sphere 0 1 := by
  ext x
  rw [mem_complement_greatHopf_iff, Set.mem_inter_iff, mem_sphere_zero_iff_norm, and_comm]
  rfl

/-- The radial projection of a point of the cone lies in the complement. -/
theorem normalize_mem_complement_of_mem {y : ℍ[ℝ]} (hy : coordPair y ∈ twoCone) :
    ‖y‖⁻¹ • y ∈ greatHopf.complement := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 fun h => hy.1 (by simp [h, coordPair_apply])
  refine mem_complement_greatHopf_iff.2 ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [map_smul]
    exact smul_mem_twoCone (inv_pos.2 hn) hy

/-! ### Gauge transformations that fix a connection -/

/-- A gauge transformation that fixes a connection satisfies `e_a(g) = g B_a - B_a g`. -/
theorem frameDeriv_eq_of_gaugeTransform_eq {g : ℍ[ℝ] → ℍ[ℝ]} {B : Form} {a : Fin 3} {x : ℍ[ℝ]}
    (hg0 : g x ≠ 0) (h : gaugeTransform g B a x = B a x) :
    frameDeriv a g x = g x * B a x - B a x * g x := by
  have h1 := congrArg (fun w => g x * w) h
  simp only [gaugeTransform, mul_add, ← mul_assoc, mul_inv_cancel₀ hg0, one_mul] at h1
  exact eq_sub_iff_add_eq'.2 h1

/-- The real part of a gauge transformation that fixes a connection on the complement of the
Hopf link with its arc is constant there. -/
theorem re_eq_of_gaugeTransform_eq {g : ℍ[ℝ] → ℍ[ℝ]} {B : Form}
    (hg : g ∈ gaugeGroup greatHopf.complement)
    (h : ∀ a, ∀ x ∈ greatHopf.complement, gaugeTransform g B a x = B a x) {x y : ℍ[ℝ]}
    (hx : x ∈ greatHopf.complement) (hy : y ∈ greatHopf.complement) : (g x).re = (g y).re := by
  set C := {y : ℍ[ℝ] | coordPair y ∈ twoCone} with hCdef
  set f : ℍ[ℝ] → ℝ := fun y => inner ℝ (1 : ℍ[ℝ]) (g (‖y‖⁻¹ • y)) with hfdef
  have hre : ∀ q : ℍ[ℝ], inner ℝ (1 : ℍ[ℝ]) q = q.re := fun q => by
    simp [Quaternion.inner_def]
  have hsm : ∀ z, ‖z‖ = 1 → z ∈ C → DifferentiableAt ℝ f z := fun z hz1 hz => by
    have hzV : z ∈ greatHopf.complement := mem_complement_greatHopf_iff.2 ⟨hz1, hz⟩
    exact ((innerSL ℝ (1 : ℍ[ℝ])).differentiableAt).comp z
      ((hg.1.contDiffAt_radial isOpen_hopfCone complement_greatHopf_eq hzV).differentiableAt
        (by simp))
  have hzero : ∀ z, ‖z‖ = 1 → z ∈ C → HasFDerivAt f (0 : ℍ[ℝ] →L[ℝ] ℝ) z := fun z hz1 hz => by
    have hzV : z ∈ greatHopf.complement := mem_complement_greatHopf_iff.2 ⟨hz1, hz⟩
    have hfd := (hsm z hz1 hz).hasFDerivAt
    suffices hL : fderiv ℝ f z = 0 by rwa [hL] at hfd
    set L := fderiv ℝ f z
    have hframe : ∀ a, L (z * imUnit a) = 0 := fun a => by
      have hG := (hg.1.contDiffAt_radial isOpen_hopfCone complement_greatHopf_eq hzV)
        |>.differentiableAt (by simp) |>.hasFDerivAt
      have h1 : L = (innerSL ℝ (1 : ℍ[ℝ])).comp (fderiv ℝ (fun y => g (‖y‖⁻¹ • y)) z) :=
        hfd.unique ((innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp z hG)
      rw [h1, ContinuousLinearMap.comp_apply, ← frameDeriv_eq_of_hasFDerivAt a hG,
        frameDeriv_radial a g hz1, frameDeriv_eq_of_gaugeTransform_eq
          (fun e => by simpa [e] using hg.2 z hzV) (h a z hzV), innerSL_apply_apply, hre]
      simp only [Quaternion.re_sub, Quaternion.re_mul]
      ring
    have hrad : L z = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => f (z + s • z)) (L z) 0 := by
        have h2 : HasDerivAt (fun s : ℝ => z + s • z) z 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add z
        exact hfd.comp_hasDerivAt_of_eq 0 h2 (by simp)
      have h2 : (fun s : ℝ => f (z + s • z)) =ᶠ[𝓝 0] fun _ => f z := by
        filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
        have hp : 0 < 1 + s := by linarith
        simp only [hfdef, show z + s • z = (1 + s) • z by rw [add_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_pos hp, hz1, mul_one, smul_smul, inv_one, one_smul,
          inv_mul_cancel₀ hp.ne']
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (f z)).congr_of_eventuallyEq h2)
    refine ContinuousLinearMap.ext fun u => ?_
    have hu : u = z * (((star z * u).re • (1 : ℍ[ℝ])) + ((star z * u).imI • imUnit 0 +
        (star z * u).imJ • imUnit 1 + (star z * u).imK • imUnit 2)) := by
      have e : ((star z * u).re • (1 : ℍ[ℝ])) + ((star z * u).imI • imUnit 0 +
          (star z * u).imJ • imUnit 1 + (star z * u).imK • imUnit 2) = star z * u := by
        ext <;> simp [re_imUnit, imUnit_coords]
      rw [e, ← mul_assoc, mul_star_of_norm_eq_one hz1, one_mul]
    rw [hu]
    simp only [mul_add, mul_smul_comm, mul_one, map_add, map_smul, hframe, hrad, smul_zero,
      add_zero, zero_apply]
  have hdiff : ∀ z ∈ C, HasFDerivAt f (0 : ℍ[ℝ] →L[ℝ] ℝ) z := fun z hz => by
    have hn : 0 < ‖z‖ := norm_pos_iff.2 fun e => hz.1 (by simp [e, coordPair_apply])
    have h1 : HasFDerivAt (fun y : ℍ[ℝ] => ‖z‖⁻¹ • y)
        (‖z‖⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]) z := (hasFDerivAt_id z).fun_const_smul ‖z‖⁻¹
    have h2 := (hzero _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      (mem_complement_greatHopf_iff.1 (normalize_mem_complement_of_mem hz)).2).comp z h1
    rw [ContinuousLinearMap.zero_comp] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [hfdef, Function.comp_apply, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv,
      smul_smul]
    rw [show ‖z‖ * ‖y‖⁻¹ * ‖z‖⁻¹ = ‖y‖⁻¹ by field_simp]
  have hconst := isOpen_hopfCone.is_const_of_fderiv_eq_zero isPreconnected_hopfCone
    (fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hdiff z hz).fderiv) (mem_complement_greatHopf_iff.1 hx).2
    (mem_complement_greatHopf_iff.1 hy).2
  have hx' := (mem_complement_greatHopf_iff.1 hx).1
  have hy' := (mem_complement_greatHopf_iff.1 hy).1
  simpa [hfdef, hx', hy', hre] using hconst

/-- A gauge transformation that fixes a connection over an open subset of the sphere commutes
with its holonomy around each closed differentiable curve there. -/
theorem commute_holonomyAround_of_gaugeTransform_eq {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {B : Form}
    (h : ∀ a, ∀ x ∈ V, gaugeTransform g B a x = B a x) {c : ℝ → ℍ[ℝ]} (hcV : ∀ τ, c τ ∈ V)
    (hcd : ∀ τ, DifferentiableAt ℝ c τ) (hc0 : c (2 * π) = c 0) :
    g (c 0) * holonomyAround B c = holonomyAround B c * g (c 0) := by
  have hne : g (c 0) ≠ 0 := fun e => by simpa [e] using hg.2 (c 0) (hcV 0)
  have h1 := holonomyAround_gaugeTransform_of_mem_gaugeGroup hU hV hg B hcV hcd hc0
  rw [holonomyAround_congr fun τ => alongCurve_congr fun a => h a _ (hcV τ)] at h1
  conv_lhs => rw [h1]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The imaginary part of a quaternion of norm one that commutes with a quaternion of norm one
near a unit imaginary quaternion `h` has a component along `h` that is bounded below. -/
theorem abs_inner_im_of_commute {p q h : ℍ[ℝ]} (hpq : p * q = q * p) (hq : ‖q‖ = 1)
    (hh0 : h.re = 0) (hqh : ‖q - h‖ ≤ 1 / 4) :
    ‖p.im‖ / 2 ≤ |inner ℝ p.im h| := by
  have h1 := congrArg QuaternionAlgebra.imI hpq
  have h2 := congrArg QuaternionAlgebra.imJ hpq
  have h3 := congrArg QuaternionAlgebra.imK hpq
  simp only [Quaternion.imI_mul] at h1
  simp only [Quaternion.imJ_mul] at h2
  simp only [Quaternion.imK_mul] at h3
  have hre : |q.re| ≤ 1 / 4 := by
    have e : |inner ℝ (1 : ℍ[ℝ]) (q - h)| ≤ ‖(1 : ℍ[ℝ])‖ * ‖q - h‖ := abs_real_inner_le_norm _ _
    simp only [Quaternion.inner_def, one_mul, Quaternion.re_star, Quaternion.re_sub, hh0,
      sub_zero, norm_one] at e
    exact e.trans hqh
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  have hre2 : q.re ^ 2 ≤ 1 / 16 := by
    have := mul_self_le_mul_self (abs_nonneg _) hre
    rw [abs_mul_abs_self] at this
    nlinarith
  have hp : ‖p.im‖ ^ 2 = p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp
  have hiq : inner ℝ p.im q = p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
    simp [inner_eq_components]
  have hlag : (inner ℝ p.im q) ^ 2 = ‖p.im‖ ^ 2 * (1 - q.re ^ 2) := by
    rw [hiq, hp, show 1 - q.re ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 by linarith]
    have e1 : p.imJ * q.imK - p.imK * q.imJ = 0 := by linarith
    have e2 : p.imK * q.imI - p.imI * q.imK = 0 := by linarith
    have e3 : p.imI * q.imJ - p.imJ * q.imI = 0 := by linarith
    linear_combination -(p.imJ * q.imK - p.imK * q.imJ) * e1 -
      (p.imK * q.imI - p.imI * q.imK) * e2 - (p.imI * q.imJ - p.imJ * q.imI) * e3
  have hbig : 3 / 4 * ‖p.im‖ ≤ |inner ℝ p.im q| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs, hlag]
    nlinarith [sq_nonneg ‖p.im‖]
  have hdiff : |inner ℝ p.im q - inner ℝ p.im h| ≤ ‖p.im‖ * (1 / 4) := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hqh (norm_nonneg _))
  have := abs_sub_abs_le_abs_sub (inner ℝ p.im q) (inner ℝ p.im h)
  linarith

end SingularInstanton
