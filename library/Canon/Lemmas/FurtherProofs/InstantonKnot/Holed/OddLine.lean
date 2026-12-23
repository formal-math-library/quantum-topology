/-
The line of the twisted bundle over the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.OddTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SecondFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Axis
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The line of the twisted bundle

The line bundle of constant curvature over the torus and the complex numbers make up a bundle of
quaternion algebras.  It is isomorphic to the twisted bundle, which has a flat connection.

## Main results

* `FurtherProofs.InstantonKnot.isOfLine_oddTorus`: both bundles belong to the same lines.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.ofSnd`: lines over the second factor of a
  product.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- The lines over the second factor of a product. -/
theorem QuaternionBundle.IsOfLine.ofSnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {m n l : ℕ}
    {T' : MetricFrame I' N n} {F : QuaternionBundle T'} {P : N → Matrix (Fin l) (Fin l) ℂ}
    (h : F.IsOfLine P) (T : MetricFrame I M m) : (F.ofSnd T).IsOfLine fun p => P p.2 := by
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  exact ⟨fun p => U p.2, fun p => s p.2, fun p => hU p.2, fun p => hs p.2,
    MetricBundle.isSmooth_iff.2 fun p => (hi.isSmoothAt p.2).ofSnd,
    fun a => MetricBundle.isSmooth_iff.2 fun p => ((hf a).isSmoothAt p.2).ofSnd⟩

section Turns

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ} {g : X → ℍ[ℝ]} {x : X}

private theorem contDiffAt_turn {U : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {A B C : ℍ[ℝ] → ℍ[ℝ]}
    (h : ∀ t p, U t p = cos t • A p + sin t • B p + C p) (ha : ContDiffAt ℝ ∞ a x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => U (a y) (g y)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => ((U (a y)).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) x := by
    refine (contMDiffAt_clm_of_apply fun p => ?_).contDiffAt
    refine ContDiffAt.contMDiffAt (((ha.cos.smul contDiffAt_const).add
      (ha.sin.smul contDiffAt_const)).add contDiffAt_const |>.congr_of_eventuallyEq
        (.of_forall fun y => h (a y) p))
  exact h1.clm_apply hg

private theorem contDiffAt_lineTurn (ha : ContDiffAt ℝ ∞ a x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => lineTurn (Circle.exp (a y)) (g y)) x :=
  contDiffAt_turn (U := fun t => lineTurn (Circle.exp t)) (A := fun p => ofPair 0 ⟨p.imJ, p.imK⟩)
    (B := fun p => ofPair 0 ⟨-p.imK, p.imJ⟩) (C := fun p => ofPair ⟨p.re, p.imI⟩ 0)
    (fun t p => by
      ext <;> simp [lineTurn_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring) ha hg

private theorem contDiffAt_axisTurn (ha : ContDiffAt ℝ ∞ a x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => axisTurn (Circle.exp (a y)) (g y)) x :=
  contDiffAt_turn (U := fun t => axisTurn (Circle.exp t))
    (A := fun p => ofPair ⟨0, p.imI⟩ ⟨0, p.imK⟩) (B := fun p => ofPair ⟨0, p.imK⟩ ⟨0, -p.imI⟩)
    (C := fun p => ofPair ⟨p.re, 0⟩ ⟨p.imJ, 0⟩)
    (fun t p => by
      ext <;> simp [axisTurn_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring) ha hg

end Turns

private theorem axisTurn_axisTurn (c d : Circle) (p : ℍ[ℝ]) :
    axisTurn c (axisTurn d p) = axisTurn (c * d) p := by
  ext <;> simp [axisTurn_apply] <;> ring

private theorem coe_exp_int (n : ℤ) : (Circle.exp (π * n) : ℂ) = ((-1) ^ n : ℝ) := by
  rw [Circle.coe_exp]
  push_cast
  rw [mul_right_comm, mul_comm _ (n : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem halfTurn_eq (m : Fin 2 → ℤ) (p : ℍ[ℝ]) : halfTurn m p =
    axisTurn (Circle.exp (π * m 1)) (lineTurn (Circle.exp (π * m 0)) p) := by
  ext <;> simp only [halfTurn_apply, axisTurn_apply, lineTurn_apply, coe_exp_int, re_ofPair,
    imI_ofPair, imJ_ofPair, imK_ofPair, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The angle between the imaginary units of both bundles. -/
private def tilt (r : ℝ) : ℝ := π * smoothTransition (3 * r - 1)

private theorem contDiff_tilt : ContDiff ℝ ∞ tilt :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

private theorem tilt_of_neg {r : ℝ} (hr : r < 0) : tilt r = 0 := by
  rw [tilt, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem tilt_of_lt {r : ℝ} (hr : 2 / 3 < r) : tilt r = π := by
  rw [tilt, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The isomorphism of the fibres. -/
private def oddTurn (q : FlatTorus 2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (lineTurn (Circle.exp (2 * π * torusCoord 0 0 q))).trans
    ((axisTurn (Circle.exp (tilt (torusCoord 0 1 q)))).trans
      (lineTurn (Circle.exp (-(π * torusCoord 0 0 q)))))

private theorem torusCoord_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    torusCoord 0 i (proj y) = Int.fract (y i) := by
  obtain ⟨m, hm⟩ := exists_torusCoord_proj 0 i y
  have h := (AddCircle.equivIco (1 : ℝ) ((0 : Fin 3) / 3) (proj y i)).2
  refine (Int.fract_eq_iff.2 ⟨?_, ?_, -m, ?_⟩).symm
  · simpa [torusCoord] using h.1
  · simpa [torusCoord] using h.2
  · rw [hm]
    push_cast
    ring

private theorem exp_add_int (r : ℝ) (n : ℤ) : Circle.exp (r + 2 * π * n) = Circle.exp r := by
  rw [mul_comm]
  exact Circle.periodic_exp.int_mul n r

/-- The isomorphism in the gauge `k`, over the plane. -/
private theorem halfTurn_oddTurn {k : Fin 3} {b : ℤ} {m : Fin 2 → ℤ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y 1 ∈ Ioo (b - 1 / 3 : ℝ) (b + 1))
    (hm : ∀ i, torusCoord k i (proj y) = y i + m i) (p : ℍ[ℝ]) :
    halfTurn (fun i => ⌊torusCoord k i (proj y)⌋) (oddTurn (proj y) p) =
      axisTurn (Circle.exp (π * (b + m 1))) (lineTurn (Circle.exp (-(π * (y 0 + m 0))))
        (axisTurn (Circle.exp (tilt (y 1 - b))) (lineTurn (Circle.exp (2 * π * y 0 -
          2 * π * (y 0 + m 0) * (y 1 - b))) (lineTurn (squareLine.phase k (proj y)) p)))) := by
  have h0 : Circle.exp (π * (⌊y 0⌋ + m 0 : ℤ)) * Circle.exp (-(π * Int.fract (y 0))) =
      Circle.exp (-(π * (y 0 + m 0))) := by
    rw [← Circle.exp_add, ← exp_add_int (-(π * (y 0 + m 0))) (⌊y 0⌋ + m 0), Int.fract]
    push_cast
    ring_nf
  have h1 : Circle.exp (2 * π * Int.fract (y 0)) = Circle.exp (2 * π * y 0) := by
    rw [← exp_add_int (2 * π * Int.fract (y 0)) ⌊y 0⌋, Int.fract]
    ring_nf
  have h2 : squareLine.phase k (proj y) = Circle.exp (2 * π * (y 0 + m 0) * Int.fract (y 1)) := by
    rw [phase_squareLine, hm, torusCoord_proj]
  rw [halfTurn_eq, oddTurn, h2]
  simp only [LinearIsometryEquiv.trans_apply, hm, Int.floor_add_intCast, torusCoord_proj, h1]
  rw [lineTurn_lineTurn (Circle.exp (π * _)), h0, lineTurn_lineTurn (Circle.exp (2 * π * y 0 - _)),
    ← Circle.exp_add]
  rcases le_or_gt (b : ℝ) (y 1) with h | h
  · have h3 : ⌊y 1⌋ = b := Int.floor_eq_iff.2 ⟨h, hy.2⟩
    rw [Int.fract, h3, sub_add_cancel]
    push_cast
    rfl
  · have h3 : ⌊y 1⌋ = b - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hy.1], by simpa using h⟩
    have h4 : Int.fract (y 1) = y 1 - b + 1 := by
      rw [Int.fract, h3]
      push_cast
      ring
    have h5 : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    have h6 (d : Circle) (p : ℍ[ℝ]) : lineTurn d (axisTurn (Circle.exp π) p) =
        axisTurn (Circle.exp π) (lineTurn d⁻¹ p) := by rw [axisTurn_lineTurn h5, inv_inv]
    rw [h4, h3, tilt_of_lt (r := y 1 - b + 1) (by linarith [hy.1]),
      tilt_of_neg (r := y 1 - b) (by linarith), Circle.exp_zero, axisTurn_one, h6,
      lineTurn_lineTurn, lineTurn_lineTurn, axisTurn_axisTurn, ← Circle.exp_neg,
      ← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_add]
    push_cast
    ring_nf

/-- The isomorphism carries smooth sections to smooth ones. -/
private theorem isSmooth_oddTurn {s : FlatTorus 2 → ℍ[ℝ]}
    (hs : squareLine.toQuaternionBundle.IsSmooth s) :
    oddTorus.IsSmooth fun q => oddTurn q (s q) := by
  refine MetricBundle.isSmooth_iff.2 fun q => ?_
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hk := squareTorus.mem_source_index (proj x)
  choose m hm using eventually_torusCoord_proj hk
  have h1 : ContDiffAt ℝ ∞ (fun y => lineTurn (squareLine.phase (squareTorus.index (proj x))
      (proj y)) (s (proj y))) x := ((hs.contMDiffAt hk).comp x (contMDiff_proj ∞ x)).contDiffAt
  refine (MetricBundle.isSmoothAt_iff hk).2 (contMDiffAt_of_proj ?_)
  have h2 : ∀ᶠ y in 𝓝 x, y 1 ∈ Ioo (⌊x 1⌋ - 1 / 3 : ℝ) (⌊x 1⌋ + 1) :=
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 1).continuousAt.eventually
      (Ioo_mem_nhds (by linarith [Int.floor_le (x 1)]) (Int.lt_floor_add_one _))
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (h2.mp ((eventually_all.2 hm).mono fun y h3 h4 => halfTurn_oddTurn h4 h3 _))
  exact contDiffAt_axisTurn contDiffAt_const (contDiffAt_lineTurn (by fun_prop)
    (contDiffAt_axisTurn (contDiff_tilt.contDiffAt.comp x (by fun_prop))
      (contDiffAt_lineTurn (by fun_prop) h1)))

/-- **The line of the twisted bundle** over the torus is the line bundle of constant curvature. -/
theorem isOfLine_oddTorus {n : ℕ} {P : FlatTorus 2 → Matrix (Fin n) (Fin n) ℂ}
    (h : squareLine.toQuaternionBundle.IsOfLine P) : oddTorus.IsOfLine P := by
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  refine ⟨fun q => (U q).trans (oddTurn q), s, fun q p p' => ?_, hs, isSmooth_oddTurn hi,
    fun a => isSmooth_oddTurn (hf a)⟩
  simp only [LinearIsometryEquiv.trans_apply, oddTurn, hU, lineTurn_mul, axisTurn_mul]

end FurtherProofs.InstantonKnot
