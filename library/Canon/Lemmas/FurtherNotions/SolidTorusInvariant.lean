/-
The holomorphic type D invariant of a solid torus.
-/
import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.BorderedFloer.CurveInvariant.Models
import Canon.Lemmas.BorderedFloer.TorusPart.TypeD
import Canon.Lemmas.FurtherNotions.SolidTorusParametrisation
import Canon.Lemmas.FurtherNotions.SolidTorusTypeD

/-!
# The holomorphic invariant of a solid torus

A type D structure over the algebra of the reversed torus circle whose generators lie in the
idempotents of one pair is a structure over the torus algebra.  A parametrisation of the boundary
torus by the plane that lies over a parametrisation by the polygon agrees with it on the cores of
the handles.  With these two facts the solid torus in which the image of the diagonal bounds has
the invariant with two generators and the arrow `ρ₁ + ρ₃`.

## Main results

* `BorderedFloer.exists_isTorusPart`: the structure over the torus algebra.
* `BorderedFloer.agreeOnCores_of_polygon`: parametrisations by the plane and by the polygon.
* `BorderedFloer.SolidModel.exists_isTorusCFD_slopeOne`: the invariant of the solid torus.
-/

open scoped Manifold ContDiff Real
open Set BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness (torusCoord)

namespace BorderedFloer

open MatchedAlgebra TorusPart

/-- A type D structure over the algebra of the reversed torus circle with all generators in the
idempotents of one pair is a structure over the torus algebra. -/
theorem exists_isTorusPart (N : TypeDStructure (borderedDGA torusCircle.reverse))
    (h : ∀ x, (N.idem x).card = 1) :
    ∃ X : TypeD N.Gen, IsTorusPart N X ∧ (∀ x, X.idem x = partIdem (N.idem x)) ∧
      ∀ x y, X.δ x y = algebraPart (N.δ x y) := by
  have hz (x y i j) (hij : ¬ i ≤ j) : (N.δ x y).toStrands (oneStrand i j) = 0 := by
    rw [← N.idem_mul_δ_mul_idem x y, mul_assoc]
    refine (idempotent_mul_apply _ _ _).trans (if_neg fun e => ?_)
    have hs : (oneStrand i j).source = ∅ := by
      ext m
      simp [Strand.mem_source, oneStrand_apply, hij]
    rw [hs, Finset.image_empty] at e
    simpa [← e] using h x
  refine ⟨⟨fun x => partIdem (N.idem x), Matrix.of fun x y => algebraPart (N.δ x y),
    fun x y => (typeDPart N).idem_mul_δ_mul_idem ⟨x, h x⟩ ⟨y, h y⟩, ?_⟩,
    fun x => ⟨?_, fun y i j => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  · ext1 x y
    have e := congrFun (congrFun (typeDPart N).δ_mul_δ ⟨x, h x⟩) ⟨y, h y⟩
    rw [Matrix.mul_apply] at e ⊢
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv h) _ _ fun z => rfl).symm.trans e
  · have key : ∀ s : Finset (Fin 2), s.card = 1 →
        s = if partIdem s = 0 then {1} else {0} := by decide
    exact key _ (h x)
  · refine (algebraPart_apply _ i j).trans ?_
    split_ifs with hij
    exacts [rfl, (hz x y i j hij).symm]

/-- The points of the plane over the lines through the middles of opposite sides of the polygon. -/
theorem torusCoord_mul_exp (r : ℝ) :
    torusCoord ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) = (0, -(r / 2)) ∧
      torusCoord (Complex.I * ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I))) =
        (r / 2, 0) := by
  have h0 : TorusSurface.squareCoord
      ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) = (r / 2, 0) := by
    have hs : (0 : ℝ) < √2 / 2 := by positivity
    rcases eq_or_ne r 0 with rfl | hr
    · simp [TorusSurface.squareCoord, TorusSurface.toSquare]
    · have hr' := abs_ne_zero.2 hr
      simp only [TorusSurface.squareCoord, TorusSurface.toSquare, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_pi_div_four, Real.sin_pi_div_four, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
      ext
      · field_simp
      · simp
  constructor
  · rw [torusCoord, h0, neg_zero]
  · rw [torusCoord, TorusSurface.squareCoord_mul_I, h0]
    simp

/-- A parametrisation of a torus by the plane that lies over one by the polygon agrees with it on
the cores of the handles. -/
theorem agreeOnCores_of_polygon {M : Type*} {φ : ℝ × ℝ → M} {ψ : torusCircle.Surface → M}
    (h : ∀ x : Metric.closedBall (0 : ℂ) 1, φ (torusCoord x) = ψ (Surface.mk x)) :
    AgreeOnCores φ ψ := by
  intro r hr
  have key (n : ℕ) : ψ (Surface.polar torusCircle r ((2 * n + 1) / 8)) = φ (torusCoord
      (Complex.I ^ n * ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)))) := by
    have e : (r : ℂ) * Complex.exp (((2 * π * ((2 * n + 1) / 8) : ℝ) : ℂ) * Complex.I) =
        Complex.I ^ n * ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) := by
      nth_rw 2 [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [Surface.polar, dif_pos hr, ← h, ← e]
  have h2 (z : ℂ) : Complex.I ^ 2 * ((r : ℂ) * z) = ((-r : ℝ) : ℂ) * z := by
    rw [Complex.I_sq]
    push_cast
    ring
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  rw [pow_zero, one_mul, (torusCoord_mul_exp r).1] at k0
  rw [pow_one, (torusCoord_mul_exp r).2] at k1
  rw [h2, (torusCoord_mul_exp (-r)).1] at k2
  rw [pow_succ', mul_assoc, h2, (torusCoord_mul_exp (-r)).2] at k3
  norm_num at k0 k1 k2 k3 ⊢
  refine ⟨k0.trans ?_, k1, k2.trans ?_, k3⟩ <;> congr 2 <;> ring

namespace SolidModel

open CurveUniqueness
open CurveInvariantModel (slopeOne)

/-- In the solid torus of slope one the diagonal of the square runs along the circle over `1`. -/
theorem coe_framed_slopeOne {x : ℝ} (hx : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1) :
    (coe (framed torusCircle !![1, 0; -1, 1] (Surface.mk ⟨x, hx⟩))).2 = 1 := by
  have hd : (squareDir x).re = (squareDir x).im := by
    rw [squareDir, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, toAngles x = (c : ℂ) * squareDir x := by
    unfold toAngles
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  change (coe (atAngles 1 (plane !![1, 0; -1, 1] (toAngles x)))).2 = 1
  rw [coe_atAngles (by norm_num), hc]
  simp [plane, hd]

/-- **The solid torus in which the curve of slope one bounds.**  The image of the diagonal is the
circle over `1`, and the invariant has the arrow `ρ₁ + ρ₃` from a generator in `ι₀` to one in
`ι₁`. -/
theorem exists_isTorusCFD_slopeOne :
    ∃ φ : ℝ × ℝ → SolidModel, (∀ t, (SolidModel.coe (φ (t, t))).2 = 1) ∧
      IsTorusCFD φ CurveInvariantModel.slopeOne := by
  obtain ⟨φ, hφ, h⟩ := exists_isBorderedStructure
    (A := !![1, 0; -1, 1]) (by simp [Matrix.det_fin_two])
  obtain ⟨N, hN, a, b, hab, hc, ha, hb, haa, hba, hbb, hδ⟩ := exists_isTypeDRepresentative_slopeOne
  obtain ⟨X, hX, hXi, hXδ⟩ := exists_isTorusPart N fun x => by
    rcases hc x with rfl | rfl
    · rw [ha]; rfl
    · rw [hb]; rfl
  refine ⟨φ, fun t => ?_, hφ, orientation, _, N, X, hN.choose_spec.1.1, agreeOnCores_of_polygon h,
    hN, hX, ?_⟩
  · have ht : |t - round t| ≤ 1 / 2 := abs_sub_round t
    have hx : ((-2 * (t - round t) : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
      linarith
    have e : φ (t, t) = φ (torusCoord ((-2 * (t - round t) : ℝ) : ℂ)) := by
      refine (hφ.apply_eq_iff _ _).2 ⟨round t, round t, ?_⟩
      have hs (x : ℝ) : TorusSurface.toSquare (x : ℂ) = x := by
        rcases eq_or_ne x 0 with rfl | hx
        · simp [TorusSurface.toSquare]
        · simp [TorusSurface.toSquare, hx]
      rw [torusCoord, TorusSurface.squareCoord, hs, Complex.ofReal_re, Complex.ofReal_im]
      ext <;> simp <;> ring
    rw [e, h ⟨_, hx⟩, coe_framed_slopeOne hx]
  · have hf : Function.Bijective ![a, b] := by
      refine ⟨fun i j hij => ?_, fun c => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all
      · rcases hc c with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    refine isHomotopyEquivalent_of_renaming (Equiv.ofBijective _ hf) (fun i => ?_) fun i j => ?_
    · fin_cases i
      · exact (hXi a).trans (by rw [ha]; decide)
      · exact (hXi b).trans (by rw [hb]; decide)
    · fin_cases i <;> fin_cases j
      · exact (hXδ a a).trans (by rw [haa, map_zero]; decide +kernel)
      · refine (hXδ a b).trans ?_
        rw [hδ, map_mul, map_mul, map_add, algebraPart_idempotent, algebraPart_idempotent]
        refine Eq.trans (congrArg₂ (fun a b => _ * (a + b) * _)
          (algebraPart_chordElement (c := (2, 3)) (by decide))
          (algebraPart_chordElement (c := (0, 1)) (by decide))) ?_
        decide +kernel
      · exact (hXδ b a).trans (by rw [hba, map_zero]; decide +kernel)
      · exact (hXδ b b).trans (by rw [hbb, map_zero]; decide +kernel)

end SolidModel

end BorderedFloer
