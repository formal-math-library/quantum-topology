/-
A box round two thirds of the ring of a slab and the points of the coloured ring.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.SlabRing
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.RibbonDiagram.Figure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A box round two thirds of a ring

The ring of radius `2` at height `0` of a slab is cut by a box: the cube is wrapped round the
axis so that its vertical line over the centre is the part of the ring between the parameters
`φ + 1 / 12` and `φ + 3 / 4`, the rows lying along the radius and the framing of the rows along
the axis.

## Main definitions

* `LatticeConjectures.Skein.arcBox`: the box.
* `LatticeConjectures.Skein.ringPoints`: the coloured points of the ring over a set of
  parameters.

## Main results

* `LatticeConjectures.Skein.isBoxes_arcBox`: it is a box.
* `LatticeConjectures.Skein.image_column_arcBox`: it carries the vertical ribbon over the centre
  to the ring.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The parameter of the ring at the height `t` of the box that starts at `φ + 1 / 12`. -/
def boxParam (φ t : ℝ) : ℝ :=
  φ + 1 / 12 + 2 / 3 * t

/-- The box round the part of the ring of radius `2` between `φ + 1 / 12` and `φ + 3 / 4`. -/
def arcBox (φ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ringStrand (2 + Real.arctan (p.2.1 - 1 / 2) / 8) (Real.arctan (p.1 - 1 / 2) / 8)
    (boxParam φ p.2.2)

/-- The ring is periodic. -/
theorem ringStrand_add_int (r w s : ℝ) (n : ℤ) : ringStrand r w (s + n) = ringStrand r w s := by
  simp only [ringStrand, show 2 * Real.pi * (s + n) = 2 * Real.pi * s + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The velocity of the ring is periodic. -/
theorem deriv_ringStrand_add_int (r w s : ℝ) (n : ℤ) :
    deriv (ringStrand r w) (s + n) = deriv (ringStrand r w) s := by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · s) (funext fun x => ringStrand_add_int r w x n)

/-- Two parameters of positive radii give one point only for equal radii and heights and
parameters that differ by an integer. -/
theorem ringStrand_inj {r w s r' w' s' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : ringStrand r w s = ringStrand r' w' s') :
    r = r' ∧ w = w' ∧ ∃ n : ℤ, s - s' = n := by
  simp only [ringStrand, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e' := Real.sin_sq_add_cos_sq (2 * Real.pi * s')
  have hsq : r ^ 2 = r' ^ 2 := by
    linear_combination (r * Real.cos (2 * Real.pi * s) + r' * Real.cos (2 * Real.pi * s')) * h1 +
      (r * Real.sin (2 * Real.pi * s) + r' * Real.sin (2 * Real.pi * s')) * h2 -
      r ^ 2 * e + r' ^ 2 * e'
  obtain rfl : r = r' := by nlinarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' h1) (mul_left_cancel₀ hr.ne' h2))
  refine ⟨rfl, h3, k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linear_combination hk

/-- The box is smooth. -/
theorem contDiff_arcBox (φ : ℝ) : ContDiff ℝ ∞ (arcBox φ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.arctan (p.2.1 - 1 / 2) :=
    Real.contDiff_arctan.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.arctan (p.1 - 1 / 2) :=
    Real.contDiff_arctan.comp (by fun_prop)
  exact contDiff_ringStrand.comp
    ((contDiff_const.add (h1.div_const 8)).prodMk ((h2.div_const 8).prodMk
      (by fun_prop)))

/-- The differential of the box. -/
theorem fderiv_arcBox (φ : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (arcBox φ) p v =
      (v.1 / (8 * (1 + (p.1 - 1 / 2) ^ 2))) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
      (v.2.1 / (8 * (1 + (p.2.1 - 1 / 2) ^ 2))) •
        (Real.cos (2 * Real.pi * boxParam φ p.2.2), Real.sin (2 * Real.pi * boxParam φ p.2.2),
          (0 : ℝ)) +
      (2 / 3 * v.2.2) • deriv (ringStrand (2 + Real.arctan (p.2.1 - 1 / 2) / 8)
        (Real.arctan (p.1 - 1 / 2) / 8)) (boxParam φ p.2.2) := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨a, b, c⟩ := v
  have hd := (contDiff_arcBox φ).differentiable (by simp) (x, y, t)
  have hlin : ∀ x₀ a₀ : ℝ, HasDerivAt (fun u : ℝ => x₀ + a₀ * u) a₀ 0 := fun x₀ a₀ => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a₀).const_add x₀
  have hline : HasDerivAt (fun u : ℝ => (x + a * u, y + b * u, t + c * u)) (a, b, c) 0 :=
    (hlin x a).prodMk ((hlin y b).prodMk (hlin t c))
  have hR := (((hlin y b).sub_const (1 / 2)).arctan.div_const 8).const_add 2
  have hW := ((hlin x a).sub_const (1 / 2)).arctan.div_const 8
  have hS := (((hlin t c).const_mul (2 / 3)).const_add (φ + 1 / 12)).const_mul (2 * Real.pi)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  refine hcomp.unique (((hR.mul hS.cos).prodMk ((hR.mul hS.sin).prodMk hW)).congr_deriv ?_)
  rw [deriv_ringStrand]
  simp only [boxParam, ← div_div, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero,
    zero_add, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The box keeps the orientation of space. -/
theorem det3_fderiv_arcBox_pos (φ : ℝ) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (arcBox φ) p (1, 0, 0)) (fderiv ℝ (arcBox φ) p (0, 1, 0))
      (fderiv ℝ (arcBox φ) p (0, 0, 1)) := by
  have hR : (0 : ℝ) < 2 + Real.arctan (p.2.1 - 1 / 2) / 8 := by
    linarith [Real.neg_pi_div_two_lt_arctan (p.2.1 - 1 / 2), Real.pi_lt_four]
  simp only [fderiv_arcBox, deriv_ringStrand, det3, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  set c := Real.cos (2 * Real.pi * boxParam φ p.2.2)
  set s := Real.sin (2 * Real.pi * boxParam φ p.2.2)
  set R := 2 + Real.arctan (p.2.1 - 1 / 2) / 8
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set A := (1 : ℝ) / (8 * (1 + (p.1 - 1 / 2) ^ 2)) with hA
  set B := (1 : ℝ) / (8 * (1 + (p.2.1 - 1 / 2) ^ 2)) with hB
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  refine lt_of_lt_of_eq (mul_pos (mul_pos hA0 hB0)
    (mul_pos (show (0 : ℝ) < 2 / 3 * (2 * Real.pi) by positivity) hR)) ?_
  simp only [zero_div, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero]
  linear_combination (-(A * B * (2 / 3 * (2 * Real.pi) * R))) * hcs

/-- Two points of the box coincide only if they are the same, when their heights differ by less
than three halves. -/
theorem arcBox_eq_imp {φ : ℝ} {p p' : ℝ × ℝ × ℝ} (h₁ : p.2.2 - p'.2.2 < 3 / 2)
    (h₂ : p'.2.2 - p.2.2 < 3 / 2) (h : arcBox φ p = arcBox φ p') : p = p' := by
  obtain ⟨x, y, t⟩ := p
  obtain ⟨x', y', t'⟩ := p'
  obtain ⟨hy', hx', n, hn⟩ := ringStrand_inj
    (by linarith [Real.neg_pi_div_two_lt_arctan (y - 1 / 2), Real.pi_lt_four])
    (by linarith [Real.neg_pi_div_two_lt_arctan (y' - 1 / 2), Real.pi_lt_four]) h
  have hx : x = x' := by
    have := Real.arctan_injective (a₁ := x - 1 / 2) (a₂ := x' - 1 / 2) (by linarith)
    linarith
  have hy : y = y' := by
    have := Real.arctan_injective (a₁ := y - 1 / 2) (a₂ := y' - 1 / 2) (by linarith)
    linarith
  simp only [boxParam] at hn
  dsimp only at h₁ h₂
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have : n < 1 ∧ -1 < n := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    omega
  subst hn0
  simp only [Int.cast_zero] at hn
  exact Prod.ext hx (Prod.ext hy (show t = t' by linarith))

/-- The box does not meet itself. -/
theorem injOn_arcBox (φ : ℝ) : InjOn (arcBox φ) (Icc 0 1) := fun _ hp _ hp' h => by
  obtain ⟨-, -, h0, h1⟩ := mem_Icc_space_iff.1 hp
  obtain ⟨-, -, h0', h1'⟩ := mem_Icc_space_iff.1 hp'
  exact arcBox_eq_imp (by linarith) (by linarith) h

/-- It is a box. -/
theorem isBoxes_arcBox (φ : ℝ) : IsBoxes fun _ : Unit => arcBox φ where
  contDiff _ := contDiff_arcBox φ
  det_pos _ := det3_fderiv_arcBox_pos φ
  injOn _ := injOn_arcBox φ
  disjoint j j' h := absurd (Subsingleton.elim j j') h

/-- The box lies in the shell round the ring. -/
theorem arcBox_mem_shell (φ : ℝ) (p : ℝ × ℝ × ℝ) :
    planarNorm (arcBox φ p) ∈ Ioo (3 / 2) (5 / 2) ∧
      (arcBox φ p).2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (p.2.1 - 1 / 2)
  have h2 := Real.arctan_lt_pi_div_two (p.2.1 - 1 / 2)
  have h3 := Real.neg_pi_div_two_lt_arctan (p.1 - 1 / 2)
  have h4 := Real.arctan_lt_pi_div_two (p.1 - 1 / 2)
  have hpi := Real.pi_lt_four
  have hn : planarNorm (arcBox φ p) = 2 + Real.arctan (p.2.1 - 1 / 2) / 8 :=
    planarNorm_ringStrand (by linarith) _ _
  rw [hn]
  simp only [arcBox, ringStrand, mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The line over the centre of the cube is the ring, framed by the axis. -/
theorem arcBox_centre (φ t : ℝ) :
    arcBox φ (1 / 2, 1 / 2, t) = ringStrand 2 0 (boxParam φ t) ∧
      ∀ v : ℝ × ℝ × ℝ, v.2.1 = 0 → fderiv ℝ (arcBox φ) (1 / 2, 1 / 2, t) v =
        (v.1 / 8) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          (2 / 3 * v.2.2) • deriv (ringStrand 2 0) (boxParam φ t) := by
  refine ⟨by simp [arcBox], fun v hv => ?_⟩
  rw [fderiv_arcBox, hv]
  norm_num

variable {C : Type u}

/-- The coloured points of the ring of radius `2` framed by the axis over the parameters in
`J`, for a signed colour. -/
def ringPoints (a : C × Bool) (J : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ s ∈ J, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ c : ℝ,
    z = (ringStrand 2 0 s, (x * outward a.2) • deriv (ringStrand 2 0) s,
      y • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + c • deriv (ringStrand 2 0) s, a.1)}

/-- The points over a union of sets of parameters. -/
theorem ringPoints_union (a : C × Bool) (J J' : Set ℝ) :
    ringPoints a (J ∪ J') = ringPoints a J ∪ ringPoints a J' := by
  ext z
  simp only [ringPoints, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- The points depend on the parameters only up to integers. -/
theorem ringPoints_subset (a : C × Bool) {J J' : Set ℝ}
    (h : ∀ s ∈ J, ∃ n : ℤ, s + n ∈ J') : ringPoints a J ⊆ ringPoints a J' := by
  rintro _ ⟨s, hs, x, hx, y, hy, c, rfl⟩
  obtain ⟨n, hn⟩ := h s hs
  exact ⟨s + n, hn, x, hx, y, hy, c, by rw [ringStrand_add_int, deriv_ringStrand_add_int]⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the ring coloured by a signed colour. -/
theorem shapeFigure_slabRing (a : C × Bool) :
    shapeFigure (slabRing a.1 a.2 2 0) = (ringPoints a (Icc 0 1), ∅) := by
  refine Prod.ext ?_ (range_eq_empty_iff.2 ⟨fun c => c.elim0⟩)
  ext z
  simp only [shapeFigure, ringPoints, mem_ofPred_eq]
  have hf : ∀ (r : Fin 1) (s : ℝ),
      (slabRing a.1 a.2 2 0).framing r s = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := fun _ s => by
    change ringFraming 0 s = _
    simp [ringFraming]
  constructor
  · rintro ⟨r, s, hs, x, hx, y, hy, c, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, c, by rw [hf r s]; rfl⟩
  · rintro ⟨s, hs, x, hx, y, hy, c, rfl⟩
    exact ⟨(0 : Fin 1), s, hs, x, hx, y, hy, c, by rw [hf 0 s]; rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The box carries the vertical ribbon over the centre to the ring.** -/
theorem image_column_arcBox (φ : ℝ) (a : C × Bool) (t₀ t₁ : ℝ) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (arcBox φ z.1,
      fderiv ℝ (arcBox φ) z.1 z.2.1, fderiv ℝ (arcBox φ) z.1 z.2.2.1, z.2.2.2)) ''
        {z | z ∈ (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).column ∧
          z.1.2.2 ∈ Icc t₀ t₁} =
      ringPoints a (Icc (boxParam φ t₀) (boxParam φ t₁)) := by
  ext w
  constructor
  · rintro ⟨⟨⟨p₁, p₂, t⟩, ⟨v₁, v₂, v₃⟩, ⟨n₁, n₂, n₃⟩, col⟩,
      ⟨⟨b, hb, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, ht⟩, rfl⟩
    obtain rfl : b = ((1 / 2, 1 / 2), (1, 0), a.1, a.2) := hb
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 ht ⊢
    subst e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨boxParam φ t, ⟨?_, ?_⟩, 2 / 3 * x, by positivity, y / 8, by positivity, 2 / 3 * n₃,
      ?_⟩
    · simp only [boxParam]; linarith [ht.1]
    · simp only [boxParam]; linarith [ht.2]
    · obtain ⟨h1, h2⟩ := arcBox_centre φ t
      rw [h1, h2 _ rfl, h2 _ (by simp)]
      simp [mul_assoc]
  · rintro ⟨s, hs, x, hx, y, hy, c, rfl⟩
    set t : ℝ := 3 / 2 * (s - φ - 1 / 12) with ht
    have hst : boxParam φ t = s := by rw [ht, boxParam]; ring
    refine ⟨((1 / 2, 1 / 2, t), (0, 0, 3 / 2 * x * outward a.2), (8 * y, 0, 3 / 2 * c), a.1),
      ⟨⟨_, rfl, 3 / 2 * x, by positivity, 8 * y, by positivity, rfl, rfl, rfl, rfl, rfl,
        (mul_one _).symm, (mul_zero _).symm, rfl⟩, ?_⟩, ?_⟩
    · simp only [boxParam] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨h1, h2⟩ := arcBox_centre φ t
      dsimp only
      rw [h1, h2 _ rfl, h2 _ rfl, hst]
      simp only [Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩ <;> simp [← mul_assoc]

end LatticeConjectures.Skein
