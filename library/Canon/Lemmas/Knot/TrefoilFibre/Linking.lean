/-
The cycles of the fibre of the trefoil and their copies displaced off it.
-/
import Canon.Lemmas.Knot.TrefoilFibre.Curves
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Linking of the cycles of the fibre of the trefoil

The complement of a cycle of the surface maps to the circle by the direction from the cycle.  Seen
in this way, the cycle displaced off the surface winds once around itself, and the next of the three
cycles does not wind around it.

## Main definitions

* `TrefoilFibre.off`: the surface displaced, in the complement of a cycle.
* `TrefoilFibre.around`: the direction from a cycle, a map from its complement to the circle.

## Main results

* `TrefoilFibre.homotopic_around_off_cycle`: a cycle displaced off the surface winds once around
  itself.
* `TrefoilFibre.nullhomotopic_around_off_cycle`: the next cycle does not wind around it.
-/

open Set Function Metric
open scoped ComplexConjugate
open Manifold.SaddleFlow (coord)

noncomputable section

namespace TrefoilFibre

/-! ### The direction from a cycle -/

/-- The direction from the cycle that avoids `c` to a point of the sphere. -/
def dir (c : ℂ) (p : ℂ × ℂ) : ℂ :=
  ⟨(p.1 * conj (halfAngle (conj c * p.2).im)).im, -((conj c * p.2).re + 1 / 2)⟩

theorem continuous_dir (c : ℂ) : Continuous (dir c) := by
  have := continuous_halfAngle
  have h1 : Continuous fun p : ℂ × ℂ => (p.1 * conj (halfAngle (conj c * p.2).im)).im := by
    fun_prop
  have h2 : Continuous fun p : ℂ × ℂ => -((conj c * p.2).re + 1 / 2) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The direction vanishes only on the cycle. -/
theorem exists_cycleMap_eq {c : ℂ} (hc : c ^ 3 = 1) {p : ℂ × ℂ} (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1)
    (h : dir c p = 0) : ∃ z : Circle, cycleMap c z = p := by
  set w := conj c * p.2 with hw
  have hcw : c * w = p.2 := by rw [hw, ← mul_assoc, mul_comm c, conj_mul_self_of_pow hc, one_mul]
  have hwn : ‖p.2‖ = ‖w‖ := by
    rw [← hcw, norm_mul, Complex.norm_eq_one_of_pow_eq_one hc three_ne_zero, one_mul]
  have hre : w.re = -(1 / 2) := by
    have := congrArg Complex.im h
    simp only [dir, ← hw, Complex.zero_im] at this
    linarith
  have him : (p.1 * conj (halfAngle w.im)).im = 0 := congrArg Complex.re h
  set r := (p.1 * conj (halfAngle w.im)).re
  have hr : p.1 * conj (halfAngle w.im) = r := Complex.ext rfl (by simp [him])
  have hr' : (r : ℂ) * halfAngle w.im = p.1 := by
    rw [← hr, mul_assoc, Complex.conj_mul', norm_halfAngle]
    norm_num
  have hn : r ^ 2 + w.im ^ 2 = 3 / 4 := by
    have h1 : ‖p.1‖ ^ 2 = r ^ 2 := by
      rw [← hr', norm_mul, norm_halfAngle, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ‖p.2‖ ^ 2 = 1 / 4 + w.im ^ 2 := by
      rw [hwn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
      ring
    linarith
  have hκ := κ_pos.ne'
  let z : Circle := ⟨⟨r / κ, w.im / κ⟩, by
    show _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    field_simp
    rw [κ_sq, hn]⟩
  refine ⟨z, Prod.ext ?_ ?_⟩
  · show ((κ * (r / κ) : ℝ) : ℂ) * halfAngle (κ * (w.im / κ)) = p.1
    rw [mul_div_cancel₀ _ hκ, mul_div_cancel₀ _ hκ, hr']
  · show c * (-(1 / 2) + ((κ * (w.im / κ) : ℝ) : ℂ) * Complex.I) = p.2
    rw [mul_div_cancel₀ _ hκ, ← hcw]
    congr 1
    exact Complex.ext (by simp [hre]) (by simp)

/-- The cube root of unity `e^{2πi/3}`. -/
def root : ℂ := ⟨-(1 / 2), κ⟩

theorem root_pow : root ^ 3 = 1 := by
  have h := κ_sq
  apply Complex.ext
  · simp [root, pow_succ]
    linear_combination 3 / 2 * h
  · simp [root, pow_succ]
    linear_combination -κ * h

theorem turn_pi_div_six (p : ℂ × ℂ) :
    turn (1 * (Real.pi / 6)) p = (Complex.I * p.1, ⟨1 / 2, κ⟩ * p.2) := by
  have h3 : Complex.exp ((1 * (Real.pi / 6) : ℝ) * (3 * Complex.I)) = Complex.I := by
    refine (congrArg Complex.exp ?_).trans Complex.exp_pi_div_two_mul_I
    push_cast
    ring
  have h2 : Complex.exp ((1 * (Real.pi / 6) : ℝ) * (2 * Complex.I)) = ⟨1 / 2, κ⟩ := by
    have h : ((1 * (Real.pi / 6) : ℝ) : ℂ) * (2 * Complex.I) = (Real.pi / 3 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [h]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
      rfl
  rw [turn, h3, h2]

/-- The displaced cycle winds once around the cycle. -/
theorem dir_turn_add_ne_zero {c : ℂ} (hc : c ^ 3 = 1) (z : Circle) {s : ℝ} (hs : 0 ≤ s) :
    dir c (turn (1 * (Real.pi / 6)) (cycleMap c z)) + s * z ≠ 0 := by
  have hy := abs_κ_mul_im_lt z
  set y := κ * (z : ℂ).im with hy'
  have hw : conj c * ((⟨1 / 2, κ⟩ : ℂ) * (cycleMap c z).2) =
      ⟨-(1 / 4) - κ * y, (y - κ) / 2⟩ := by
    show conj c * (⟨1 / 2, κ⟩ * (c * (-(1 / 2) + (y : ℝ) * Complex.I))) = _
    have h1 : conj c * (⟨1 / 2, κ⟩ * (c * (-(1 / 2) + (y : ℝ) * Complex.I))) =
        (conj c * c) * (⟨1 / 2, κ⟩ * (-(1 / 2) + (y : ℝ) * Complex.I)) := by ring
    rw [h1, conj_mul_self_of_pow hc, one_mul]
    apply Complex.ext <;> simp <;> ring
  have hm := re_halfAngle_mul_conj_pos (y' := (y - κ) / 2) hy
  intro h
  rw [turn_pi_div_six, dir] at h
  simp only [hw] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have h1 : (Complex.I * (cycleMap c z).1 * conj (halfAngle ((y - κ) / 2))).im =
      κ * (z : ℂ).re * (halfAngle y * conj (halfAngle ((y - κ) / 2))).re := by
    show (Complex.I * ((κ * (z : ℂ).re : ℝ) * halfAngle y) * _).im = _
    rw [show Complex.I * ((κ * (z : ℂ).re : ℝ) * halfAngle y) * conj (halfAngle ((y - κ) / 2)) =
      ((κ * (z : ℂ).re : ℝ) : ℂ) * (Complex.I * (halfAngle y * conj (halfAngle ((y - κ) / 2)))) by
        ring, Complex.im_ofReal_mul, Complex.I_mul_im]
  rw [Complex.add_re, Complex.re_ofReal_mul, h1, Complex.zero_re] at hre
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im] at him
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  have hξ : (z : ℂ).re = 0 := by
    have h2 : (z : ℂ).re * (κ * (halfAngle y * conj (halfAngle ((y - κ) / 2))).re + s) = 0 := by
      linear_combination hre
    have h3 := mul_pos κ_pos hm
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  rw [hξ, mul_zero, zero_add] at hz
  have hκ := κ_sq
  have him' : 3 / 4 * (z : ℂ).im - 1 / 4 + s * (z : ℂ).im = 0 := by
    have : -(-(1 / 4) - κ * y + 1 / 2) + s * (z : ℂ).im = 0 := him
    rw [hy'] at this
    linear_combination this - (z : ℂ).im * hκ
  rcases mul_self_eq_one_iff.1 hz with h2 | h2 <;> rw [h2] at him' <;> linarith

/-- The next cycle, displaced, does not wind around the cycle. -/
theorem dir_turn_im_neg {c : ℂ} (hc : c ^ 3 = 1) (z : Circle) :
    (dir c (turn (1 * (Real.pi / 6)) (cycleMap (root * c) z))).im < 0 := by
  rw [turn_pi_div_six]
  have h : conj c * ((⟨1 / 2, κ⟩ : ℂ) * (cycleMap (root * c) z).2) =
      ⟨1 / 2, -(κ * (z : ℂ).im)⟩ := by
    show conj c * (⟨1 / 2, κ⟩ * (root * c * (-(1 / 2) + (κ * (z : ℂ).im : ℝ) * Complex.I))) = _
    have h1 : conj c * (⟨1 / 2, κ⟩ * (root * c * (-(1 / 2) + (κ * (z : ℂ).im : ℝ) * Complex.I))) =
        (conj c * c) * ((⟨1 / 2, κ⟩ * root) * (-(1 / 2) + (κ * (z : ℂ).im : ℝ) * Complex.I)) := by
      ring
    have h2 : (⟨1 / 2, κ⟩ : ℂ) * root = -1 := by
      have := κ_sq
      apply Complex.ext
      · simp [root]
        linear_combination -this
      · simp [root]
        ring
    rw [h1, h2, conj_mul_self_of_pow hc, one_mul]
    apply Complex.ext <;> simp
  show -((conj c * _).re + 1 / 2) < 0
  rw [h]
  norm_num

/-! ### Winding -/

/-- The surface turned by `π / 6`, in the complement of a cycle. -/
def off (c : ℂ) (hc : c ^ 3 = 1) : C(fibre, ↥(range (embed ∘ cycle c hc))ᶜ) :=
  ⟨fun x => ⟨push x 1, by
    rintro ⟨z, hz⟩
    rcases x.2.2.2.lt_or_eq with h | h
    · exact push_notMem h ⟨one_pos, le_rfl⟩ ⟨_, hz⟩
    · have h1 : cycleMap c z = turn (1 * (Real.pi / 6)) x :=
        coord.injective (congrArg Subtype.val hz)
      have h2 : poly x = 0 := Complex.ext h.symm x.2.2.1
      have h3 := (cycleMap_mem hc z).2
      rw [h1, poly_turn, h2, mul_zero] at h3
      exact h3.false⟩, (continuous_push 1).subtype_mk _⟩

/-- The map from the complement of a cycle to the circle, the direction from the cycle. -/
def around (c : ℂ) (hc : c ^ 3 = 1) : C(↥(range (embed ∘ cycle c hc))ᶜ, Circle) :=
  Circle.unitDirection ⟨fun p => dir c (coord.symm p.1), by
    have := continuous_dir c
    fun_prop⟩ fun p h => by
      have hp : ‖(coord.symm p.1).1‖ ^ 2 + ‖(coord.symm p.1).2‖ ^ 2 = 1 := by
        rw [← norm_sq_coord, coord.apply_symm_apply, norm_eq_of_mem_sphere, one_pow]
      obtain ⟨z, hz⟩ := exists_cycleMap_eq hc hp h
      exact p.2 ⟨z, Subtype.ext ((congrArg coord hz).trans (coord.apply_symm_apply _))⟩

/-- The direction from a cycle to a curve displaced off the surface, up to homotopy. -/
theorem homotopic_around_off (c : ℂ) (hc : c ^ 3 = 1) (C : C(Circle, fibre)) (G : C(Circle, ℂ))
    (hG : ∀ z, G z ≠ 0) (h : ∀ (t : unitInterval) (z : Circle),
      (1 - t : ℝ) * dir c (turn (1 * (Real.pi / 6)) (C z)) + (t : ℝ) * G z ≠ 0) :
    ((around c hc).comp ((off c hc).comp C)).Homotopic (Circle.unitDirection G hG) := by
  let F : C(Circle, ℂ) := ⟨fun z => dir c (turn (1 * (Real.pi / 6)) (C z)),
    (continuous_dir c).comp (contDiff_turn.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.comp C.continuous)))⟩
  have h0 : ∀ z, F z ≠ 0 := fun z h1 => h 0 z (by
    rw [show dir c (turn (1 * (Real.pi / 6)) (C z)) = 0 from h1]
    simp)
  have h1 : (around c hc).comp ((off c hc).comp C) = Circle.unitDirection F h0 := by
    refine ContinuousMap.ext fun z => Circle.ext ?_
    show dir c (coord.symm (coord _)) / ‖dir c (coord.symm (coord _))‖ = _
    rw [coord.symm_apply_apply]
    rfl
  rw [h1]
  exact Circle.unitDirection_homotopic ⟨fun a : unitInterval × Circle =>
    (1 - a.1 : ℝ) * F a.2 + (a.1 : ℝ) * G a.2, by fun_prop⟩
    (fun a => h a.1 a.2) _ _ _ _ (fun z => by simp) fun z => by simp

/-- A cycle displaced off the surface winds once around itself. -/
theorem homotopic_around_off_cycle (c : ℂ) (hc : c ^ 3 = 1) :
    ((around c hc).comp ((off c hc).comp (cycle c hc))).Homotopic (ContinuousMap.id Circle) := by
  have h1 : ∀ z : Circle, (z : ℂ) / (‖(z : ℂ)‖ : ℝ) = z := fun z => by
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  have hid : Circle.unitDirection
      ⟨fun z : Circle => (z : ℂ), continuous_subtype_val⟩ Circle.coe_ne_zero =
        ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => Circle.ext (h1 z)
  rw [← hid]
  refine homotopic_around_off c hc _ _ _ fun t z h => ?_
  replace h : (1 - t : ℝ) * dir c (turn (1 * (Real.pi / 6)) (cycleMap c z)) + (t : ℝ) * z = 0 := h
  rcases t.2.2.lt_or_eq with ht | ht
  · have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht
    refine dir_turn_add_ne_zero hc z (div_nonneg t.2.1 h1.le)
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h1.ne') ?_)
    rw [mul_add, mul_zero, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h1.ne']
    exact h
  · rw [ht, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at h
    exact Circle.coe_ne_zero z h

/-- The next cycle displaced off the surface does not wind around the cycle. -/
theorem nullhomotopic_around_off_cycle (c : ℂ) (hc : c ^ 3 = 1) (h : (root * c) ^ 3 = 1) :
    ((around c hc).comp ((off c hc).comp (cycle (root * c) h))).Nullhomotopic := by
  have hI : ∀ z, ContinuousMap.const Circle (-Complex.I) z ≠ 0 := fun _ =>
    neg_ne_zero.2 Complex.I_ne_zero
  refine ⟨Circle.unitDirection _ hI 1, homotopic_around_off c hc _ _ hI fun t z h0 => ?_⟩
  have h1 := dir_turn_im_neg hc z
  have h2 := congrArg Complex.im h0
  simp only [ContinuousMap.const_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.neg_im,
    Complex.I_im, Complex.zero_im] at h2
  replace h2 : (1 - t : ℝ) * (dir c (turn (1 * (Real.pi / 6)) (cycleMap (root * c) z))).im +
    t * -1 = 0 := h2
  rcases t.2.2.lt_or_eq with ht | ht
  · nlinarith [t.2.1, mul_neg_of_pos_of_neg (sub_pos.2 ht) h1]
  · rw [ht] at h2
    norm_num at h2

end TrefoilFibre

end
