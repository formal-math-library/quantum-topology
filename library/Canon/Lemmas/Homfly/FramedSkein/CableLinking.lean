/-
The self-linking of a cable of the unknot framed by the torus.
-/
import Canon.Homfly.FramedCollarAction
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Homfly.FramedSkein.UnknotTube
import Canon.Lemmas.Skein.LensSpace.ShellCollar
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.BandAnnulus

/-!
# The self-linking of the cables of the unknot

The curve of class `γ (1, 0)` of the boundary of the standard solid torus of space, framed by the
torus, has the self-linking number `-(γ 0 0) (γ 1 0)`.

## Main results

* `Homfly.exists_map_cable_core_eq_mk`: the class of this curve in space.
* `Homfly.totalLinkingIntegral_cableBand`: its linking integral.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Real Set Skein GaussLinking Braid Braid.ClosedBraid
open Knot (coords3 coords3_apply)

/-- The point of the angles `θ`, `φ` at the distance `L` from the unit circle in a tube whose
coordinate `y` has the horizontal radius `R y`. -/
def tubePoint (R : ℝ → ℝ) (L θ φ : ℝ) : ℝ × ℝ × ℝ :=
  (R (L * cos φ) * cos θ, R (L * cos φ) * sin θ, -(L * sin φ))

/-- Equal points of a tube with positive radii which determine `y` have the same coordinates. -/
theorem tubePoint_eq_imp {R : ℝ → ℝ} {S : Set ℝ} (hS : InjOn R S) (hpos : ∀ y ∈ S, 0 < R y)
    {L L' θ θ' φ φ' : ℝ} (hL : 0 < L) (hL' : 0 < L') (hy : L * cos φ ∈ S)
    (hy' : L' * cos φ' ∈ S) (h : tubePoint R L θ φ = tubePoint R L' θ' φ') :
    L = L' ∧ (∃ k : ℤ, θ - θ' = 2 * π * k) ∧ ∃ l : ℤ, φ - φ' = 2 * π * l := by
  simp only [tubePoint, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hp := hpos _ hy
  have hsq : R (L * cos φ) ^ 2 = R (L' * cos φ') ^ 2 := by
    linear_combination (R (L * cos φ) * cos θ + R (L' * cos φ') * cos θ') * h0 +
      (R (L * cos φ) * sin θ + R (L' * cos φ') * sin θ') * h1 -
      R (L * cos φ) ^ 2 * sin_sq_add_cos_sq θ + R (L' * cos φ') ^ 2 * sin_sq_add_cos_sq θ'
  have hR : R (L * cos φ) = R (L' * cos φ') :=
    (pow_left_inj₀ hp.le (hpos _ hy').le two_ne_zero).1 hsq
  have hc := hS hy hy' hR
  have hLsq : L ^ 2 = L' ^ 2 := by
    linear_combination (L * cos φ + L' * cos φ') * hc - (L * sin φ + L' * sin φ') * h2 -
      L ^ 2 * sin_sq_add_cos_sq φ + L' ^ 2 * sin_sq_add_cos_sq φ'
  have hLL : L = L' := (pow_left_inj₀ hL.le hL'.le two_ne_zero).1 hLsq
  subst hLL
  rw [← hR] at h0 h1
  exact ⟨rfl, Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hp.ne' h0) (mul_left_cancel₀ hp.ne' h1)),
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hL.ne' hc)
        (mul_left_cancel₀ hL.ne' (neg_injective h2)))⟩

/-- Two parallels of slope `(m, n)` of the boundary of the standard solid torus in space have the
linking integral `-4π m n`. -/
theorem gaussLinking_tubePoint_parallel (m n g h : ℤ) (hdet : m * h - g * n = 1) {L : ℝ}
    (hL : 0 < L) {a b : ℝ} (hne : a ≠ b) (hlt : |a - b| < π) :
    gaussLinking (2 * π) (fun x => tubePoint (fun y => exp (-y)) L (m * x + g * a) (n * x + h * a))
        (fun x => tubePoint (fun y => exp (-y)) L (m * x + g * b) (n * x + h * b)) =
      4 * π * ((-(m * n) : ℤ) : ℝ) := by
  have hper : ∀ (R : ℝ → ℝ) (L θ φ : ℝ) (k l : ℤ),
      tubePoint R L (θ + k * (2 * π)) (φ + l * (2 * π)) = tubePoint R L θ φ := by
    intro R L θ φ k l
    simp [tubePoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  -- the two parallels are drawn apart onto tori of the radii `2` and `1`
  let c : ℝ → ℝ := fun u => sin u ^ 2
  have hc0 : ∀ u, 0 ≤ c u := fun u => sq_nonneg _
  have hc1 : ∀ u, c u ≤ 1 := fun u => sin_sq_le_one u
  have h1 := gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun u x => tubePoint (fun y => exp (-y)) ((1 - c u) * L + c u * 2)
      (m * x + (1 - c u) * (g * a)) (n * x + (1 - c u) * (h * a)))
    (g₂ := fun u x => tubePoint (fun y => exp (-y)) ((1 - c u) * L + c u * 1)
      (m * x + (1 - c u) * (g * b)) (n * x + (1 - c u) * (h * b)))
    (by simp only [tubePoint, c]; fun_prop) (by simp only [tubePoint, c]; fun_prop)
    (fun u x => by
      refine (congrArg₂ (tubePoint _ _) ?_ ?_).trans (hper _ _ _ _ m n) <;> ring)
    (fun u x => by
      refine (congrArg₂ (tubePoint _ _) ?_ ?_).trans (hper _ _ _ _ m n) <;> ring)
    (fun u x x' he => by
      obtain ⟨hLL, ⟨k, hk⟩, l, hl⟩ := tubePoint_eq_imp (S := univ)
        (exp_injective.comp neg_injective).injOn (fun y _ => exp_pos _)
        (by rcases (hc1 u).lt_or_eq with h' | h' <;> nlinarith [hc0 u])
        (by rcases (hc1 u).lt_or_eq with h' | h' <;> nlinarith [hc0 u]) trivial trivial he
      have hcz : c u = 0 := by linarith
      rw [hcz] at hk hl
      have hdR : (m : ℝ) * h - g * n = 1 := by exact_mod_cast hdet
      have hab : a - b = 2 * π * ((m * l - n * k : ℤ) : ℝ) := by
        push_cast
        linear_combination (m : ℝ) * hl - (n : ℝ) * hk - (a - b) * hdR
      have hlt1 : |((m * l - n * k : ℤ) : ℝ)| < 1 := by
        rw [hab, abs_mul, abs_of_pos two_pi_pos] at hlt
        nlinarith [pi_pos]
      have hz : m * l - n * k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt1)
      rw [hz] at hab
      exact hne (by simpa [sub_eq_zero] using hab))
    0 (π / 2)
  -- the radii become those of tori of revolution
  have hinj : ∀ d ∈ Icc (0 : ℝ) 1,
      InjOn (fun y => (1 - d) * exp (-y) + d * (4 - y)) (Icc (-2 : ℝ) 2) := fun d hd => by
    refine StrictAntiOn.injOn fun y _ y' _ hyy => ?_
    have he : exp (-y') < exp (-y) := exp_lt_exp.2 (neg_lt_neg hyy)
    rcases hd.2.lt_or_eq with hd1 | hd1
    · nlinarith [hd.1]
    · rw [hd1]
      linarith
  have h2 := gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun u x => tubePoint (fun y => (1 - c u) * exp (-y) + c u * (4 - y)) 2
      (m * x + c u * (π / 2)) (n * x - c u * π))
    (g₂ := fun u x => tubePoint (fun y => (1 - c u) * exp (-y) + c u * (4 - y)) 1
      (m * x + c u * (π / 2)) (n * x - c u * π))
    (by simp only [tubePoint, c]; fun_prop) (by simp only [tubePoint, c]; fun_prop)
    (fun u x => by
      refine (congrArg₂ (tubePoint _ _) ?_ ?_).trans (hper _ _ _ _ m n) <;> ring)
    (fun u x => by
      refine (congrArg₂ (tubePoint _ _) ?_ ?_).trans (hper _ _ _ _ m n) <;> ring)
    (fun u x x' he => by
      have hbd : ∀ r : ℝ, 0 ≤ r → r ≤ 2 → ∀ φ : ℝ, r * cos φ ∈ Icc (-2 : ℝ) 2 :=
        fun r h0 h2 φ => ⟨by nlinarith [neg_one_le_cos φ], by nlinarith [cos_le_one φ]⟩
      obtain ⟨hLL, -⟩ := tubePoint_eq_imp (hinj _ ⟨hc0 u, hc1 u⟩)
        (fun y hy => by
          rcases (hc1 u).lt_or_eq with h' | h'
          · nlinarith [exp_pos (-y), hy.2, hc0 u]
          · rw [h']
            linarith [hy.2])
        two_pos one_pos (hbd 2 two_pos.le le_rfl _) (hbd 1 zero_le_one one_le_two _) he
      norm_num at hLL)
    0 (π / 2)
  have htp : ∀ ρ x : ℝ, tubePoint (fun y => 4 - y) ρ (m * x + π / 2) (n * x - π) =
      cyc (torusPoint ρ ((n : ℤ) * x) (((-m : ℤ) : ℝ) * x)) := by
    intro ρ x
    simp [tubePoint, cyc_apply, torusPoint, cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi,
      sin_sub_pi]
  simp only [c, sin_zero, sin_pi_div_two, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h1 h2
  rw [h1, h2]
  simp only [htp]
  rw [gaussLinking_cyc, gaussLinking_torusPoint_slope_pair n (-m) n (-m) zero_le_one
    one_lt_two (by norm_num)]
  push_cast
  ring

/-- The band of the core, seen as a cable in space. -/
def cableBand (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ p =>
  unknotTube (Collar.outer Lens.shell (TorusPlacement.slopeEmbedding γ
    ((Circle.exp (2 * π * p.1), -1 + 8⁻¹ * p.2), 0)))

/-- The core decorating the curve of class `γ (1, 0)` of the boundary of the solid torus gives in
space the band `Homfly.cableBand γ`. -/
theorem exists_map_cable_core_eq_mk {R : Type*} [CommRing R] (a z δ : R)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cableBand γ),
      FramedSkein.map a z δ contMDiff_unknotTube injective_unknotTube preserves_unknotTube
          (FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell
            (TorusAlgebra.decorate a z δ γ
              (FramedAnnulus.closure a z δ ([] : List (Fin (1 - 1) × Bool)))) 1) =
        FramedSkein.mk (Manifold.Orientation.euclidean 3) a z δ (cableBand γ) hb := by
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  have hband : ∀ (i) (p : ℝ × ℝ),
      FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)) i p =
        ((Circle.exp (2 * π * p.1), -1 + 8⁻¹ * p.2), 0) := fun i p => by
    have h : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
        (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) i) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
    simp [FramedAnnulus.braidBands, ClosedBraidBand.band, ClosedBraidBand.angle, h, strandPos,
      strand, pagePos]
  rw [show (1 : FramedSkeinAlgebra annulusOrientation a z δ) =
      FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) from rfl,
    FramedAnnulus.closure, TorusAlgebra.decorate, FramedSkein.map_mk, FramedSkein.collarAction]
  erw [FramedSkein.pushUnion_mk, FramedSkein.map_mk]
  have hj : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cableBand γ) := by
    have h := ((((FramedAnnulus.isBandFamily_braidBands ([] : List (Fin (1 - 1) × Bool))).comp_of_preserves
      (o := thickenedOrientation annulusOrientation) (TorusPlacement.contMDiff_slopeEmbedding γ)
      (TorusPlacement.injective_slopeEmbedding γ)
      (TorusPlacement.preserves_slopeEmbedding γ)).comp_of_preserves
      (Collar.contMDiff_level Lens.isCollarOfEnd_shell.1.contMDiff Collar.contDiff_lift)
      (Collar.injective_level Lens.isCollarOfEnd_shell.2.1 Collar.deriv_lift_pos)
      (Collar.preserves_level Lens.isCollarOfEnd_shell.1.contMDiff
        Lens.isCollarOfEnd_shell.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)).comp_of_preserves
      contMDiff_unknotTube injective_unknotTube preserves_unknotTube)
    replace h := IsBandFamily.reindex h (finCongr hn.symm).injective
    convert h using 2 with i
    funext p
    simp [cableBand, hband, Collar.outer]
  refine ⟨hj, FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _
    ((finCongr (Nat.add_zero _)).trans (finCongr hn)) fun i => ?_)⟩
  induction i using Fin.addCases with
  | left i =>
    funext p
    show unknotTube _ = _
    erw [Fin.append_left]
    simp [cableBand, hband]
  | right i => exact i.elim0

/-- The cable of class `γ (1, 0)` of the unknot, framed by the torus, has the self-linking
number `-(γ 0 0) (γ 1 0)`. -/
theorem totalLinkingIntegral_cableBand (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    totalLinkingIntegral (cableBand γ) = 4 * π * ((-(γ 0 0 * γ 1 0) : ℤ) : ℝ) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact γ.det_coe
  have hedge : ∀ t : ℝ, edgeCurve (cableBand γ) 0 t = fun s =>
      tubePoint (fun y => exp (-y)) (exp 2) ((γ 0 0 : ℝ) * (2 * π * s) +
        (γ 0 1 : ℝ) * arctan (-1 + 8⁻¹ * t)) ((γ 1 0 : ℝ) * (2 * π * s) +
        (γ 1 1 : ℝ) * arctan (-1 + 8⁻¹ * t)) := fun t => by
    funext s
    have hl : Collar.lift 0 = 2 := by norm_num [Collar.lift]
    simp only [edgeCurve, cableBand, Collar.outer, TorusPlacement.slopeEmbedding,
      TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus, Function.comp_apply, Prod.map_apply,
      id_eq, ← Circle.exp_intCast_mul, ← Circle.exp_add, hl, Lens.shell, unknotTube, tubePoint,
      coords3_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  rw [totalLinkingIntegral, Fin.sum_univ_one, Fin.sum_univ_one, hedge, hedge]
  have hab : arctan (-1 + 8⁻¹ * 1) ≠ arctan (-1 + 8⁻¹ * (-1)) :=
    fun h => by linarith [arctan_injective h]
  have hlt : |arctan (-1 + 8⁻¹ * 1) - arctan (-1 + 8⁻¹ * (-1))| < π := by
    rw [abs_lt]
    constructor <;> linarith [neg_pi_div_two_lt_arctan (-1 + 8⁻¹ * 1 : ℝ),
      arctan_lt_pi_div_two (-1 + 8⁻¹ * 1 : ℝ), neg_pi_div_two_lt_arctan (-1 + 8⁻¹ * (-1) : ℝ),
      arctan_lt_pi_div_two (-1 + 8⁻¹ * (-1) : ℝ)]
  have hk := gaussLinking_tubePoint_parallel (γ 0 0) (γ 1 0) (γ 0 1) (γ 1 1) hdet (exp_pos 2)
    hab hlt
  have h1 := gaussLinking_comp_mul_left two_pi_pos.ne' (2 * π)
    (fun x => tubePoint (fun y => exp (-y)) (exp 2) ((γ 0 0 : ℝ) * x +
      (γ 0 1 : ℝ) * arctan (-1 + 8⁻¹ * 1)) ((γ 1 0 : ℝ) * x +
      (γ 1 1 : ℝ) * arctan (-1 + 8⁻¹ * 1)))
    (fun x => tubePoint (fun y => exp (-y)) (exp 2) ((γ 0 0 : ℝ) * x +
      (γ 0 1 : ℝ) * arctan (-1 + 8⁻¹ * (-1))) ((γ 1 0 : ℝ) * x +
      (γ 1 1 : ℝ) * arctan (-1 + 8⁻¹ * (-1))))
  rw [div_self two_pi_pos.ne'] at h1
  rw [h1, hk]

end Homfly
