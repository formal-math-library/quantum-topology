/-
The band between the strands of a closed braid on two strands.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Surface.PlanarType
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The band between two strands

A closed braid on two strands whose permutation is trivial has two components, which stay opposite
to each other on a circle of radius `1 / 2` about the point at distance `3 / 2` from the axis, in
every half-plane through the axis.  The segments between them form an annulus.  With one of the
two components run backwards it is an oriented surface of the link, of genus zero.

## Main result

* `Braid.TwoStrandBand.exists_isOrientedSurface`: the annulus.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Braid

namespace TwoStrandBand

open ClosedBraid Knot Filter

/-- A smooth periodic function of the argument is smooth off the origin. -/
theorem contDiffAt_periodic_comp_arg {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2 * Real.pi)) {z₀ : ℂ} (hz : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => f z.arg) z₀ := by
  have hg : ContDiffAt ℝ ∞ (fun z : ℂ => f (z₀.arg + (Complex.log (z / z₀)).im)) z₀ := by
    refine hf.contDiffAt.comp z₀ (contDiffAt_const.add ?_)
    show ContDiffAt ℝ ∞ (Complex.imCLM ∘ fun z : ℂ => Complex.log (z / z₀)) z₀
    refine Complex.imCLM.contDiff.contDiffAt.comp z₀ ?_
    have h1 : ContDiffAt ℂ ∞ Complex.log (z₀ / z₀) :=
      Complex.contDiffAt_log (by rw [div_self hz]; exact Complex.one_mem_slitPlane)
    exact (h1.restrict_scalars ℝ).comp (f := fun z : ℂ => z / z₀) z₀ (contDiffAt_id.div_const z₀)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with z hz'
  have h : ((z.arg : ℝ) : Real.Angle) = ((z₀.arg + (z / z₀).arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Complex.arg_div_coe_angle hz' hz]
    abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [Complex.log_im, show z.arg = z₀.arg + (z / z₀).arg + (k : ℝ) * (2 * Real.pi) by linarith]
  exact hp.int_mul k _

/-- The two strands of a geometric braid on two strands are opposite points of the circle of
radius `1 / 2` about `1 / 2`. -/
theorem strand_opposite : ∀ (w : List (Fin (2 - 1) × Bool)) (k k' : Fin 2), k ≠ k' → ∀ t : ℝ,
    strand w k t + strand w k' t = 1 ∧ ‖2 * strand w k t - 1‖ = 1
  | [], k, k', hkk, t => by
    fin_cases k <;> fin_cases k' <;> simp [strand] at hkk ⊢ <;> norm_num
  | (i, b) :: w, k, k', hkk, t => by
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    have hne : BraidGroup.adjSwap 2 (0 : Fin (2 - 1)) k ≠ BraidGroup.adjSwap 2 0 k' :=
      fun h => hkk ((BraidGroup.adjSwap 2 0).injective h)
    have ih := strand_opposite w _ _ hne (t - 1)
    by_cases ht : t ≤ 1
    · simp only [strand, if_pos ht]
      fin_cases k <;> fin_cases k' <;> simp at hkk ⊢ <;>
        simp [halfTurn] <;>
        · refine ⟨by ring, ?_⟩
          ring_nf
          simp [Complex.norm_exp_ofReal_mul_I]
    · simp only [strand, if_neg ht]
      exact ih

variable {w : List (Fin (2 - 1) × Bool)}

/-- The first coordinate of the unit vector from the middle to the strand of the slot `0`. -/
def dirX (w : List (Fin (2 - 1) × Bool)) (θ : ℝ) : ℝ := 2 * (strandPos w 0 θ).1 - 3

/-- The second coordinate of that unit vector. -/
def dirZ (w : List (Fin (2 - 1) × Bool)) (θ : ℝ) : ℝ := 2 * (strandPos w 0 θ).2

/-- It is a unit vector. -/
theorem dir_sq (hw : strandPerm w = 1) (θ : ℝ) : dirX w θ ^ 2 + dirZ w θ ^ 2 = 1 := by
  set t : ℝ := w.length * Int.fract (θ / (2 * Real.pi)) with ht
  have h := (strand_opposite w 0 1 (by decide) t).2
  have h2 : Complex.normSq (2 * strand w 0 t - 1) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h, one_pow]
  simp [Complex.normSq_apply] at h2
  simp only [dirX, dirZ, strandPos, hw, one_zpow, Equiv.Perm.coe_one, id_eq, pagePos]
  push_cast
  rw [← ht]
  linear_combination h2

/-- The strand of the slot `1` is opposite to that of the slot `0`. -/
theorem strandPos_one (hw : strandPerm w = 1) (θ : ℝ) :
    strandPos w 1 θ = (3 / 2 + -1 / 2 * dirX w θ, -1 / 2 * dirZ w θ) := by
  set t : ℝ := w.length * Int.fract (θ / (2 * Real.pi)) with ht
  have h := (strand_opposite w 0 1 (by decide) t).1
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  simp only [dirX, dirZ, strandPos, hw, one_zpow, Equiv.Perm.coe_one, id_eq, pagePos,
    Prod.mk.injEq]
  push_cast
  rw [← ht]
  constructor <;> linarith

/-- The direction repeats after a full turn. -/
theorem periodic_dir (hw : strandPerm w = 1) :
    Function.Periodic (dirX w) (2 * Real.pi) ∧ Function.Periodic (dirZ w) (2 * Real.pi) := by
  constructor <;> intro θ <;> simp [dirX, dirZ, strandPos_add_two_pi, hw]

/-- The direction is smooth. -/
theorem contDiff_dir (w : List (Fin (2 - 1) × Bool)) :
    ContDiff ℝ ∞ (dirX w) ∧ ContDiff ℝ ∞ (dirZ w) :=
  ⟨(contDiff_const.mul (contDiff_strandPos w 0).fst).sub contDiff_const,
    contDiff_const.mul (contDiff_strandPos w 0).snd⟩

/-- The point of space at the angle `θ`, at signed distance `s` from the middle. -/
def bandAt (w : List (Fin (2 - 1) × Bool)) (θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (3 / 2 + s * dirX w θ, s * dirZ w θ) θ

/-- The band between the two strands. -/
def band (w : List (Fin (2 - 1) × Bool)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ θ s : ℝ, |s| ≤ 1 / 2 ∧ p = bandAt w θ s}

/-- The angle of a point around the axis. -/
def angle (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Complex.arg ⟨p 0, p 1⟩

/-- A function that vanishes on the band. -/
def level (w : List (Fin (2 - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (axisDist p - 3 / 2) * dirZ w (angle p) - p 2 * dirX w (angle p)

/-- On the zero set of `level` this function is nonnegative exactly on the band. -/
def edge (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / 4 - (axisDist p - 3 / 2) ^ 2 - p 2 ^ 2

variable {θ s : ℝ}

/-- The radius of a point of the band is positive. -/
theorem radius_pos (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2) :
    1 ≤ 3 / 2 + s * dirX w θ := by
  have h := dir_sq hw θ
  have h1 : |dirX w θ| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (dirZ w θ)])
  have h2 : |s * dirX w θ| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |s| * |dirX w θ| ≤ 1 / 2 * 1 := mul_le_mul hs h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  linarith [(abs_le.1 h2).1]

/-- The coordinates of a point in cylindrical position. -/
theorem cyl_coords {R z : ℝ} (hR : 0 < R) (θ : ℝ) :
    axisDist (cyl (R, z) θ) = R ∧ cyl (R, z) θ 2 = z ∧
      (angle (cyl (R, z) θ) : Real.Angle) = θ := by
  refine ⟨?_, rfl, ?_⟩
  · have : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
      linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
    simp [axisDist, cyl, this, Real.sqrt_sq hR.le]
  · have he : (⟨cyl (R, z) θ 0, cyl (R, z) θ 1⟩ : ℂ) =
        R * (Real.Angle.cos θ + Real.Angle.sin θ * Complex.I) := by
      apply Complex.ext <;>
        simp [cyl, Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [angle, he]
    exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hR _

/-- A periodic function takes the same value at equal angles. -/
theorem periodic_congr {f : ℝ → ℝ} (hp : Function.Periodic f (2 * Real.pi)) {a b : ℝ}
    (h : (a : Real.Angle) = b) : f a = f b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show a = b + (k : ℝ) * (2 * Real.pi) by linarith]
  exact hp.int_mul k b

/-- The coordinates of a point of the band. -/
theorem bandAt_coords (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2) :
    axisDist (bandAt w θ s) = 3 / 2 + s * dirX w θ ∧ bandAt w θ s 2 = s * dirZ w θ ∧
      dirX w (angle (bandAt w θ s)) = dirX w θ ∧ dirZ w (angle (bandAt w θ s)) = dirZ w θ := by
  obtain ⟨h1, h2, h3⟩ := cyl_coords (z := s * dirZ w θ)
    (lt_of_lt_of_le one_pos (radius_pos (θ := θ) hw hs)) θ
  exact ⟨h1, h2, periodic_congr (periodic_dir hw).1 h3, periodic_congr (periodic_dir hw).2 h3⟩

/-- Membership in the band. -/
theorem mem_band_iff (hw : strandPerm w = 1) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ band w ↔ p ∈ offAxisSet ∧ level w p = 0 ∧ 0 ≤ edge p := by
  constructor
  · rintro ⟨θ, s, hs, rfl⟩
    obtain ⟨hr, hz, hx, hy⟩ := bandAt_coords (θ := θ) hw hs
    refine ⟨?_, ?_, ?_⟩
    · have := radius_pos (θ := θ) hw hs
      exact Real.sqrt_pos.1 (show 0 < axisDist (bandAt w θ s) by rw [hr]; linarith)
    · rw [level, hr, hz, hx, hy]; ring
    · rw [edge, hr, hz]
      have h2 : (3 / 2 + s * dirX w θ - 3 / 2) ^ 2 + (s * dirZ w θ) ^ 2 = s ^ 2 := by
        linear_combination s ^ 2 * dir_sq hw θ
      have := abs_le.1 hs
      nlinarith
  · rintro ⟨hp, hl, he⟩
    have hd := dir_sq hw (angle p)
    set X := dirX w (angle p) with hX
    set Z := dirZ w (angle p) with hZ
    set u := axisDist p - 3 / 2 with hu
    have hl' : u * Z - p 2 * X = 0 := hl
    have he' : 0 ≤ 1 / 4 - u ^ 2 - p 2 ^ 2 := he
    have e1 : (u * X + p 2 * Z) * X = u := by linear_combination u * hd - Z * hl'
    have e2 : (u * X + p 2 * Z) * Z = p 2 := by linear_combination p 2 * hd + X * hl'
    refine ⟨angle p, u * X + p 2 * Z, abs_le_of_sq_le_sq ?_ (by norm_num), ?_⟩
    · have : (u * X + p 2 * Z) ^ 2 = u ^ 2 + p 2 ^ 2 := by
        linear_combination (u ^ 2 + p 2 ^ 2) * hd - (u * Z - p 2 * X) * hl'
      rw [this]
      norm_num
      linarith
    · rw [bandAt, ← hX, ← hZ, e1, e2, hu, add_sub_cancel]
      have hz : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := by
        intro h
        have h0 : p 0 = 0 := congrArg Complex.re h
        have h1 : p 1 = 0 := congrArg Complex.im h
        simp [offAxisSet, h0, h1] at hp
      have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = axisDist p := by
        rw [Complex.norm_def, Complex.normSq_mk, axisDist]; ring_nf
      ext i
      fin_cases i
      · show p 0 = axisDist p * Real.cos (angle p)
        rw [← hn, angle, Complex.norm_mul_cos_arg]
      · show p 1 = axisDist p * Real.sin (angle p)
        rw [← hn, angle, Complex.norm_mul_sin_arg]
      · rfl

/-- The two functions are smooth off the axis. -/
theorem contDiffOn_level (hw : strandPerm w = 1) :
    ContDiffOn ℝ ∞ (level w) offAxisSet ∧ ContDiffOn ℝ ∞ edge offAxisSet := by
  have hC : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Periodic f (2 * Real.pi) →
      ContDiffOn ℝ ∞ (fun p => f (angle p)) offAxisSet := by
    intro f hf hper p hp
    have hz : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := by
      intro h
      have h0 : p 0 = 0 := congrArg Complex.re h
      have h1 : p 1 = 0 := congrArg Complex.im h
      simp [offAxisSet, h0, h1] at hp
    have hm : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => (⟨x 0, x 1⟩ : ℂ)) p :=
      (Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_coord_three 0).prodMk (contDiff_coord_three 1))).contDiffAt
    exact ((contDiffAt_periodic_comp_arg hf hper hz).comp p hm).contDiffWithinAt
  refine ⟨((contDiffOn_axisDist.sub contDiffOn_const).mul
    (hC _ (contDiff_dir w).2 (periodic_dir hw).2)).sub
      ((contDiff_coord_three 2).contDiffOn.mul (hC _ (contDiff_dir w).1 (periodic_dir hw).1)), ?_⟩
  exact (contDiffOn_const.sub ((contDiffOn_axisDist.sub contDiffOn_const).pow 2)).sub
    ((contDiff_coord_three 2).contDiffOn.pow 2)

/-- The differential of `edge`. -/
theorem fderiv_edge {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ offAxisSet)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ edge p v = -2 * ((axisDist p - 3 / 2) * ((p 0 * v 0 + p 1 * v 1) / axisDist p) +
      p 2 * v 2) := by
  have h1 := (((differentiableAt_axisDist hp).hasFDerivAt.sub_const (3 / 2)).pow 2)
  have h2 := ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h := (h1.const_sub (1 / 4)).sub h2
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp [fderiv_axisDist_apply hp]
  ring

/-- `a` times the horizontal unit vector at the angle `θ`, plus `b` times the vertical one. -/
def radial (θ a b : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[a * Real.cos θ, a * Real.sin θ, b]

/-- The differential of `level` on the meridian plane. -/
theorem fderiv_level_radial (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2) (a b : ℝ) :
    fderiv ℝ (level w) (bandAt w θ s) (radial θ a b) = a * dirZ w θ - b * dirX w θ := by
  set R := 3 / 2 + s * dirX w θ with hR
  have hR1 : 1 ≤ R := radius_pos hw hs
  have hp : bandAt w θ s ∈ offAxisSet := ((mem_band_iff hw).1 ⟨θ, s, hs, rfl⟩).1
  have hd := ((contDiffOn_level hw).1.contDiffAt
    (isOpen_offAxisSet.mem_nhds hp)).differentiableAt (by simp)
  have h1 : HasDerivAt (fun x : ℝ => level w (bandAt w θ s + x • radial θ a b))
      (fderiv ℝ (level w) (bandAt w θ s) (radial θ a b)) 0 :=
    hd.hasFDerivAt.hasLineDerivAt _
  have h2 : HasDerivAt (fun x : ℝ => (R + x * a - 3 / 2) * dirZ w θ -
      (s * dirZ w θ + x * b) * dirX w θ) (a * dirZ w θ - b * dirX w θ) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add R).sub_const (3 / 2)).mul_const
      (dirZ w θ) |>.fun_sub ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add
        (s * dirZ w θ)).mul_const (dirX w θ))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hev : ∀ᶠ x : ℝ in 𝓝 0, 0 < R + x * a :=
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds (by simp; linarith)
  filter_upwards [hev] with x hx
  have he : bandAt w θ s + x • radial θ a b = cyl (R + x * a, s * dirZ w θ + x * b) θ := by
    ext i
    fin_cases i <;> simp [bandAt, radial, cyl, ← hR] <;> ring
  obtain ⟨e1, e2, e3⟩ := cyl_coords (z := s * dirZ w θ + x * b) hx θ
  rw [he, level, e1, e2, periodic_congr (periodic_dir hw).1 e3,
    periodic_congr (periodic_dir hw).2 e3]

/-- The differential of `edge` at a point of the band. -/
theorem fderiv_edge_bandAt (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ edge (bandAt w θ s) v = -2 * s *
      (dirX w θ * (Real.cos θ * v 0 + Real.sin θ * v 1) + dirZ w θ * v 2) := by
  have hR := radius_pos (θ := θ) hw hs
  obtain ⟨hr, hz, -, -⟩ := bandAt_coords (θ := θ) hw hs
  rw [fderiv_edge ((mem_band_iff hw).1 ⟨θ, s, hs, rfl⟩).1, hr, hz,
    show bandAt w θ s 0 = (3 / 2 + s * dirX w θ) * Real.cos θ from rfl,
    show bandAt w θ s 1 = (3 / 2 + s * dirX w θ) * Real.sin θ from rfl]
  have h0 : 3 / 2 + s * dirX w θ ≠ 0 := by linarith
  have h1 : ((3 / 2 + s * dirX w θ) * Real.cos θ * v 0 +
      (3 / 2 + s * dirX w θ) * Real.sin θ * v 1) / (3 / 2 + s * dirX w θ) =
        Real.cos θ * v 0 + Real.sin θ * v 1 := by
    rw [div_eq_iff h0]; ring
  rw [h1]
  ring

/-- The value of `edge` at a point of the band. -/
theorem edge_bandAt (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2) :
    edge (bandAt w θ s) = 1 / 4 - s ^ 2 := by
  obtain ⟨hr, hz, -, -⟩ := bandAt_coords (θ := θ) hw hs
  rw [edge, hr, hz]
  linear_combination -(s ^ 2) * dir_sq hw θ

/-- The gradient of `level`. -/
def grad (w : List (Fin (2 - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[fderiv ℝ (level w) p (EuclideanSpace.single 0 1),
    fderiv ℝ (level w) p (EuclideanSpace.single 1 1),
    fderiv ℝ (level w) p (EuclideanSpace.single 2 1)]

/-- The gradient represents the differential. -/
theorem inner_grad (p v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (grad w p) v = fderiv ℝ (level w) p v := by
  conv_rhs => rw [show v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 by
      ext i; fin_cases i <;> simp]
  rw [grad, inner_vec3, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- The normal field: the normalised gradient, cut off near the axis. -/
def normal (w : List (Fin (2 - 1) × Bool)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.smoothTransition (4 * (p 0 ^ 2 + p 1 ^ 2) - 1) / ‖grad w p‖) • grad w p

/-- The gradient does not vanish off the axis. -/
theorem grad_ne_zero (hw : strandPerm w = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ offAxisSet) : grad w p ≠ 0 := by
  intro h
  set X := dirX w (angle p) with hX
  set Z := dirZ w (angle p) with hZ
  set R := axisDist p with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hp
  have hd := ((contDiffOn_level hw).1.contDiffAt
    (isOpen_offAxisSet.mem_nhds hp)).differentiableAt (by simp)
  set v : EuclideanSpace ℝ (Fin 3) := !₂[Z * p 0 / R, Z * p 1 / R, -X] with hv
  have h0 : fderiv ℝ (level w) p v = 0 := by rw [← inner_grad, h, inner_zero_left]
  have h1 : HasDerivAt (fun x : ℝ => level w (p + x • v)) 0 0 := by
    have h4 : HasDerivAt (fun x : ℝ => level w (p + x • v)) (fderiv ℝ (level w) p v) 0 :=
      hd.hasFDerivAt.hasLineDerivAt v
    rwa [h0] at h4
  have h2 : HasDerivAt (fun x : ℝ => (R + x * Z - 3 / 2) * Z - (p 2 + x * -X) * X)
      (Z * Z - -X * X) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const Z).const_add R).sub_const (3 / 2)).mul_const
      Z |>.fun_sub ((((hasDerivAt_id (0 : ℝ)).mul_const (-X)).const_add (p 2)).mul_const X)
  have hev : ∀ᶠ x : ℝ in 𝓝 0, 0 < R + x * Z :=
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds (by simp; linarith)
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR, axisDist]; ring_nf
  have hc : p 0 = R * Real.cos (angle p) := by rw [← hn, angle, Complex.norm_mul_cos_arg]
  have hsn : p 1 = R * Real.sin (angle p) := by rw [← hn, angle, Complex.norm_mul_sin_arg]
  have h3 : HasDerivAt (fun x : ℝ => level w (p + x • v)) (Z * Z - -X * X) 0 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    have he : p + x • v = cyl (R + x * Z, p 2 + x * -X) (angle p) := by
      ext i
      fin_cases i
      · show p 0 + x * (Z * p 0 / R) = (R + x * Z) * Real.cos (angle p)
        rw [hc]; field_simp
      · show p 1 + x * (Z * p 1 / R) = (R + x * Z) * Real.sin (angle p)
        rw [hsn]; field_simp
      · rfl
    obtain ⟨e1, e2, e3⟩ := cyl_coords (z := p 2 + x * -X) hx (angle p)
    rw [he, level, e1, e2, periodic_congr (periodic_dir hw).1 e3,
      periodic_congr (periodic_dir hw).2 e3]
  have := h1.unique h3
  linarith [dir_sq hw (angle p), hX, hZ, show Z * Z - -X * X = X ^ 2 + Z ^ 2 by ring]

/-- The normal field is smooth on all of space. -/
theorem contDiff_normal (hw : strandPerm w = 1) : ContDiff ℝ ∞ (normal w) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge (p 0 ^ 2 + p 1 ^ 2) (1 / 4) with hp | hp
  · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
    refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hp] with x hx
    have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 / 4 := hx
    rw [normal, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, zero_smul]
  · have hp' : p ∈ offAxisSet := show 0 < p 0 ^ 2 + p 1 ^ 2 by linarith
    have hg : ContDiffAt ℝ ∞ (grad w) p := by
      have hf : ContDiffAt ℝ ∞ (fderiv ℝ (level w)) p :=
        ((contDiffOn_level hw).1.contDiffAt (isOpen_offAxisSet.mem_nhds hp')).fderiv_right le_rfl
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i <;> exact hf.clm_apply contDiffAt_const
    have hk : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
        Real.smoothTransition (4 * (x 0 ^ 2 + x 1 ^ 2) - 1)) p :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
        (((contDiff_coord_three 0).pow 2).add ((contDiff_coord_three 1).pow 2))).sub
          contDiff_const)).contDiffAt
    exact (hk.div (hg.norm ℝ (grad_ne_zero hw hp'))
      (norm_ne_zero_iff.2 (grad_ne_zero hw hp'))).smul hg

/-- On the band the normal field is the normalised gradient. -/
theorem normal_bandAt (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2) :
    normal w (bandAt w θ s) = ‖grad w (bandAt w θ s)‖⁻¹ • grad w (bandAt w θ s) := by
  have hr := (bandAt_coords (θ := θ) hw hs).1
  have hR := radius_pos (θ := θ) hw hs
  have hsq : bandAt w θ s 0 ^ 2 + bandAt w θ s 1 ^ 2 = (3 / 2 + s * dirX w θ) ^ 2 := by
    rw [← hr, axisDist, Real.sq_sqrt (by positivity)]
  rw [normal, Real.smoothTransition.one_of_one_le (by rw [hsq]; nlinarith), one_div]

/-- The band is a smooth surface off its edge. -/
theorem isSurfaceAt_band (hw : strandPerm w = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ band w) (he : edge p ≠ 0) : IsSurfaceAt (band w) p := by
  have hp' := (mem_band_iff hw).1 hp
  obtain ⟨θ, s, hs, rfl⟩ := hp
  have hce : Continuous edge := by
    unfold edge
    have := continuous_axisDist
    fun_prop
  refine isSurfaceAt_of_levelSet (U := offAxisSet ∩ {x | 0 < edge x}) (f := level w)
    (isOpen_offAxisSet.inter (isOpen_lt continuous_const hce))
    ⟨hp'.1, lt_of_le_of_ne hp'.2.2 (Ne.symm he)⟩
    ((contDiffOn_level hw).1.mono Set.inter_subset_left).contMDiffOn ?_ ?_
  · intro h0
    have h1 := fderiv_level_radial (θ := θ) hw hs (dirZ w θ) (-dirX w θ)
    rw [mfderiv_eq_fderiv] at h0
    have h2 : (0 : ℝ) = dirZ w θ * dirZ w θ - -dirX w θ * dirX w θ :=
      (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
        A (radial θ (dirZ w θ) (-dirX w θ))) h0).symm.trans h1
    linarith [dir_sq hw θ, show dirZ w θ * dirZ w θ - -dirX w θ * dirX w θ =
      dirX w θ ^ 2 + dirZ w θ ^ 2 by ring]
  · ext x
    simp only [Set.mem_inter_iff, mem_band_iff hw, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h2, -⟩, h1⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨h1.1, h2, h1.2.le⟩, h1⟩

/-- Along its edge the band is a surface with that boundary curve. -/
theorem isSurfaceWithEdgeAt_band (hw : strandPerm w = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ band w) (he : edge p = 0) :
    IsSurfaceWithEdgeAt (band w) {x | x ∈ band w ∧ edge x = 0} p := by
  have hp' := (mem_band_iff hw).1 hp
  obtain ⟨θ, s, hs, rfl⟩ := hp
  rw [edge_bandAt hw hs] at he
  have hd := dir_sq hw θ
  refine isSurfaceWithEdgeAt_of_levelSet (U := offAxisSet) (f := level w) (h := edge)
    (v := radial θ (dirZ w θ) (-dirX w θ)) (w := radial θ (dirX w θ) (dirZ w θ))
    isOpen_offAxisSet hp'.1 (contDiffOn_level hw).1.contMDiffOn
    (contDiffOn_level hw).2.contMDiffOn ?_ ?_ ?_ ?_ ?_
  · intro h0
    rw [mfderiv_eq_fderiv] at h0
    have h2 : (0 : ℝ) = dirZ w θ * dirZ w θ - -dirX w θ * dirX w θ :=
      h0.symm.trans (fderiv_level_radial hw hs _ _)
    nlinarith
  · rw [mfderiv_eq_fderiv]
    refine (fderiv_level_radial hw hs _ _).trans ?_
    show dirX w θ * dirZ w θ - dirZ w θ * dirX w θ = (0 : ℝ)
    ring
  · rw [mfderiv_eq_fderiv]
    intro h0
    have h2 : (0 : ℝ) = -2 * s * (dirX w θ * (Real.cos θ * (dirX w θ * Real.cos θ) +
        Real.sin θ * (dirX w θ * Real.sin θ)) + dirZ w θ * dirZ w θ) :=
      h0.symm.trans (fderiv_edge_bandAt hw hs _)
    have h4 : dirX w θ * (Real.cos θ * (dirX w θ * Real.cos θ) +
        Real.sin θ * (dirX w θ * Real.sin θ)) + dirZ w θ * dirZ w θ = 1 := by
      linear_combination hd + dirX w θ ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [h4] at h2
    have h3 : s = 0 := by linarith
    norm_num [h3] at he
  · ext x
    simp only [Set.mem_inter_iff, mem_band_iff hw, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h1⟩
      exact ⟨⟨h2, h3⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨⟨h1, h2, h3⟩, h1⟩
  · ext x
    simp only [Set.mem_inter_iff, mem_band_iff hw, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨-, h2, -⟩, h3⟩, h1⟩
      exact ⟨⟨h2, h3⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨⟨⟨h1, h2, h3.ge⟩, h3⟩, h1⟩

/-- The parametrisation of the band by the circle and the interval. -/
def param (w : List (Fin (2 - 1) × Bool)) (q : Circle × unitInterval) : band w :=
  ⟨bandAt w (Complex.arg q.1) ((q.2 : ℝ) - 1 / 2), _, _,
    abs_le.2 ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩, rfl⟩

/-- The band is an annulus. -/
theorem isOfType_band (hw : strandPerm w = 1) : Surface.IsOfType (band w) 0 2 0 := by
  have hs : ∀ u : unitInterval, |(u : ℝ) - 1 / 2| ≤ 1 / 2 := fun u =>
    abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  have hc : Continuous (param w) := by
    refine Continuous.subtype_mk ?_ _
    have hcirc : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Periodic f (2 * Real.pi) →
        Continuous fun q : Circle × unitInterval => f (Complex.arg q.1) := fun f hf hper =>
      continuous_iff_continuousAt.2 fun q =>
        (contDiffAt_periodic_comp_arg hf hper (Circle.coe_ne_zero q.1)).continuousAt.comp
          (f := fun q : Circle × unitInterval => (q.1 : ℂ))
          ((continuous_subtype_val.comp continuous_fst).continuousAt)
    have h1 := hcirc _ (contDiff_dir w).1 (periodic_dir hw).1
    have h2 := hcirc _ (contDiff_dir w).2 (periodic_dir hw).2
    have h3 := hcirc _ Real.contDiff_cos Real.cos_periodic
    have h4 := hcirc _ Real.contDiff_sin Real.sin_periodic
    unfold bandAt cyl
    fun_prop
  have hi : Function.Injective (param w) := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have h' := congrArg Subtype.val h
    simp only [param] at h'
    obtain ⟨r1, z1, x1, y1⟩ := bandAt_coords (θ := Complex.arg z) hw (hs u)
    obtain ⟨r2, z2, x2, y2⟩ := bandAt_coords (θ := Complex.arg z') hw (hs u')
    rw [h', r2] at r1
    rw [h', z2] at z1
    rw [h', x2] at x1
    rw [h', y2] at y1
    have hRR := r1
    have hR := radius_pos (θ := Complex.arg z) hw (hs u)
    have hu : (u : ℝ) = u' := by
      rw [x1] at r1
      rw [y1] at z1
      linear_combination -(dirX w (Complex.arg z)) * r1 - dirZ w (Complex.arg z) * z1 -
        ((u : ℝ) - u') * dir_sq hw (Complex.arg z)
    have hcs : Real.cos (Complex.arg z) = Real.cos (Complex.arg z') ∧
        Real.sin (Complex.arg z) = Real.sin (Complex.arg z') := by
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h'
      have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h'
      simp only [bandAt, cyl, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      rw [hRR] at e0 e1
      exact ⟨mul_left_cancel₀ (by linarith) e0, mul_left_cancel₀ (by linarith) e1⟩
    refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Subtype.ext hu)
    · have := hcs.1
      rwa [Complex.cos_arg (Circle.coe_ne_zero z), Complex.cos_arg (Circle.coe_ne_zero z'),
        Circle.norm_coe, Circle.norm_coe, div_one, div_one] at this
    · have := hcs.2
      rwa [Complex.sin_arg, Complex.sin_arg, Circle.norm_coe, Circle.norm_coe, div_one,
        div_one] at this
  have hsurj : Function.Surjective (param w) := by
    rintro ⟨-, θ, s, hs', rfl⟩
    refine ⟨(Circle.exp θ, ⟨s + 1 / 2, by linarith [(abs_le.1 hs').1],
      by linarith [(abs_le.1 hs').2]⟩), Subtype.ext ?_⟩
    have ha : ((Complex.arg (Circle.exp θ) : ℝ) : Real.Angle) = θ := by
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simpa using Complex.arg_cos_add_sin_mul_I_coe_angle θ
    show bandAt w _ (s + 1 / 2 - 1 / 2) = _
    rw [add_sub_cancel_right, bandAt, periodic_congr (periodic_dir hw).1 ha,
      periodic_congr (periodic_dir hw).2 ha]
    unfold cyl
    rw [periodic_congr Real.cos_periodic ha, periodic_congr Real.sin_periodic ha]
    rfl
  exact Surface.isOfType_cylinder.of_homeomorph
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hi, hsurj⟩) hc)

/-- The edge curve at `s = ± 1 / 2` and the band: for a curve of the band with velocity `u` that
starts at this curve, the determinant with the normal and the velocity of the curve has the sign
of `s`. -/
theorem det_nonneg (hw : strandPerm w = 1) (hs : |s| ≤ 1 / 2)
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : 0 ≤ fderiv ℝ edge (bandAt w θ s) u) :
    ∃ T : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun x => bandAt w x s) T θ ∧
      0 ≤ -(2 * s) * (Matrix.of ![u.ofLp, (normal w (bandAt w θ s)).ofLp, T.ofLp]).det := by
  set p := bandAt w θ s with hp
  set X := dirX w θ with hX
  set Z := dirZ w θ with hZ
  set R := 3 / 2 + s * X with hR
  have hR1 : 1 ≤ R := radius_pos hw hs
  set X' := deriv (dirX w) θ
  set Z' := deriv (dirZ w) θ
  have hdX : HasDerivAt (dirX w) X' θ :=
    ((contDiff_dir w).1.differentiable (by simp) θ).hasDerivAt
  have hdZ : HasDerivAt (dirZ w) Z' θ :=
    ((contDiff_dir w).2.differentiable (by simp) θ).hasDerivAt
  set T : EuclideanSpace ℝ (Fin 3) := !₂[s * X' * Real.cos θ + R * -Real.sin θ,
    s * X' * Real.sin θ + R * Real.cos θ, s * Z'] with hT
  have hTd : HasDerivAt (fun x => bandAt w x s) T θ := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact ((hdX.const_mul s).const_add (3 / 2)).mul (Real.hasDerivAt_cos θ)
    · exact ((hdX.const_mul s).const_add (3 / 2)).mul (Real.hasDerivAt_sin θ)
    · exact hdZ.const_mul s
  refine ⟨T, hTd, ?_⟩
  have hmem : p ∈ offAxisSet := ((mem_band_iff hw).1 ⟨θ, s, hs, rfl⟩).1
  have hL : fderiv ℝ (level w) p T = 0 := by
    have h := (((contDiffOn_level hw).1.contDiffAt
      (isOpen_offAxisSet.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        θ hTd
    exact h.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ((mem_band_iff hw).1 ⟨x, s, hs, rfl⟩).2.1))
  have hXZ : X * X' + Z * Z' = 0 := by
    have h := ((hdX.pow 2).add (hdZ.pow 2)).unique
      ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (dir_sq hw)))
    simp at h
    linarith
  set a := grad w p 0 with ha
  set b := grad w p 1 with hb
  set c := grad w p 2 with hc
  have hr : a * Real.cos θ + b * Real.sin θ = Z := by
    have h := (inner_grad p (radial θ 1 0)).trans (fderiv_level_radial hw hs 1 0)
    simpa [PiLp.inner_apply, Fin.sum_univ_three, radial, mul_comm] using h
  have hz : c = -X := by
    have h := (inner_grad p (radial θ 0 1)).trans (fderiv_level_radial hw hs 0 1)
    simpa [PiLp.inner_apply, Fin.sum_univ_three, radial] using h
  set N := -Real.sin θ * a + Real.cos θ * b with hN
  have hsc := Real.cos_sq_add_sin_sq θ
  have ha' : a = Real.cos θ * Z - Real.sin θ * N := by
    rw [hN]; linear_combination (-a) * hsc + Real.cos θ * hr
  have hb' : b = Real.sin θ * Z + Real.cos θ * N := by
    rw [hN]; linear_combination (-b) * hsc + Real.sin θ * hr
  have hLT : Z * (s * X') + N * R - X * (s * Z') = 0 := by
    rw [← inner_grad, PiLp.inner_apply, Fin.sum_univ_three] at hL
    simp [hT, ← ha, ← hb, ← hc, hz] at hL
    rw [← hr, hN]
    linear_combination hL
  have hX' : s * X' = -N * R * Z := by
    linear_combination (-(s * X')) * dir_sq hw θ + s * X * hXZ + Z * hLT
  have hZ' : s * Z' = N * R * X := by
    linear_combination (-(s * Z')) * dir_sq hw θ + s * Z * hXZ - X * hLT
  set m := X * (Real.cos θ * u 0 + Real.sin θ * u 1) + Z * u 2 with hm
  have hdet : (Matrix.of ![u.ofLp, (grad w p).ofLp, T.ofLp]).det = R * (1 + N ^ 2) * m := by
    rw [Matrix.det_fin_three, hm]
    simp [hT, ← ha, ← hb, ← hc]
    rw [ha', hb', hz, hX', hZ']
    linear_combination u 2 * Z * R * (1 + N ^ 2) * hsc
  have hsm : 0 ≤ -(2 * s) * m := by
    rw [fderiv_edge_bandAt hw hs] at hu
    linarith
  have hscal : (Matrix.of ![u.ofLp, (normal w p).ofLp, T.ofLp]).det =
      ‖grad w p‖⁻¹ * (R * (1 + N ^ 2) * m) := by
    rw [← hdet, hp, normal_bandAt hw hs, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  rw [hscal]
  calc (0 : ℝ) ≤ ‖grad w p‖⁻¹ * (R * (1 + N ^ 2)) * (-(2 * s) * m) := by positivity
    _ = _ := by ring

/-- **The annulus.**  With the component of the slot `0` run backwards, the band is an oriented
surface of genus zero of a closed braid on two strands with trivial permutation. -/
theorem exists_isOrientedSurface (hw : strandPerm w = 1)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hL : IsClosedBraidFrom w id L) :
    ∃ F ν, IsSeifertMatrix.IsOrientedSurface (L.reorient ![true, false]) F ν ∧
      Surface.IsOfType F 0 2 0 := by
  have hd : ∀ k : Fin 2, Function.minimalPeriod (strandPerm w) k = 1 := fun k =>
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by simp [Function.IsFixedPt, hw])
  have h0 : ∀ t, L 0 t = bandAt w t (1 / 2) := fun t => by
    rw [hL.2, hd, Nat.cast_one, one_mul, bandAt, id]
    congr 1
    simp only [dirX, dirZ]
    ext <;> simp <;> ring
  have h1 : ∀ t, L 1 t = bandAt w t (-1 / 2) := fun t => by
    rw [hL.2, hd, Nat.cast_one, one_mul, bandAt, id, strandPos_one hw]
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hhalf' : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_le]
  have hcar : (L.reorient ![true, false]).carrier = {x | x ∈ band w ∧ edge x = 0} := by
    rw [Knot.Link.carrier_reorient]
    ext x
    simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Fin.exists_fin_two, h0, h1,
      Set.mem_ofPred_eq]
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨⟨t, _, hhalf, rfl⟩, by rw [edge_bandAt hw hhalf]; norm_num⟩
      · exact ⟨⟨t, _, hhalf', rfl⟩, by rw [edge_bandAt hw hhalf']; norm_num⟩
    · rintro ⟨⟨θ, s, hs, rfl⟩, he⟩
      rw [edge_bandAt hw hs] at he
      rcases eq_or_eq_neg_of_sq_eq_sq s (1 / 2) (by linarith) with h | h
      · exact Or.inl ⟨θ, by rw [h]⟩
      · exact Or.inr ⟨θ, by rw [h, neg_div]⟩
  refine ⟨band w, normal w, ⟨⟨0, isOfType_band hw⟩, fun p hp => ?_, fun p hp => ?_,
    contDiff_normal hw, ?_, ?_⟩, isOfType_band hw⟩
  · rw [hcar] at hp
    exact isSurfaceAt_band hw hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · rw [hcar] at hp ⊢
    exact isSurfaceWithEdgeAt_band hw hp.1 hp.2
  · rintro - ⟨θ, s, hs, rfl⟩
    rw [normal_bandAt hw hs, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (grad_ne_zero hw ((mem_band_iff hw).1 ⟨θ, s, hs, rfl⟩).1)
  intro γ v hγ hv
  have hp' := (mem_band_iff hw).1 (hγ 0 le_rfl)
  have hdiff := fun (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiffOn ℝ ∞ f offAxisSet) =>
    (hf.contDiffAt (isOpen_offAxisSet.mem_nhds hp'.1)).differentiableAt (by simp)
  have hlev : fderiv ℝ (level w) (γ 0) v = 0 := by
    have e1 : HasDerivWithinAt (fun x => level w (γ x)) (fderiv ℝ (level w) (γ 0) v)
        (Set.Ici 0) 0 :=
      (hdiff _ (contDiffOn_level hw).1).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hv
    have e2 : HasDerivWithinAt (fun x => level w (γ x)) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun x hx => ((mem_band_iff hw).1 (hγ x hx)).2.1) hp'.2.1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ e1 e2
  have hedge : edge (γ 0) = 0 → 0 ≤ fderiv ℝ edge (γ 0) v := by
    intro he
    have e1 : HasDerivWithinAt (fun x => edge (γ x)) (fderiv ℝ edge (γ 0) v) (Set.Ici 0) 0 :=
      (hdiff _ (contDiffOn_level hw).2).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hv
    have e2 := nonpos_of_hasDerivWithinAt_Ici (g := fun x => -edge (γ x)) e1.neg
      (fun x hx => by
        show -edge (γ x) ≤ -edge (γ 0)
        linarith [((mem_band_iff hw).1 (hγ x hx)).2.2])
    linarith
  refine ⟨?_, fun i t ht => ?_⟩
  · show inner ℝ ((Real.smoothTransition _ / ‖grad w (γ 0)‖) • grad w (γ 0)) v = 0
    rw [inner_smul_left, inner_grad, hlev, mul_zero]
  rw [ht] at hedge ⊢
  fin_cases i
  · have hc : ∀ x, (L.reorient ![true, false]) 0 x = bandAt w (-x) (1 / 2) := fun x => h0 (-x)
    have he : edge (bandAt w (-t) (1 / 2)) = 0 := by rw [edge_bandAt hw hhalf]; norm_num
    have hv' := hedge
    simp only [Fin.zero_eta, Fin.isValue] at hv' ⊢
    rw [hc] at hv' ⊢
    obtain ⟨T, hT, hdet⟩ := det_nonneg hw hhalf (hv' he)
    have hdT : deriv ((L.reorient ![true, false]) 0) t = -T := by
      rw [show ⇑(L.reorient ![true, false]) 0 = fun x => bandAt w (-x) (1 / 2) from funext hc]
      have h : HasDerivAt (fun x => bandAt w (-x) (1 / 2)) ((-1 : ℝ) • T) t :=
        HasDerivAt.scomp (h := fun x : ℝ => -x) t hT (hasDerivAt_neg t)
      simpa using h.deriv
    rw [hdT, Matrix.det_fin_three]
    rw [Matrix.det_fin_three] at hdet
    simp at hdet ⊢
    linarith
  · have hc : ∀ x, (L.reorient ![true, false]) 1 x = bandAt w x (-1 / 2) := fun x => h1 x
    have he : edge (bandAt w t (-1 / 2)) = 0 := by rw [edge_bandAt hw hhalf']; norm_num
    have hv' := hedge
    simp only [Fin.mk_one, Fin.isValue] at hv' ⊢
    rw [hc] at hv' ⊢
    obtain ⟨T, hT, hdet⟩ := det_nonneg hw hhalf' (hv' he)
    rw [show ⇑(L.reorient ![true, false]) 1 = fun x => bandAt w x (-1 / 2) from funext hc,
      hT.deriv]
    linarith

end TwoStrandBand

end Braid

end
