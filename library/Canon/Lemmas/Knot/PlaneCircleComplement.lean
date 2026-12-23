/-
The complement of the plane circle in three-space has commutative fundamental groups.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.Knot.StandardCurves

/-!
# The complement of the plane circle

The unit circle of the plane `z = 0` in `ℝ³ = EuclideanSpace ℝ (Fin 3)` is the image of the curve
`Knot.unknotCurve`.  This file proves that the fundamental group of its complement in `ℝ³` is
commutative at every base point, which is the property that tells the trivial knot from the
trefoil.

The complement is the union of two open sets.  The first, the part off the `z`-axis, carries the
coordinates `(x + i y, log ρ + i z)` in `ℂˣ × ℂˣ` (`ρ` the distance to the axis), in which the
circle is the locus where the second coordinate vanishes; multiplication of coordinates gives a
Mal'cev operation, so its loops commute by the Eckmann-Hilton argument.  The second, the open
solid cylinder `ρ < 1`, is convex.  Their intersection is path-connected, so the generation half
of the Seifert-van Kampen theorem applies.

## Main results

* `Knot.range_unknotCurve`: the image of `Knot.unknotCurve` is `Knot.planeCircle`.
* `Knot.mul_comm_fundamentalGroup_compl_planeCircle`: the fundamental group of the complement of
  the plane circle is commutative at every base point.
* `Knot.mul_comm_fundamentalGroup_compl_range_unknotCurve`: the same for the complement of the
  image of `Knot.unknotCurve`.
-/

open Set

noncomputable section

namespace Knot

/-- The unit circle of the plane `z = 0` in `ℝ³`, as a set of points. -/
def planeCircle : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0}

/-- The image of the curve `t ↦ (cos t, sin t, 0)` is the unit circle of the plane `z = 0`. -/
theorem range_unknotCurve : Set.range unknotCurve = planeCircle := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    change Real.cos t ^ 2 + Real.sin t ^ 2 = 1
    exact Real.cos_sq_add_sin_sq t
  · rintro ⟨h1, h2⟩
    have h1' : (⟨p 0, p 1⟩ : ℂ).re ^ 2 + (⟨p 0, p 1⟩ : ℂ).im ^ 2 = 1 := h1
    have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, h1',
        Real.sqrt_one]
    refine ⟨Complex.arg ⟨p 0, p 1⟩, ?_⟩
    ext i
    fin_cases i
    · change Real.cos (Complex.arg ⟨p 0, p 1⟩) = p 0
      rw [Complex.cos_arg (by intro h; rw [h] at hn; simp at hn), hn, div_one]
    · change Real.sin (Complex.arg ⟨p 0, p 1⟩) = p 1
      rw [Complex.sin_arg, hn, div_one]
    · exact h2.symm

/-! ### Coordinates off the axis -/

/-- Coordinates on the part of `ℝ³` off the `z`-axis: the point `(x, y, z)` at distance `ρ` from
the axis is sent to the pair of complex numbers `x + i y` and `log ρ + i z`. -/
def offAxisChart (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  (⟨p 0, p 1⟩, ⟨Real.log (p 0 ^ 2 + p 1 ^ 2) / 2, p 2⟩)

/-- The point of `ℝ³` with direction `u / |u|` around the `z`-axis, at distance `exp (re v)` from
the axis and at height `im v`. -/
def offAxisPoint (u v : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp v.re * (u.re / ‖u‖), Real.exp v.re * (u.im / ‖u‖), v.im]

theorem offAxisPoint_apply_zero (u v : ℂ) :
    offAxisPoint u v 0 = Real.exp v.re * (u.re / ‖u‖) := rfl

theorem offAxisPoint_apply_one (u v : ℂ) :
    offAxisPoint u v 1 = Real.exp v.re * (u.im / ‖u‖) := rfl

theorem offAxisPoint_apply_two (u v : ℂ) : offAxisPoint u v 2 = v.im := rfl

/-- The squared distance of `offAxisPoint u v` to the axis. -/
theorem offAxisPoint_sq_add_sq {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    offAxisPoint u v 0 ^ 2 + offAxisPoint u v 1 ^ 2 = Real.exp v.re ^ 2 := by
  rw [offAxisPoint_apply_zero, offAxisPoint_apply_one]
  have h1 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have h2 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  field_simp
  rw [← h2]

/-- The point `offAxisPoint u v` lies off the axis. -/
theorem offAxisPoint_sq_add_sq_pos {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    0 < offAxisPoint u v 0 ^ 2 + offAxisPoint u v 1 ^ 2 := by
  rw [offAxisPoint_sq_add_sq hu]
  positivity

/-- The point `offAxisPoint u v` lies on the plane circle only if `v = 0`. -/
theorem offAxisPoint_notMem_planeCircle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    offAxisPoint u v ∉ planeCircle := by
  rintro ⟨h1, h2⟩
  rw [offAxisPoint_sq_add_sq hu] at h1
  rw [offAxisPoint_apply_two] at h2
  apply hv
  have h3 : Real.exp v.re = 1 := by
    have := Real.exp_pos v.re
    nlinarith
  have h4 : v.re = 0 := by
    rwa [Real.exp_eq_one_iff] at h3
  exact Complex.ext h4 h2

/-- Off the axis the first coordinate does not vanish. -/
theorem offAxisChart_fst_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    (offAxisChart p).1 ≠ 0 := by
  intro h
  have h0 : p 0 = 0 := congrArg Complex.re h
  have h1 : p 1 = 0 := congrArg Complex.im h
  rw [h0, h1] at hp
  simp at hp

/-- Off the axis and off the plane circle the second coordinate does not vanish. -/
theorem offAxisChart_snd_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    (hp' : p ∉ planeCircle) : (offAxisChart p).2 ≠ 0 := by
  intro h
  have h0 : Real.log (p 0 ^ 2 + p 1 ^ 2) / 2 = 0 := congrArg Complex.re h
  have h1 : p 2 = 0 := congrArg Complex.im h
  apply hp'
  refine ⟨?_, h1⟩
  have h2 : Real.log (p 0 ^ 2 + p 1 ^ 2) = 0 := by linarith
  exact Real.eq_one_of_pos_of_log_eq_zero hp h2

/-- The coordinates determine the point. -/
theorem offAxisPoint_offAxisChart {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    offAxisPoint (offAxisChart p).1 (offAxisChart p).2 = p := by
  have hn : ‖(offAxisChart p).1‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp [offAxisChart, sq]
  have he : Real.exp (offAxisChart p).2.re = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    have h1 : Real.exp (Real.log (p 0 ^ 2 + p 1 ^ 2) / 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (Real.log (p 0 ^ 2 + p 1 ^ 2) / 2) =
          Real.log (p 0 ^ 2 + p 1 ^ 2) := by
        push_cast; ring
      rw [this, Real.exp_log hp]
    change Real.exp (Real.log (p 0 ^ 2 + p 1 ^ 2) / 2) = _
    rw [← Real.sqrt_sq (Real.exp_pos (Real.log (p 0 ^ 2 + p 1 ^ 2) / 2)).le, h1]
  have hs : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  ext i
  fin_cases i
  · change offAxisPoint _ _ 0 = p 0
    rw [offAxisPoint_apply_zero, hn, he]
    change Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) = p 0
    field_simp
  · change offAxisPoint _ _ 1 = p 1
    rw [offAxisPoint_apply_one, hn, he]
    change Real.sqrt (p 0 ^ 2 + p 1 ^ 2) * (p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) = p 1
    field_simp
  · rfl

/-- A complex number depends continuously on its real and imaginary parts. -/
theorem continuous_complex_mk {T : Type*} [TopologicalSpace T] {a b : T → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun t => (⟨a t, b t⟩ : ℂ) := by
  have : (fun t => (⟨a t, b t⟩ : ℂ)) = fun t => (a t : ℂ) + (b t : ℂ) * Complex.I := by
    funext t
    exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

/-- The coordinates depend continuously on a point that stays off the axis. -/
theorem continuous_offAxisChart_comp {T : Type*} [TopologicalSpace T]
    {f : T → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (h : ∀ t, 0 < f t 0 ^ 2 + f t 1 ^ 2) : Continuous fun t => offAxisChart (f t) := by
  have h0 : Continuous fun t => f t 0 := by fun_prop
  have h1 : Continuous fun t => f t 1 := by fun_prop
  have h2 : Continuous fun t => f t 2 := by fun_prop
  have hN : Continuous fun t => f t 0 ^ 2 + f t 1 ^ 2 := by fun_prop
  have hl : Continuous fun t => Real.log (f t 0 ^ 2 + f t 1 ^ 2) / 2 :=
    (hN.log fun t => (h t).ne').div_const 2
  exact (continuous_complex_mk h0 h1).prodMk (continuous_complex_mk hl h2)

/-- The point depends continuously on its coordinates, as long as the first does not vanish. -/
theorem continuous_offAxisPoint_comp {T : Type*} [TopologicalSpace T] {u v : T → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ t, u t ≠ 0) :
    Continuous fun t => offAxisPoint (u t) (v t) := by
  have hn : ∀ t, ‖u t‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (h t)
  have hre : Continuous fun t => (u t).re := Complex.continuous_re.comp hu
  have him : Continuous fun t => (u t).im := Complex.continuous_im.comp hu
  have hvre : Continuous fun t => (v t).re := Complex.continuous_re.comp hv
  have hvim : Continuous fun t => (v t).im := Complex.continuous_im.comp hv
  have hnorm : Continuous fun t => ‖u t‖ := hu.norm
  have he : Continuous fun t => Real.exp (v t).re := Real.continuous_exp.comp hvre
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact he.mul (hre.div hnorm hn)
  · exact he.mul (him.div hnorm hn)
  · exact hvim

/-- The point is a continuous function of its coordinates on the set where the first coordinate
does not vanish. -/
theorem continuousOn_offAxisPoint (s : Set ℂ) :
    ContinuousOn (fun uv : ℂ × ℂ => offAxisPoint uv.1 uv.2) (({0}ᶜ : Set ℂ) ×ˢ s) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_offAxisPoint_comp (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val) (fun t => t.2.1)

/-! ### The two open pieces of the complement -/

/-- The part of the complement of the plane circle that lies off the `z`-axis. -/
def offAxis : Set ↥planeCircleᶜ :=
  {p | 0 < (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2}

/-- The part of the complement of the plane circle that lies inside the open solid cylinder of
radius `1` around the `z`-axis. -/
def inCylinder : Set ↥planeCircleᶜ :=
  {p | (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 < 1}

theorem continuous_sq_add_sq_val :
    Continuous fun p : ↥planeCircleᶜ =>
      (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
  fun_prop

theorem isOpen_offAxis : IsOpen offAxis :=
  isOpen_lt continuous_const continuous_sq_add_sq_val

theorem isOpen_inCylinder : IsOpen inCylinder :=
  isOpen_lt continuous_sq_add_sq_val continuous_const

theorem offAxis_union_inCylinder : offAxis ∪ inCylinder = univ := by
  ext p
  simp only [mem_union, mem_univ, iff_true]
  by_cases h : 0 < (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2
  · exact Or.inl h
  · right
    change (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 < 1
    linarith

/-- The part off the axis is the image of `ℂˣ × ℂˣ` under the coordinates. -/
theorem image_val_offAxis :
    (Subtype.val '' offAxis : Set (EuclideanSpace ℝ (Fin 3))) =
      (fun uv : ℂ × ℂ => offAxisPoint uv.1 uv.2) '' (({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨offAxisChart q.1, ⟨offAxisChart_fst_ne_zero hq, offAxisChart_snd_ne_zero hq q.2⟩,
      offAxisPoint_offAxisChart hq⟩
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨⟨offAxisPoint u v, offAxisPoint_notMem_planeCircle hu hv⟩,
      offAxisPoint_sq_add_sq_pos hu v, rfl⟩

theorem isPathConnected_compl_zero : IsPathConnected ({0}ᶜ : Set ℂ) :=
  isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0

/-- The part of the complement off the axis is path-connected. -/
theorem isPathConnected_offAxis : IsPathConnected offAxis := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_val_offAxis]
  exact (isPathConnected_compl_zero.prod isPathConnected_compl_zero).image'
    (continuousOn_offAxisPoint _)

/-- The part inside the cylinder but off the axis is the image of `ℂˣ` times the left half-plane
under the coordinates. -/
theorem image_val_offAxis_inter_inCylinder :
    (Subtype.val '' (offAxis ∩ inCylinder) : Set (EuclideanSpace ℝ (Fin 3))) =
      (fun uv : ℂ × ℂ => offAxisPoint uv.1 uv.2) '' (({0}ᶜ : Set ℂ) ×ˢ {v : ℂ | v.re < 0}) := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
    refine ⟨offAxisChart q.1, ⟨offAxisChart_fst_ne_zero hq, ?_⟩, offAxisPoint_offAxisChart hq⟩
    change Real.log ((q : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) / 2
      < 0
    have := Real.log_neg hq hq'
    linarith
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv' : v.re < 0 := hv
    have hlt : offAxisPoint u v 0 ^ 2 + offAxisPoint u v 1 ^ 2 < 1 := by
      rw [offAxisPoint_sq_add_sq hu]
      have h1 : Real.exp v.re < 1 := by
        have := Real.exp_lt_exp.2 hv'
        rwa [Real.exp_zero] at this
      have h2 := Real.exp_pos v.re
      nlinarith
    have hmem : offAxisPoint u v ∉ planeCircle := fun h => by
      have := h.1
      exact hlt.not_ge this.ge
    exact ⟨⟨offAxisPoint u v, hmem⟩, ⟨offAxisPoint_sq_add_sq_pos hu v, hlt⟩, rfl⟩

/-- The part of the complement inside the cylinder and off the axis is path-connected. -/
theorem isPathConnected_offAxis_inter_inCylinder : IsPathConnected (offAxis ∩ inCylinder) := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, image_val_offAxis_inter_inCylinder]
  have hconv : Convex ℝ {v : ℂ | v.re < 0} := by
    intro x hx y hy a b ha hb hab
    have hx' : x.re < 0 := hx
    have hy' : y.re < 0 := hy
    change (a • x + b • y).re < 0
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1]; linarith
    · nlinarith
  have hne : {v : ℂ | v.re < 0}.Nonempty := ⟨-1, by simp⟩
  exact (isPathConnected_compl_zero.prod (hconv.isPathConnected hne)).image'
    (continuousOn_offAxisPoint _)

theorem image_val_inCylinder :
    (Subtype.val '' inCylinder : Set (EuclideanSpace ℝ (Fin 3))) =
      {p | p 0 ^ 2 + p 1 ^ 2 < 1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    have hp' : p 0 ^ 2 + p 1 ^ 2 < 1 := hp
    have hmem : p ∉ planeCircle := fun h => by
      have := h.1
      exact hp'.not_ge this.ge
    exact ⟨⟨p, hmem⟩, hp, rfl⟩

/-- The open solid cylinder of radius `1` around the `z`-axis is convex. -/
theorem convex_cylinder : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 < 1} := by
  intro x hx y hy a b ha hb hab
  have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
  have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
  change (a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2 < 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := eq_sub_iff_add_eq'.2 hab
  subst hb'
  have h0 : (a * x 0 + (1 - a) * y 0) ^ 2 ≤ a * x 0 ^ 2 + (1 - a) * y 0 ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have h1 : (a * x 1 + (1 - a) * y 1) ^ 2 ≤ a * x 1 ^ 2 + (1 - a) * y 1 ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simpa using hy'
  · nlinarith

/-- The part of the complement inside the cylinder is simply connected. -/
theorem isSimplyConnected_inCylinder : IsSimplyConnected inCylinder := by
  rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, image_val_inCylinder]
  have hne : {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 < 1}.Nonempty := ⟨0, by simp⟩
  have := convex_cylinder.contractibleSpace hne
  change SimplyConnectedSpace ↥{p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 < 1}
  infer_instance

/-! ### The Mal'cev operation off the axis -/

/-- The operation `p q⁻¹ r` read in the coordinates `offAxisChart`. -/
def offAxisMalcev (p q r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  offAxisPoint ((offAxisChart p).1 * (offAxisChart r).1 / (offAxisChart q).1)
    ((offAxisChart p).2 * (offAxisChart r).2 / (offAxisChart q).2)

theorem offAxisMalcev_sq_add_sq_pos {p q r : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < p 0 ^ 2 + p 1 ^ 2) (hq : 0 < q 0 ^ 2 + q 1 ^ 2) (hr : 0 < r 0 ^ 2 + r 1 ^ 2) :
    0 < offAxisMalcev p q r 0 ^ 2 + offAxisMalcev p q r 1 ^ 2 :=
  offAxisPoint_sq_add_sq_pos (div_ne_zero (mul_ne_zero (offAxisChart_fst_ne_zero hp)
    (offAxisChart_fst_ne_zero hr)) (offAxisChart_fst_ne_zero hq)) _

theorem offAxisMalcev_notMem_planeCircle {p q r : EuclideanSpace ℝ (Fin 3)}
    (hp : 0 < p 0 ^ 2 + p 1 ^ 2) (hq : 0 < q 0 ^ 2 + q 1 ^ 2) (hr : 0 < r 0 ^ 2 + r 1 ^ 2)
    (hp' : p ∉ planeCircle) (hq' : q ∉ planeCircle) (hr' : r ∉ planeCircle) :
    offAxisMalcev p q r ∉ planeCircle :=
  offAxisPoint_notMem_planeCircle
    (div_ne_zero (mul_ne_zero (offAxisChart_fst_ne_zero hp) (offAxisChart_fst_ne_zero hr))
      (offAxisChart_fst_ne_zero hq))
    (div_ne_zero (mul_ne_zero (offAxisChart_snd_ne_zero hp hp') (offAxisChart_snd_ne_zero hr hr'))
      (offAxisChart_snd_ne_zero hq hq'))

theorem offAxisMalcev_right {p q : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2)
    (hq : 0 < q 0 ^ 2 + q 1 ^ 2) (hq' : q ∉ planeCircle) : offAxisMalcev p q q = p := by
  unfold offAxisMalcev
  rw [mul_div_assoc, div_self (offAxisChart_fst_ne_zero hq), mul_one, mul_div_assoc,
    div_self (offAxisChart_snd_ne_zero hq hq'), mul_one]
  exact offAxisPoint_offAxisChart hp

theorem offAxisMalcev_left {q r : EuclideanSpace ℝ (Fin 3)} (hq : 0 < q 0 ^ 2 + q 1 ^ 2)
    (hr : 0 < r 0 ^ 2 + r 1 ^ 2) (hq' : q ∉ planeCircle) : offAxisMalcev q q r = r := by
  unfold offAxisMalcev
  rw [mul_comm, mul_div_assoc, div_self (offAxisChart_fst_ne_zero hq), mul_one,
    mul_comm (offAxisChart q).2, mul_div_assoc, div_self (offAxisChart_snd_ne_zero hq hq'),
    mul_one]
  exact offAxisPoint_offAxisChart hr

/-- The fundamental group of the part of the complement off the axis is commutative at every
base point. -/
theorem mul_comm_fundamentalGroup_offAxis (u : offAxis) (p q : FundamentalGroup offAxis u) :
    p * q = q * p := by
  let m : offAxis → offAxis → offAxis → offAxis := fun p q r =>
    ⟨⟨offAxisMalcev p.1.1 q.1.1 r.1.1,
      offAxisMalcev_notMem_planeCircle p.2 q.2 r.2 p.1.2 q.1.2 r.1.2⟩,
      offAxisMalcev_sq_add_sq_pos p.2 q.2 r.2⟩
  have hval : Continuous fun t : offAxis => (t.1.1 : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hchart : ∀ f : offAxis × offAxis × offAxis → offAxis, Continuous f →
      Continuous fun t => offAxisChart (f t).1.1 := fun f hf =>
    continuous_offAxisChart_comp (hval.comp hf) (fun t => (f t).2)
  have h1 := hchart (fun t => t.1) continuous_fst
  have h2 := hchart (fun t => t.2.1) (continuous_fst.comp continuous_snd)
  have h3 := hchart (fun t => t.2.2) (continuous_snd.comp continuous_snd)
  have hm : Continuous fun t : offAxis × offAxis × offAxis => m t.1 t.2.1 t.2.2 := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_offAxisPoint_comp
      ((h1.fst.mul h3.fst).div h2.fst fun t => offAxisChart_fst_ne_zero t.2.1.2)
      ((h1.snd.mul h3.snd).div h2.snd fun t => offAxisChart_snd_ne_zero t.2.1.2 t.2.1.1.2)
      (fun t => div_ne_zero (mul_ne_zero (offAxisChart_fst_ne_zero t.1.2)
        (offAxisChart_fst_ne_zero t.2.2.2)) (offAxisChart_fst_ne_zero t.2.1.2))
  exact FundamentalGroup.mul_comm_of_malcev m hm
    (fun x y => Subtype.ext (Subtype.ext (offAxisMalcev_right x.2 y.2 y.1.2)))
    (fun y z => Subtype.ext (Subtype.ext (offAxisMalcev_left y.2 z.2 y.1.2))) u p q

/-! ### The complement of the plane circle -/

/-- The fundamental group of the complement of the plane circle in `ℝ³` is commutative at every
base point. -/
theorem mul_comm_fundamentalGroup_compl_planeCircle (x : ↥planeCircleᶜ)
    (p q : FundamentalGroup ↥planeCircleᶜ x) : p * q = q * p :=
  FundamentalGroup.mul_comm_of_isOpen_union isOpen_offAxis isOpen_inCylinder
    offAxis_union_inCylinder isPathConnected_offAxis isSimplyConnected_inCylinder
    isPathConnected_offAxis_inter_inCylinder mul_comm_fundamentalGroup_offAxis x p q

/-- The fundamental group of the complement in `ℝ³` of the image of the curve
`t ↦ (cos t, sin t, 0)` is commutative at every base point. -/
theorem mul_comm_fundamentalGroup_compl_range_unknotCurve (x : ↥(Set.range unknotCurve)ᶜ)
    (p q : FundamentalGroup ↥(Set.range unknotCurve)ᶜ x) : p * q = q * p := by
  revert x
  rw [range_unknotCurve]
  exact mul_comm_fundamentalGroup_compl_planeCircle

end Knot
