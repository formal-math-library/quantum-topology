/-
The fibre of the Heisenberg nilmanifold over the centre of the base torus: a knot in a closed
3-manifold with a tube whose longitude is not trivial.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Topology.ProperlyDiscontinuous

/-!
# A fibre of the Heisenberg nilmanifold and its peripheral elements

The Heisenberg nilmanifold `N = ℝ³ / H(ℤ)` is a circle bundle over the torus with Euler number
one.  Its fibre `K` over the centre `(1 / 2, 1 / 2)` of the base torus is a knot in a closed
3-manifold.  The complement of `K` is the product of a punctured torus and a circle, so the group
of `K` is the product of a free group of rank two and an infinite cyclic group, and the parallel
and the meridian of a tube around `K` can be compared by hand.  For the tube
`HeisenbergNilmanifold.fibreTube`, whose discs are the round discs of radius `1 / 4` in the base,
this file proves:

* `HeisenbergNilmanifold.isTube_fibreTube`: it is a tube of `K`;
* `HeisenbergNilmanifold.abelianization_parallel_mul_meridian`: the parallel times the meridian
  is trivial in the abelianised group of `K`, because it is conjugate to the loop over the circle
  through the corners of the unit square, which is the commutator of the loops over two sides of
  the square;
* `HeisenbergNilmanifold.abelianization_parallel_mul_meridian_zpow_eq_one_iff`: the product
  `parallel * meridian ^ m` is trivial in the abelianised group only for `m = 1`, because a map
  of the complement of `K` to the circle winds once along the fibres;
* `HeisenbergNilmanifold.parallel_mul_meridian_ne_one`, `HeisenbergNilmanifold.meridian_ne_one`:
  neither `parallel * meridian` nor the meridian is the unit of the group of `K`; the first
  because the meridian dies in the fundamental group of `N` and the parallel does not.

So the longitude of this tube is `parallel * meridian`, an element of the group of `K` different
from the unit and from the parallel.

The map to the circle is `[x, y, z] ↦ e^{2πiz} conj (T (x, y))`, normalised, where `T` is the
section `HeisenbergNilmanifold.sectionFun` of the line bundle of Euler number one over the torus
that vanishes only at the centre.
-/

open Topology unitInterval

namespace FundamentalGroup

/-- The class in the abelianised fundamental group of a concatenation of loops. -/
theorem abelianization_of_trans {X : Type*} [TopologicalSpace X] {x : X} (γ γ' : Path x x) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (γ.trans γ'))) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ)) *
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ')) := by
  have e : fromPath (Path.Homotopic.Quotient.mk (γ.trans γ')) =
      fromPath (Path.Homotopic.Quotient.mk γ') *
        fromPath (Path.Homotopic.Quotient.mk γ) := rfl
  rw [e, map_mul, mul_comm]

/-- The class in the abelianised fundamental group of a reversed loop. -/
theorem abelianization_of_symm {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ.symm)) =
      (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ := by
  have e : fromPath (Path.Homotopic.Quotient.mk γ.symm) =
      (fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := rfl
  rw [e, map_inv]

end FundamentalGroup

namespace HeisenbergNilmanifold

open HeisenbergInt Real

/-- The fibre of the Heisenberg nilmanifold over the centre of the base torus: the circle covered
by the vertical line through `(1 / 2, 1 / 2, 0)`. -/
def fibre : Set HeisenbergNilmanifold := proj '' {v | v.1 = 1 / 2 ∧ v.2.1 = 1 / 2}

/-- A point of `ℝ³` lies over the fibre exactly when its first two coordinates are half-integers
(integers plus one half). -/
theorem proj_mem_fibre_iff {v : ℝ × ℝ × ℝ} :
    proj v ∈ fibre ↔ ∃ a b : ℤ, v.1 = 1 / 2 + a ∧ v.2.1 = 1 / 2 + b := by
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, hwv⟩
    obtain ⟨g, hg⟩ := proj_eq_proj_iff.1 hwv
    rw [smul_def] at hg
    have h1 : v.1 + g.a = w.1 := congrArg Prod.fst hg
    have h2 : v.2.1 + g.b = w.2.1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hg
    refine ⟨-g.a, -g.b, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨(⟨-a, -b, 0⟩ : HeisenbergInt) • v, ⟨?_, ?_⟩, proj_smul _ _⟩
    · simp [smul_def, ha]
    · simp [smul_def, hb]

/-- A point of `ℝ³` whose first two coordinates are at a distance from `(1 / 2, 1 / 2)` that is
positive and less than one does not lie over the fibre. -/
theorem proj_notMem_fibre_of_sq_add_sq_lt {v : ℝ × ℝ × ℝ}
    (h0 : 0 < (v.1 - 1 / 2) ^ 2 + (v.2.1 - 1 / 2) ^ 2)
    (h1 : (v.1 - 1 / 2) ^ 2 + (v.2.1 - 1 / 2) ^ 2 < 1) : proj v ∉ fibre := by
  rw [proj_mem_fibre_iff]
  rintro ⟨a, b, ha, hb⟩
  rw [ha, hb] at h0 h1
  have e : ((1 : ℝ) / 2 + a - 1 / 2) ^ 2 + (1 / 2 + b - 1 / 2) ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [e] at h0 h1
  have h0' : (0 : ℤ) < a ^ 2 + b ^ 2 := by exact_mod_cast h0
  have h1' : a ^ 2 + b ^ 2 < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- The integral Heisenberg group acts on `ℝ³` by homeomorphisms. -/
instance instContinuousConstSMul : ContinuousConstSMul HeisenbergInt (ℝ × ℝ × ℝ) :=
  ⟨isQuotientCoveringMap_proj.continuous_const_smul⟩

/-- The action of the integral Heisenberg group on `ℝ³` is properly discontinuous. -/
instance instProperlyDiscontinuousSMul : ProperlyDiscontinuousSMul HeisenbergInt (ℝ × ℝ × ℝ) := by
  refine properlyDiscontinuousSMul_of_finite_closedBall fun c r => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * r + 2 * r * (|c.2.1| + r))
  refine (((Set.finite_Icc (-(m : ℤ)) m).prod ((Set.finite_Icc (-(m : ℤ)) m).prod
    (Set.finite_Icc (-(m : ℤ)) m))).image
      (fun t : ℤ × ℤ × ℤ => (⟨t.1, t.2.1, t.2.2⟩ : HeisenbergInt))).subset ?_
  rintro g ⟨_, ⟨v, hv, rfl⟩, hgv⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff] at hv hgv
  simp only [smul_def, Real.dist_eq] at hv hgv
  obtain ⟨hv1, hv2, hv3⟩ := hv
  obtain ⟨hg1, hg2, hg3⟩ := hgv
  rw [abs_le] at hv1 hv2 hv3 hg1 hg2 hg3
  have hr : 0 ≤ r := by linarith
  have hy : |v.2.1| ≤ |c.2.1| + r := by
    rw [abs_le]
    have := neg_abs_le c.2.1
    have := le_abs_self c.2.1
    constructor <;> linarith
  have ha : |(g.a : ℝ)| ≤ 2 * r := by
    rw [abs_le]
    constructor <;> linarith
  have hb : |(g.b : ℝ)| ≤ 2 * r := by
    rw [abs_le]
    constructor <;> linarith
  have hay : |(g.a : ℝ) * v.2.1| ≤ 2 * r * (|c.2.1| + r) := by
    rw [abs_mul]
    exact mul_le_mul ha hy (abs_nonneg _) (by linarith)
  have hc : |(g.c : ℝ)| ≤ 2 * r + 2 * r * (|c.2.1| + r) := by
    rw [abs_le] at hay ⊢
    constructor <;> linarith
  have hpos : 0 ≤ 2 * r * (|c.2.1| + r) := by positivity
  have key : ∀ n : ℤ, |(n : ℝ)| ≤ 2 * r + 2 * r * (|c.2.1| + r) → n ∈ Set.Icc (-(m : ℤ)) m := by
    intro n hn
    have h := abs_le.1 (hn.trans hm)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact ⟨(g.a, g.b, g.c), ⟨key _ (by linarith), key _ (by linarith), key _ hc⟩, rfl⟩

/-- The Heisenberg nilmanifold is a Hausdorff space. -/
instance instT2Space : T2Space HeisenbergNilmanifold :=
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-! ### A section of the line bundle -/

/-- The function `T (x, y) = e^{2πi⌊x⌋y} ((1 - {x}) + {x} e^{2πiy})` of the plane: it is
continuous, it satisfies `T (x + 1, y) = e^{2πiy} T (x, y)` and `T (x, y + 1) = T (x, y)`, and
it vanishes only at the points with half-integer coordinates. -/
noncomputable def sectionFun (x y : ℝ) : ℂ :=
  (Circle.exp (2 * π * (⌊x⌋ * y)) : ℂ) *
    (((1 - Int.fract x : ℝ) : ℂ) + ((Int.fract x : ℝ) : ℂ) * (Circle.exp (2 * π * y) : ℂ))

/-- The function `T` satisfies `T (x + k, y) = e^{2πiky} T (x, y)` for every integer `k`. -/
theorem sectionFun_add_intCast_left (x y : ℝ) (k : ℤ) :
    sectionFun (x + k) y = (Circle.exp (2 * π * (k * y)) : ℂ) * sectionFun x y := by
  unfold sectionFun
  rw [Int.floor_add_intCast, Int.fract_add_intCast]
  have e : 2 * π * (((⌊x⌋ + k : ℤ) : ℝ) * y) = 2 * π * (k * y) + 2 * π * (⌊x⌋ * y) := by
    push_cast
    ring
  rw [e, Circle.exp_add, Circle.coe_mul]
  ring

/-- The function `T` is invariant under integer translations of the second variable. -/
theorem sectionFun_add_intCast_right (x y : ℝ) (k : ℤ) :
    sectionFun x (y + k) = sectionFun x y := by
  unfold sectionFun
  have h1 : Circle.exp (2 * π * (⌊x⌋ * (y + k))) = Circle.exp (2 * π * (⌊x⌋ * y)) := by
    have e : 2 * π * (⌊x⌋ * (y + k)) = 2 * π * (⌊x⌋ * y) + 2 * π * ((⌊x⌋ * k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  have h2 : Circle.exp (2 * π * (y + k)) = Circle.exp (2 * π * y) := by
    rw [mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  rw [h1, h2]

/-- The function `T` vanishes only at the points with half-integer coordinates. -/
theorem exists_int_of_sectionFun_eq_zero {x y : ℝ} (h : sectionFun x y = 0) :
    ∃ a b : ℤ, x = 1 / 2 + a ∧ y = 1 / 2 + b := by
  unfold sectionFun at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (Circle.coe_ne_zero _)
  · have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    have h' : ((Int.fract x : ℝ) : ℂ) * (Circle.exp (2 * π * y) : ℂ) =
        -((1 - Int.fract x : ℝ) : ℂ) := by
      linear_combination h
    have hn := congrArg norm h'
    rw [norm_mul, Circle.norm_coe, mul_one, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hf0, Real.norm_of_nonneg (by linarith)] at hn
    have hf2 : Int.fract x = 1 / 2 := by linarith
    rw [hf2] at h'
    have hE : (Circle.exp (2 * π * y) : ℂ) = -1 := by
      have e1 : (((1 : ℝ) / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
      have e2 : (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
      rw [e1, e2] at h'
      linear_combination 2 * h'
    have hE' : Circle.exp (2 * π * y) = Circle.exp π := by
      apply Circle.ext
      rw [hE, Circle.coe_exp, Complex.exp_pi_mul_I]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hE'
    refine ⟨⌊x⌋, m, ?_, ?_⟩
    · have := Int.floor_add_fract x
      rw [hf2] at this
      linarith
    · have hpi := Real.pi_pos
      have e : 2 * π * y = 2 * π * (1 / 2 + m) := by
        rw [hm]
        ring
      exact mul_left_cancel₀ (by positivity) e

/-- The function `T` is continuous on the plane. -/
theorem continuous_sectionFun : Continuous fun q : ℝ × ℝ => sectionFun q.1 q.2 := by
  have hlf : LocallyFinite fun n : ℤ => {q : ℝ × ℝ | (n : ℝ) ≤ q.1 ∧ q.1 ≤ n + 1} := by
    intro q
    refine ⟨{q' | |q'.1 - q.1| < 1}, ?_, ?_⟩
    · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    · refine (Set.finite_Icc (⌊q.1⌋ - 2) (⌊q.1⌋ + 2)).subset ?_
      rintro n ⟨q', ⟨h1, h2⟩, h3⟩
      have h3 : |q'.1 - q.1| < 1 := h3
      rw [abs_lt] at h3
      have hf := Int.floor_le q.1
      have hf' := Int.lt_floor_add_one q.1
      constructor
      · have : ((⌊q.1⌋ - 2 : ℤ) : ℝ) < n := by
          push_cast
          linarith
        exact (Int.cast_lt.1 this).le
      · have : (n : ℝ) < ((⌊q.1⌋ + 2 : ℤ) : ℝ) := by
          push_cast
          linarith
        exact (Int.cast_lt.1 this).le
  refine hlf.continuous ?_ (fun n => ?_) (fun n => ?_)
  · exact Set.eq_univ_of_forall fun q =>
      Set.mem_iUnion.2 ⟨⌊q.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)
  · have hg : Continuous fun q : ℝ × ℝ => (Circle.exp (2 * π * (n * q.2)) : ℂ) *
        (((1 - (q.1 - n) : ℝ) : ℂ) + ((q.1 - n : ℝ) : ℂ) * (Circle.exp (2 * π * q.2) : ℂ)) := by
      fun_prop
    refine hg.continuousOn.congr ?_
    rintro q ⟨h1, h2⟩
    rcases h2.eq_or_lt with h2 | h2
    · have hfl : ⌊q.1⌋ = n + 1 := by
        rw [h2]
        exact_mod_cast Int.floor_intCast (R := ℝ) (n + 1)
      have hfr : Int.fract q.1 = 0 := by
        rw [h2]
        exact_mod_cast Int.fract_intCast (R := ℝ) (n + 1)
      have e : 2 * π * (((n + 1 : ℤ) : ℝ) * q.2) = 2 * π * (n * q.2) + 2 * π * q.2 := by
        push_cast
        ring
      have e3 : q.1 - n = 1 := by
        rw [h2]
        ring
      simp only [sectionFun, hfl, hfr, e3]
      rw [e, Circle.exp_add, Circle.coe_mul]
      simp only [sub_self, sub_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero,
        zero_add, one_mul, mul_one]
    · have hfl : ⌊q.1⌋ = n := Int.floor_eq_iff.2 ⟨h1, h2⟩
      have hfr : Int.fract q.1 = q.1 - n := by rw [Int.fract, hfl]
      simp only [sectionFun, hfl, hfr]

/-! ### A function on the nilmanifold that vanishes exactly on the fibre -/

/-- The function `[x, y, z] ↦ e^{2πiz} conj (T (x, y))` on the Heisenberg nilmanifold. -/
noncomputable def twist : HeisenbergNilmanifold → ℂ :=
  Quotient.lift (fun v : ℝ × ℝ × ℝ =>
    (Circle.exp (2 * π * v.2.2) : ℂ) * (starRingEnd ℂ) (sectionFun v.1 v.2.1)) (by
    rintro _ w ⟨g, rfl⟩
    show (Circle.exp (2 * π * (g • w).2.2) : ℂ) * (starRingEnd ℂ)
      (sectionFun (g • w).1 (g • w).2.1) = _
    simp only [smul_def]
    have e1 : sectionFun (w.1 + g.a) (w.2.1 + g.b) =
        (Circle.exp (2 * π * (g.a * w.2.1)) : ℂ) * sectionFun w.1 w.2.1 := by
      rw [sectionFun_add_intCast_left, sectionFun_add_intCast_right]
      have e : 2 * π * (g.a * (w.2.1 + g.b)) =
          2 * π * (g.a * w.2.1) + 2 * π * ((g.a * g.b : ℤ) : ℝ) := by
        push_cast
        ring
      rw [e, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
    have e2 : Circle.exp (2 * π * (w.2.2 + g.c + g.a * w.2.1)) =
        Circle.exp (2 * π * w.2.2) * Circle.exp (2 * π * (g.a * w.2.1)) := by
      have e : 2 * π * (w.2.2 + g.c + g.a * w.2.1) =
          2 * π * w.2.2 + 2 * π * (g.a * w.2.1) + 2 * π * g.c := by ring
      rw [e, Circle.exp_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
    rw [e1, e2, map_mul (starRingEnd ℂ), Circle.coe_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    have := Circle.coe_ne_zero (Circle.exp (2 * π * (g.a * w.2.1)))
    field_simp)

/-- The value of `twist` at the image of a point `(x, y, z)` of `ℝ³`. -/
theorem twist_proj (v : ℝ × ℝ × ℝ) :
    twist (proj v) = (Circle.exp (2 * π * v.2.2) : ℂ) * (starRingEnd ℂ) (sectionFun v.1 v.2.1) :=
  rfl

/-- The function `twist` is continuous. -/
theorem continuous_twist : Continuous twist := by
  refine Continuous.quotient_lift ?_ _
  have h := continuous_sectionFun
  have h' : Continuous fun v : ℝ × ℝ × ℝ => sectionFun v.1 v.2.1 :=
    Continuous.comp (g := fun q : ℝ × ℝ => sectionFun q.1 q.2)
      (f := fun v : ℝ × ℝ × ℝ => (v.1, v.2.1)) h (by fun_prop)
  exact (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))).mul
    (Complex.continuous_conj.comp h')

/-- The function `twist` does not vanish off the fibre. -/
theorem twist_ne_zero {x : HeisenbergNilmanifold} (hx : x ∉ fibre) : twist x ≠ 0 := by
  induction x using Quotient.inductionOn with
  | _ v =>
    intro h
    apply hx
    have h' : twist (proj v) = 0 := h
    rw [twist_proj] at h'
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 (Circle.coe_ne_zero _)
    · rw [map_eq_zero] at h1
      exact proj_mem_fibre_iff.2 (exists_int_of_sectionFun_eq_zero h1)

/-- The map from the complement of the fibre to the circle given by `twist / |twist|`. -/
noncomputable def fibreAngle : C(↥fibreᶜ, Circle) where
  toFun x := ⟨twist x / ‖twist x‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (twist_ne_zero x.2))])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun x : ↥fibreᶜ => twist x := continuous_twist.comp continuous_subtype_val
    exact h.div (Complex.continuous_ofReal.comp h.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (twist_ne_zero x.2))

/-- Along a fibre of the nilmanifold, the map `fibreAngle` winds once. -/
theorem fibreAngle_proj (x y z : ℝ) (h : proj (x, y, z) ∈ fibreᶜ) (h' : proj (x, y, 0) ∈ fibreᶜ) :
    fibreAngle ⟨proj (x, y, z), h⟩ = Circle.exp (2 * π * z) * fibreAngle ⟨proj (x, y, 0), h'⟩ := by
  apply Circle.ext
  show twist (proj (x, y, z)) / ‖twist (proj (x, y, z))‖ =
    (Circle.exp (2 * π * z) : ℂ) * (twist (proj (x, y, 0)) / ‖twist (proj (x, y, 0))‖)
  simp only [twist_proj, norm_mul, Circle.norm_coe, one_mul, mul_zero, Circle.exp_zero,
    Circle.coe_one]
  ring

/-! ### The tube around the fibre -/

/-- The tube `(u, w) ↦ [1 / 2 + Re w / 4, 1 / 2 + Im w / 4, arg u / 2π]` around the fibre of the
Heisenberg nilmanifold over the centre of the base torus: the disc factor is the disc of radius
`1 / 4` in the base, the circle factor runs once along the fibre. -/
noncomputable def fibreTube (q : Circle × Metric.closedBall (0 : ℂ) 1) : HeisenbergNilmanifold :=
  proj (1 / 2 + (q.2 : ℂ).re / 4, 1 / 2 + (q.2 : ℂ).im / 4, Complex.arg (q.1 : ℂ) / (2 * π))

/-- The tube in terms of an angle for the circle factor. -/
theorem fibreTube_exp (θ : ℝ) (w : Metric.closedBall (0 : ℂ) 1) :
    fibreTube (Circle.exp θ, w) =
      proj (1 / 2 + (w : ℂ).re / 4, 1 / 2 + (w : ℂ).im / 4, θ / (2 * π)) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  have hpi := Real.pi_pos
  rw [← proj_smul ⟨0, 0, m⟩ (_, _, θ / (2 * π))]
  unfold fibreTube
  rw [smul_def]
  refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp
  · simp
  · show Complex.arg (Circle.exp θ : ℂ) / (2 * π) = θ / (2 * π) + m + ((0 : ℤ) : ℝ) * _
    rw [hm]
    field_simp
    simp

/-- The tube around the fibre is continuous. -/
theorem continuous_fibreTube : Continuous fibreTube := by
  have hq : IsOpenQuotientMap (Prod.map Circle.exp id :
      ℝ × Metric.closedBall (0 : ℂ) 1 → Circle × Metric.closedBall (0 : ℂ) 1) :=
    IsOpenQuotientMap.prodMap ⟨fun z => ⟨_, Circle.exp_arg z⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩ IsOpenQuotientMap.id
  rw [← hq.continuous_comp_iff]
  have e : fibreTube ∘ Prod.map Circle.exp id = fun q : ℝ × Metric.closedBall (0 : ℂ) 1 =>
      proj (1 / 2 + (q.2 : ℂ).re / 4, 1 / 2 + (q.2 : ℂ).im / 4, q.1 / (2 * π)) :=
    funext fun q => fibreTube_exp q.1 q.2
  rw [e]
  exact continuous_proj.comp (by fun_prop)

/-- The tube around the fibre is injective. -/
theorem injective_fibreTube : Function.Injective fibreTube := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ h
  obtain ⟨g, hg⟩ := proj_eq_proj_iff.1 h
  rw [smul_def] at hg
  simp only [Prod.mk.injEq] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  have hw := mem_closedBall_zero_iff.1 w.2
  have hw' := mem_closedBall_zero_iff.1 w'.2
  have hre := abs_le.1 ((Complex.abs_re_le_norm (w : ℂ)).trans hw)
  have hre' := abs_le.1 ((Complex.abs_re_le_norm (w' : ℂ)).trans hw')
  have him := abs_le.1 ((Complex.abs_im_le_norm (w : ℂ)).trans hw)
  have him' := abs_le.1 ((Complex.abs_im_le_norm (w' : ℂ)).trans hw')
  have ha : g.a = 0 := int_eq_zero_of_abs_lt (by
    rw [abs_lt]
    constructor <;> linarith)
  have hb : g.b = 0 := int_eq_zero_of_abs_lt (by
    rw [abs_lt]
    constructor <;> linarith)
  rw [ha] at h1 h3
  rw [hb] at h2
  simp only [Int.cast_zero, add_zero, zero_mul] at h1 h2 h3
  have hww : w = w' := Subtype.ext (Complex.ext (by linarith) (by linarith))
  have huu : u = u' := by
    rw [← Circle.exp_arg u, ← Circle.exp_arg u']
    refine Circle.exp_eq_exp.2 ⟨g.c, ?_⟩
    have hpi := Real.pi_pos
    field_simp at h3
    linarith
  rw [hww, huu]

/-- The image of `fibreTube` contains the open set of the classes of the points at a distance
less than `1 / 4` from the vertical line through `(1 / 2, 1 / 2, 0)`, so it is a neighbourhood
of the fibre. -/
theorem range_fibreTube_mem_nhdsSet : Set.range fibreTube ∈ 𝓝ˢ fibre := by
  have ho : IsOpen (proj '' {v : ℝ × ℝ × ℝ | (v.1 - 1 / 2) ^ 2 + (v.2.1 - 1 / 2) ^ 2 < 1 / 16}) :=
    isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph.isOpenMap _
      (isOpen_lt (by fun_prop) continuous_const)
  refine Filter.mem_of_superset (ho.mem_nhdsSet.2 ?_) ?_
  · rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨v, ?_, rfl⟩
    show (v.1 - 1 / 2) ^ 2 + (v.2.1 - 1 / 2) ^ 2 < 1 / 16
    rw [hv1, hv2]
    norm_num
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : (v.1 - 1 / 2) ^ 2 + (v.2.1 - 1 / 2) ^ 2 < 1 / 16 := hv
    have hw : (⟨4 * (v.1 - 1 / 2), 4 * (v.2.1 - 1 / 2)⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_def, Complex.normSq_mk, Real.sqrt_le_one]
      nlinarith
    refine ⟨(Circle.exp (2 * π * v.2.2), ⟨_, hw⟩), ?_⟩
    rw [fibreTube_exp]
    have hpi := Real.pi_pos
    refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show 1 / 2 + 4 * (v.1 - 1 / 2) / 4 = v.1
      ring
    · show 1 / 2 + 4 * (v.2.1 - 1 / 2) / 4 = v.2.1
      ring
    · show 2 * π * v.2.2 / (2 * π) = v.2.2
      field_simp

/-- The map `fibreTube` is a tube of the fibre over the centre of the base torus. -/
theorem isTube_fibreTube : Knot.IsTube fibre fibreTube := by
  refine ⟨(continuous_fibreTube.isClosedEmbedding injective_fibreTube).isEmbedding, ?_,
    range_fibreTube_mem_nhdsSet⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq0 : (q.2 : ℂ) = 0 := hq
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · simp [hq0]
    · simp [hq0]
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨(Circle.exp (2 * π * v.2.2), 0), rfl, ?_⟩
    rw [fibreTube_exp]
    have hpi := Real.pi_pos
    refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [hv1]
    · simp [hv2]
    · show 2 * π * v.2.2 / (2 * π) = v.2.2
      field_simp

/-- The tube on the boundary torus, in terms of angles for the two circle factors. -/
theorem fibreTube_torusInclusion_exp (a b : ℝ) :
    fibreTube (Knot.torusInclusion (Circle.exp a, Circle.exp b)) =
      proj (1 / 2 + Real.cos b / 4, 1 / 2 + Real.sin b / 4, a / (2 * π)) := by
  have h := fibreTube_exp a (Knot.torusInclusion (Circle.exp a, Circle.exp b)).2
  have e : ((Knot.torusInclusion (Circle.exp a, Circle.exp b)).2 : ℂ) = (Circle.exp b : ℂ) := rfl
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
  exact h

/-! ### A loop around the fibre that is a commutator -/

/-- The base point of the complement of the fibre: the image of the origin. -/
def complBase : ↥fibreᶜ :=
  ⟨proj 0, proj_notMem_fibre_of_sq_add_sq_lt (by norm_num) (by norm_num)⟩

/-- A point of `ℝ³` whose second coordinate lies strictly between `-1 / 2` and `1 / 2` does not
lie over the fibre. -/
theorem proj_notMem_fibre_of_snd {v : ℝ × ℝ × ℝ} (h1 : -(1 / 2) < v.2.1) (h2 : v.2.1 < 1 / 2) :
    proj v ∉ fibre := by
  rw [proj_mem_fibre_iff]
  rintro ⟨a, b, -, hb⟩
  rw [hb] at h1 h2
  have hb1 : (-1 : ℝ) < b := by linarith
  have hb2 : (b : ℝ) < 0 := by linarith
  have hb1' : (-1 : ℤ) < b := by exact_mod_cast hb1
  have hb2' : b < (0 : ℤ) := by exact_mod_cast hb2
  omega

/-- A point of `ℝ³` whose first coordinate lies strictly between `1 / 2` and `3 / 2` does not
lie over the fibre. -/
theorem proj_notMem_fibre_of_fst {v : ℝ × ℝ × ℝ} (h1 : 1 / 2 < v.1) (h2 : v.1 < 3 / 2) :
    proj v ∉ fibre := by
  rw [proj_mem_fibre_iff]
  rintro ⟨a, b, ha, -⟩
  rw [ha] at h1 h2
  have ha1 : (0 : ℝ) < a := by linarith
  have ha2 : (a : ℝ) < 1 := by linarith
  have ha1' : (0 : ℤ) < a := by exact_mod_cast ha1
  have ha2' : a < (1 : ℤ) := by exact_mod_cast ha2
  omega

/-- The first coordinate of the point at time `τ` of the circle around `(1 / 2, 1 / 2)` through
the corners of the unit square, which starts at the origin and runs counterclockwise. -/
noncomputable def cornerX (τ : ℝ) : ℝ :=
  1 / 2 - (Real.cos (2 * π * τ) - Real.sin (2 * π * τ)) / 2

/-- The second coordinate of the point at time `τ` of the circle through the corners. -/
noncomputable def cornerY (τ : ℝ) : ℝ :=
  1 / 2 - (Real.cos (2 * π * τ) + Real.sin (2 * π * τ)) / 2

/-- The circle through the corners starts on the axis `x = 0`. -/
theorem cornerX_zero : cornerX 0 = 0 := by simp [cornerX]

/-- The circle through the corners starts on the axis `y = 0`. -/
theorem cornerY_zero : cornerY 0 = 0 := by simp [cornerY]

/-- The first coordinate of the circle through the corners a quarter of a turn later. -/
theorem cornerX_add_quarter (τ : ℝ) : cornerX (τ + 1 / 4) = 1 - cornerY τ := by
  unfold cornerX cornerY
  rw [show 2 * π * (τ + 1 / 4) = 2 * π * τ + π / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  ring

/-- The second coordinate of the circle through the corners a quarter of a turn later. -/
theorem cornerY_add_quarter (τ : ℝ) : cornerY (τ + 1 / 4) = cornerX τ := by
  unfold cornerX cornerY
  rw [show 2 * π * (τ + 1 / 4) = 2 * π * τ + π / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  ring

/-- The first coordinate of the circle through the corners half a turn later. -/
theorem cornerX_add_half (τ : ℝ) : cornerX (τ + 1 / 2) = 1 - cornerX τ := by
  rw [show τ + 1 / 2 = τ + 1 / 4 + 1 / 4 by ring, cornerX_add_quarter, cornerY_add_quarter]

/-- The second coordinate of the circle through the corners half a turn later. -/
theorem cornerY_add_half (τ : ℝ) : cornerY (τ + 1 / 2) = 1 - cornerY τ := by
  rw [show τ + 1 / 2 = τ + 1 / 4 + 1 / 4 by ring, cornerY_add_quarter, cornerX_add_quarter]

/-- The first coordinate of the circle through the corners three quarters of a turn later. -/
theorem cornerX_add_three_quarters (τ : ℝ) : cornerX (τ + 3 / 4) = cornerY τ := by
  rw [show τ + 3 / 4 = τ + 1 / 2 + 1 / 4 by ring, cornerX_add_quarter, cornerY_add_half]
  ring

/-- The second coordinate of the circle through the corners three quarters of a turn later. -/
theorem cornerY_add_three_quarters (τ : ℝ) : cornerY (τ + 3 / 4) = 1 - cornerX τ := by
  rw [show τ + 3 / 4 = τ + 1 / 2 + 1 / 4 by ring, cornerY_add_quarter, cornerX_add_half]

/-- The circle through the corners has the centre `(1 / 2, 1 / 2)` and the squared radius `1 / 2`.
-/
theorem cornerX_sq_add_cornerY_sq (τ : ℝ) :
    (cornerX τ - 1 / 2) ^ 2 + (cornerY τ - 1 / 2) ^ 2 = 1 / 2 := by
  unfold cornerX cornerY
  have := Real.sin_sq_add_cos_sq (2 * π * τ)
  linear_combination (1 / 2 : ℝ) * this

/-- On the first quarter of the circle through the corners, from the origin to `(1, 0)`, the
second coordinate lies between `-1 / 4` and `0`. -/
theorem cornerY_mem {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) :
    -(1 / 4) ≤ cornerY τ ∧ cornerY τ ≤ 0 := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin (2 * π * τ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hc : 0 ≤ Real.cos (2 * π * τ) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have h := Real.sin_sq_add_cos_sq (2 * π * τ)
  unfold cornerY
  constructor
  · nlinarith [sq_nonneg (Real.cos (2 * π * τ) - Real.sin (2 * π * τ))]
  · nlinarith [mul_nonneg hc hs]

/-- The height of the loop around the fibre over the circle through the corners: `0` on the
first quarter, the second coordinate on the second quarter, and `1` on the second half. -/
noncomputable def cornerZ (τ : ℝ) : ℝ :=
  if τ ≤ 1 / 4 then 0 else if τ ≤ 1 / 2 then cornerY τ else 1

/-- At the time `1 / 4` the circle through the corners is on the axis `y = 0`. -/
theorem cornerY_quarter : cornerY (1 / 4) = 0 := by
  have := cornerY_add_quarter 0
  rwa [zero_add, cornerX_zero] at this

/-- At the time `1 / 2` the circle through the corners is on the line `y = 1`. -/
theorem cornerY_half : cornerY (1 / 2) = 1 := by
  have := cornerY_add_half 0
  rwa [zero_add, cornerY_zero, sub_zero] at this

/-- On the first quarter the height of the loop is `0`. -/
theorem cornerZ_of_le {τ : ℝ} (h : τ ≤ 1 / 4) : cornerZ τ = 0 := if_pos h

/-- On the second quarter the height of the loop is the second coordinate. -/
theorem cornerZ_of_le_of_le {τ : ℝ} (h1 : 1 / 4 ≤ τ) (h2 : τ ≤ 1 / 2) : cornerZ τ = cornerY τ := by
  unfold cornerZ
  split_ifs with h
  · rw [le_antisymm h h1, cornerY_quarter]
  · rfl

/-- On the second half the height of the loop is `1`. -/
theorem cornerZ_of_ge {τ : ℝ} (h : 1 / 2 ≤ τ) : cornerZ τ = 1 := by
  unfold cornerZ
  split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 h, cornerY_half]
  · rfl

/-- The first coordinate of the circle through the corners is continuous. -/
theorem continuous_cornerX : Continuous cornerX := by
  unfold cornerX
  fun_prop

/-- The second coordinate of the circle through the corners is continuous. -/
theorem continuous_cornerY : Continuous cornerY := by
  unfold cornerY
  fun_prop

/-- The height of the loop over the circle through the corners is continuous. -/
theorem continuous_cornerZ : Continuous cornerZ := by
  unfold cornerZ
  refine Continuous.if_le continuous_const
    (Continuous.if_le continuous_cornerY continuous_const continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro τ hτ
    rw [hτ, cornerY_half]
  · intro τ hτ
    have hτ' : τ = 1 / 4 := hτ
    rw [if_pos (by rw [hτ']; norm_num), hτ', cornerY_quarter]

/-- The loop around the fibre over the circle through the corners, as a map of the line into the
complement of the fibre. -/
noncomputable def outer (τ : ℝ) : ↥fibreᶜ :=
  ⟨proj (cornerX τ, cornerY τ, cornerZ τ), proj_notMem_fibre_of_sq_add_sq_lt
    (by rw [cornerX_sq_add_cornerY_sq]; norm_num) (by rw [cornerX_sq_add_cornerY_sq]; norm_num)⟩

/-- The loop around the fibre over the circle through the corners is continuous. -/
theorem continuous_outer : Continuous outer :=
  Continuous.subtype_mk (continuous_proj.comp
    (continuous_cornerX.prodMk (continuous_cornerY.prodMk continuous_cornerZ))) _

/-- The horizontal strip around the first coordinate axis, at height zero, in the complement of
the fibre. -/
noncomputable def stripOne (q : ℝ × ℝ) : ↥fibreᶜ :=
  ⟨proj (q.1, max (-(1 / 4)) (min (1 / 4) q.2), 0), proj_notMem_fibre_of_snd
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (lt_of_le_of_lt (max_le (by norm_num) (min_le_left _ _)) (by norm_num))⟩

/-- The horizontal strip `stripOne` is continuous. -/
theorem continuous_stripOne : Continuous stripOne :=
  Continuous.subtype_mk (continuous_proj.comp (by fun_prop)) _

/-- Over the band `|y| ≤ 1 / 4` the strip `stripOne` is the image of the plane `z = 0`. -/
theorem stripOne_apply {x y : ℝ} (h1 : -(1 / 4) ≤ y) (h2 : y ≤ 1 / 4) :
    (stripOne (x, y) : HeisenbergNilmanifold) = proj (x, y, 0) := by
  show proj (x, max (-(1 / 4)) (min (1 / 4) y), 0) = _
  rw [min_eq_right h2, max_eq_right h1]

/-- The vertical strip around the line `x = 1`, lifted to the plane `z = y`, in the complement
of the fibre. -/
noncomputable def stripTwo (q : ℝ × ℝ) : ↥fibreᶜ :=
  ⟨proj (max (3 / 4) (min (5 / 4) q.1), q.2, q.2), proj_notMem_fibre_of_fst
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (lt_of_le_of_lt (max_le (by norm_num) (min_le_left _ _)) (by norm_num))⟩

/-- The vertical strip `stripTwo` is continuous. -/
theorem continuous_stripTwo : Continuous stripTwo :=
  Continuous.subtype_mk (continuous_proj.comp (by fun_prop)) _

/-- Over the band `3 / 4 ≤ x ≤ 5 / 4` the strip `stripTwo` is the image of the plane `z = y`. -/
theorem stripTwo_apply {x y : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 5 / 4) :
    (stripTwo (x, y) : HeisenbergNilmanifold) = proj (x, y, y) := by
  show proj (max (3 / 4) (min (5 / 4) x), y, y) = _
  rw [min_eq_right h2, max_eq_right h1]

/-- At the time `1 / 4` the circle through the corners is on the line `x = 1`. -/
theorem cornerX_quarter : cornerX (1 / 4) = 1 := by
  have := cornerX_add_quarter 0
  rwa [zero_add, cornerY_zero, sub_zero] at this

/-- At the time `1 / 2` the circle through the corners is on the line `x = 1`. -/
theorem cornerX_half : cornerX (1 / 2) = 1 := by
  have := cornerX_add_half 0
  rwa [zero_add, cornerX_zero, sub_zero] at this

/-- At the time `3 / 4` the circle through the corners is on the axis `x = 0`. -/
theorem cornerX_three_quarters : cornerX (3 / 4) = 0 := by
  have := cornerX_add_three_quarters 0
  rwa [zero_add, cornerY_zero] at this

/-- At the time `3 / 4` the circle through the corners is on the line `y = 1`. -/
theorem cornerY_three_quarters : cornerY (3 / 4) = 1 := by
  have := cornerY_add_three_quarters 0
  rwa [zero_add, cornerX_zero, sub_zero] at this

/-- At the time `1` the circle through the corners is back on the axis `x = 0`. -/
theorem cornerX_one : cornerX 1 = 0 := by simp [cornerX]

/-- At the time `1` the circle through the corners is back on the axis `y = 0`. -/
theorem cornerY_one : cornerY 1 = 0 := by simp [cornerY]

/-- The image of a point of the orbit of the origin is the image of the origin. -/
theorem proj_intCast (a b c : ℤ) : proj ((a : ℝ), (b : ℝ), (c : ℝ)) = proj 0 := by
  rw [← proj_smul ⟨a, b, c⟩ 0]
  simp [smul_def]

/-- At the time `0` the loop around the fibre is at the base point. -/
theorem outer_zero : outer 0 = complBase := by
  apply Subtype.ext
  show proj (cornerX 0, cornerY 0, cornerZ 0) = proj 0
  rw [cornerX_zero, cornerY_zero, cornerZ_of_le (by norm_num)]
  rfl

/-- At the time `1 / 4` the loop around the fibre is at the base point. -/
theorem outer_quarter : outer (1 / 4) = complBase := by
  apply Subtype.ext
  show proj (cornerX (1 / 4), cornerY (1 / 4), cornerZ (1 / 4)) = proj 0
  rw [cornerX_quarter, cornerY_quarter, cornerZ_of_le le_rfl]
  simpa using proj_intCast 1 0 0

/-- At the time `1 / 2` the loop around the fibre is at the base point. -/
theorem outer_half : outer (1 / 2) = complBase := by
  apply Subtype.ext
  show proj (cornerX (1 / 2), cornerY (1 / 2), cornerZ (1 / 2)) = proj 0
  rw [cornerX_half, cornerY_half, cornerZ_of_ge le_rfl]
  simpa using proj_intCast 1 1 1

/-- At the time `3 / 4` the loop around the fibre is at the base point. -/
theorem outer_three_quarters : outer (3 / 4) = complBase := by
  apply Subtype.ext
  show proj (cornerX (3 / 4), cornerY (3 / 4), cornerZ (3 / 4)) = proj 0
  rw [cornerX_three_quarters, cornerY_three_quarters, cornerZ_of_ge (by norm_num)]
  simpa using proj_intCast 0 1 1

/-- At the time `1` the loop around the fibre is at the base point. -/
theorem outer_one : outer 1 = complBase := by
  apply Subtype.ext
  show proj (cornerX 1, cornerY 1, cornerZ 1) = proj 0
  rw [cornerX_one, cornerY_one, cornerZ_of_ge (by norm_num)]
  simpa using proj_intCast 0 0 1

/-- The first quarter of the loop around the fibre lies in the horizontal strip. -/
theorem outer_eq_stripOne {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    outer s = stripOne (cornerX s, cornerY s) := by
  obtain ⟨hy1, hy2⟩ := cornerY_mem h0 h1
  apply Subtype.ext
  rw [stripOne_apply hy1 (by linarith)]
  show proj (cornerX s, cornerY s, cornerZ s) = _
  rw [cornerZ_of_le h1]

/-- The second quarter of the loop around the fibre lies in the vertical strip. -/
theorem outer_add_quarter_eq_stripTwo {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    outer (s + 1 / 4) = stripTwo (1 - cornerY s, cornerX s) := by
  obtain ⟨hy1, hy2⟩ := cornerY_mem h0 h1
  apply Subtype.ext
  rw [stripTwo_apply (by linarith) (by linarith)]
  show proj (cornerX (s + 1 / 4), cornerY (s + 1 / 4), cornerZ (s + 1 / 4)) = _
  rw [cornerZ_of_le_of_le (by linarith) (by linarith), cornerX_add_quarter, cornerY_add_quarter]

/-- The third quarter of the loop around the fibre is a translate of a path in the horizontal
strip. -/
theorem outer_add_half_eq_stripOne {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    outer (s + 1 / 2) = stripOne (1 - cornerX s, -cornerY s) := by
  obtain ⟨hy1, hy2⟩ := cornerY_mem h0 h1
  apply Subtype.ext
  rw [stripOne_apply (by linarith) (by linarith)]
  show proj (cornerX (s + 1 / 2), cornerY (s + 1 / 2), cornerZ (s + 1 / 2)) = _
  rw [cornerZ_of_ge (by linarith), cornerX_add_half, cornerY_add_half,
    ← proj_smul ⟨0, -1, -1⟩ (1 - cornerX s, 1 - cornerY s, 1), smul_def]
  refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp
  · simp
    ring
  · simp

/-- The last quarter of the loop around the fibre is a translate of a path in the vertical
strip. -/
theorem outer_add_three_quarters_eq_stripTwo {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    outer (s + 3 / 4) = stripTwo (1 + cornerY s, 1 - cornerX s) := by
  obtain ⟨hy1, hy2⟩ := cornerY_mem h0 h1
  apply Subtype.ext
  rw [stripTwo_apply (by linarith) (by linarith)]
  show proj (cornerX (s + 3 / 4), cornerY (s + 3 / 4), cornerZ (s + 3 / 4)) = _
  rw [cornerZ_of_ge (by linarith), cornerX_add_three_quarters, cornerY_add_three_quarters,
    ← proj_smul ⟨1, 0, -1⟩ (cornerY s, 1 - cornerX s, 1), smul_def]
  refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp
    ring
  · simp
  · simp

/-- The loop around the fibre as a map of the plane, constant in the second variable. -/
noncomputable def outerPlane (q : ℝ × ℝ) : ↥fibreᶜ := outer q.1

/-- The loop around the fibre is continuous as a map of the plane. -/
theorem continuous_outerPlane : Continuous outerPlane := continuous_outer.comp continuous_fst

/-- The loop around the fibre over the circle through the corners of the unit square, based at
the image of the origin. -/
noncomputable def outerLoop : Path complBase complBase :=
  FundamentalGroup.planePath continuous_outerPlane (FundamentalGroup.planeSegment (0, 0) (1, 0))
    outer_zero outer_one

/-- The point of the path `outerLoop` at the time `t` is `outer t`. -/
theorem outerLoop_apply (t : I) : outerLoop t = outer t := by
  show outer ((0 : ℝ) + (t : ℝ) • ((1 : ℝ) - 0)) = outer t
  simp

/-- The loop around the fibre over the circle through the corners of the unit square is trivial
in the abelianised fundamental group of the complement of the fibre: it is the commutator of the
loops over the bottom and the right-hand side of the square. -/
theorem abelianization_outerLoop :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk outerLoop)) = 1 := by
  have hc := continuous_outerPlane
  have p0 : outerPlane (0, 0) = complBase := outer_zero
  have p1 : outerPlane (1 / 4, 0) = complBase := outer_quarter
  have p2 : outerPlane (1 / 2, 0) = complBase := outer_half
  have p3 : outerPlane (3 / 4, 0) = complBase := outer_three_quarters
  have p4 : outerPlane (1, 0) = complBase := outer_one
  set L₁ := FundamentalGroup.planePath hc (FundamentalGroup.planeSegment (0, 0) (1 / 4, 0)) p0 p1
    with hL₁
  set L₂ := FundamentalGroup.planePath hc
    (FundamentalGroup.planeSegment (1 / 4, 0) (1 / 2, 0)) p1 p2 with hL₂
  set L₃ := FundamentalGroup.planePath hc
    (FundamentalGroup.planeSegment (1 / 2, 0) (3 / 4, 0)) p2 p3 with hL₃
  set L₄ := FundamentalGroup.planePath hc
    (FundamentalGroup.planeSegment (3 / 4, 0) (1, 0)) p3 p4 with hL₄
  have split : outerLoop.Homotopic (((L₁.trans L₂).trans L₃).trans L₄) := by
    have := FundamentalGroup.planePath_homotopic hc (FundamentalGroup.planeSegment (0, 0) (1, 0))
      ((((FundamentalGroup.planeSegment (0, 0) (1 / 4, 0)).trans
        (FundamentalGroup.planeSegment (1 / 4, 0) (1 / 2, 0))).trans
        (FundamentalGroup.planeSegment (1 / 2, 0) (3 / 4, 0))).trans
        (FundamentalGroup.planeSegment (3 / 4, 0) (1, 0))) p0 p4
    rw [FundamentalGroup.planePath_trans hc _ _ p0 p3 p4,
      FundamentalGroup.planePath_trans hc _ _ p0 p2 p3,
      FundamentalGroup.planePath_trans hc _ _ p0 p1 p2] at this
    exact this
  -- the four arcs as paths of the plane
  have hI : ∀ t : I, 0 ≤ (t : ℝ) / 4 ∧ (t : ℝ) / 4 ≤ 1 / 4 := fun t =>
    ⟨by have := t.2.1; positivity, by have := t.2.2; linarith⟩
  let a₁ : Path ((0 : ℝ), (0 : ℝ)) (1, 0) :=
    { toFun := fun t => (cornerX (t / 4), cornerY (t / 4))
      continuous_toFun := by
        have := continuous_cornerX
        have := continuous_cornerY
        fun_prop
      source' := by simp only [Set.Icc.coe_zero, zero_div, cornerX_zero, cornerY_zero]
      target' := by simp only [Set.Icc.coe_one, cornerX_quarter, cornerY_quarter] }
  let a₂ : Path ((1 : ℝ), (0 : ℝ)) (1, 1) :=
    { toFun := fun t => (1 - cornerY (t / 4), cornerX (t / 4))
      continuous_toFun := by
        have := continuous_cornerX
        have := continuous_cornerY
        fun_prop
      source' := by simp only [Set.Icc.coe_zero, zero_div, cornerX_zero, cornerY_zero, sub_zero]
      target' := by simp only [Set.Icc.coe_one, cornerX_quarter, cornerY_quarter, sub_zero] }
  let a₃ : Path ((1 : ℝ), (0 : ℝ)) (0, 0) :=
    { toFun := fun t => (1 - cornerX (t / 4), -cornerY (t / 4))
      continuous_toFun := by
        have := continuous_cornerX
        have := continuous_cornerY
        fun_prop
      source' := by
        simp only [Set.Icc.coe_zero, zero_div, cornerX_zero, cornerY_zero, sub_zero, neg_zero]
      target' := by
        simp only [Set.Icc.coe_one, cornerX_quarter, cornerY_quarter, sub_self, neg_zero] }
  let a₄ : Path ((1 : ℝ), (1 : ℝ)) (1, 0) :=
    { toFun := fun t => (1 + cornerY (t / 4), 1 - cornerX (t / 4))
      continuous_toFun := by
        have := continuous_cornerX
        have := continuous_cornerY
        fun_prop
      source' := by
        simp only [Set.Icc.coe_zero, zero_div, cornerX_zero, cornerY_zero, add_zero, sub_zero]
      target' := by
        simp only [Set.Icc.coe_one, cornerX_quarter, cornerY_quarter, add_zero, sub_self] }
  have s0 : stripOne (0, 0) = complBase := by
    apply Subtype.ext
    rw [stripOne_apply (by norm_num) (by norm_num)]
    rfl
  have s1 : stripOne (1, 0) = complBase := by
    apply Subtype.ext
    rw [stripOne_apply (by norm_num) (by norm_num)]
    show proj ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = proj 0
    simpa using proj_intCast 1 0 0
  have r0 : stripTwo (1, 0) = complBase := by
    apply Subtype.ext
    rw [stripTwo_apply (by norm_num) (by norm_num)]
    show proj ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = proj 0
    simpa using proj_intCast 1 0 0
  have r1 : stripTwo (1, 1) = complBase := by
    apply Subtype.ext
    rw [stripTwo_apply (by norm_num) (by norm_num)]
    show proj ((1 : ℝ), (1 : ℝ), (1 : ℝ)) = proj 0
    simpa using proj_intCast 1 1 1
  have e₁ : L₁ = FundamentalGroup.planePath continuous_stripOne a₁ s0 s1 := by
    ext t
    show (outer ((0 : ℝ) + (t : ℝ) • ((1 / 4 : ℝ) - 0)) : HeisenbergNilmanifold) =
      stripOne (cornerX (t / 4), cornerY (t / 4))
    rw [← outer_eq_stripOne (hI t).1 (hI t).2]
    congr 2
    simp
    ring
  have e₂ : L₂ = FundamentalGroup.planePath continuous_stripTwo a₂ r0 r1 := by
    ext t
    show (outer ((1 / 4 : ℝ) + (t : ℝ) • ((1 / 2 : ℝ) - 1 / 4)) : HeisenbergNilmanifold) =
      stripTwo (1 - cornerY (t / 4), cornerX (t / 4))
    rw [← outer_add_quarter_eq_stripTwo (hI t).1 (hI t).2]
    congr 2
    simp
    ring
  have e₃ : L₃ = FundamentalGroup.planePath continuous_stripOne a₃ s1 s0 := by
    ext t
    show (outer ((1 / 2 : ℝ) + (t : ℝ) • ((3 / 4 : ℝ) - 1 / 2)) : HeisenbergNilmanifold) =
      stripOne (1 - cornerX (t / 4), -cornerY (t / 4))
    rw [← outer_add_half_eq_stripOne (hI t).1 (hI t).2]
    congr 2
    simp
    ring
  have e₄ : L₄ = FundamentalGroup.planePath continuous_stripTwo a₄ r1 r0 := by
    ext t
    show (outer ((3 / 4 : ℝ) + (t : ℝ) • ((1 : ℝ) - 3 / 4)) : HeisenbergNilmanifold) =
      stripTwo (1 + cornerY (t / 4), 1 - cornerX (t / 4))
    rw [← outer_add_three_quarters_eq_stripTwo (hI t).1 (hI t).2]
    congr 2
    simp
    ring
  have h31 : L₃.Homotopic L₁.symm := by
    rw [e₃, e₁, ← FundamentalGroup.planePath_symm]
    exact FundamentalGroup.planePath_homotopic _ _ _ _ _
  have h42 : L₄.Homotopic L₂.symm := by
    rw [e₄, e₂, ← FundamentalGroup.planePath_symm]
    exact FundamentalGroup.planePath_homotopic _ _ _ _ _
  rw [Path.Homotopic.Quotient.eq.2 split, FundamentalGroup.abelianization_of_trans,
    FundamentalGroup.abelianization_of_trans, FundamentalGroup.abelianization_of_trans,
    Path.Homotopic.Quotient.eq.2 h31, Path.Homotopic.Quotient.eq.2 h42,
    FundamentalGroup.abelianization_of_symm, FundamentalGroup.abelianization_of_symm]
  rw [mul_right_comm (Abelianization.of (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk L₁))), mul_inv_cancel, one_mul, mul_inv_cancel]

/-! ### The parallel and the meridian of the tube in the abelianised group -/

/-- Along the parallel circle of the tube the map `fibreAngle` winds once. -/
theorem exists_fibreAngle_boundaryTorus (h : Knot.IsTube fibre fibreTube) (p : Circle × Circle) :
    ∃ a : ℝ, ∀ t : ℝ,
      fibreAngle (h.boundaryTorus (p.1 * Circle.exp t, p.2)) = Circle.exp (a + t) := by
  obtain ⟨u, w⟩ := p
  have hpi := Real.pi_pos
  have key : ∀ t : ℝ, (h.boundaryTorus (u * Circle.exp t, w) : HeisenbergNilmanifold) =
      proj (1 / 2 + Real.cos (Complex.arg w) / 4, 1 / 2 + Real.sin (Complex.arg w) / 4,
        (Complex.arg u + t) / (2 * π)) := by
    intro t
    show fibreTube (Knot.torusInclusion (u * Circle.exp t, w)) = _
    conv_lhs => rw [← Circle.exp_arg u, ← Circle.exp_arg w, ← Circle.exp_add]
    exact fibreTube_torusInclusion_exp _ _
  have hmem : ∀ t : ℝ, proj (1 / 2 + Real.cos (Complex.arg w) / 4,
      1 / 2 + Real.sin (Complex.arg w) / 4, (Complex.arg u + t) / (2 * π)) ∈ fibreᶜ := by
    intro t
    rw [← key t]
    exact (h.boundaryTorus _).2
  have h0 : proj (1 / 2 + Real.cos (Complex.arg w) / 4,
      1 / 2 + Real.sin (Complex.arg w) / 4, 0) ∈ fibreᶜ := by
    have := hmem (-Complex.arg u)
    rwa [add_neg_cancel, zero_div] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, Circle.exp a₀ = fibreAngle ⟨_, h0⟩ := ⟨_, Circle.exp_arg _⟩
  refine ⟨Complex.arg u + a₀, fun t => ?_⟩
  have e : h.boundaryTorus (u * Circle.exp t, w) = ⟨_, hmem t⟩ := Subtype.ext (key t)
  rw [e, fibreAngle_proj _ _ _ (hmem t) h0, ← ha₀, ← Circle.exp_add]
  congr 1
  field_simp
  ring

/-- The map `fibreAngle` sends the parallel of the tube to the generator of the fundamental
group of the circle. -/
theorem fundamentalGroupEquiv_map_fibreAngle_parallel (h : Knot.IsTube fibre fibreTube)
    (p : Circle × Circle) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.map fibreAngle _ (h.parallel p)) =
      Multiplicative.ofAdd 1 := by
  obtain ⟨a, ha⟩ := exists_fibreAngle_boundaryTorus h p
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    (((Knot.torusParallelLoop p).map h.boundaryTorus.continuous).map fibreAngle.continuous)
    ⟨fun t => a + 2 * π * t, by fun_prop⟩ (fun t => ?_) 1).2 ?_
  · exact (ha (2 * π * t)).symm
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    ring

/-! ### The parallel times the meridian is conjugate to the loop around the fibre -/

/-- The first coordinate of the point at the angle `5π / 4 + α` of the circle of radius `√2 / 2`. -/
theorem sqrt_two_div_two_mul_cos (α : ℝ) :
    √2 / 2 * Real.cos (5 * π / 4 + α) = -(Real.cos α - Real.sin α) / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show 5 * π / 4 + α = π / 4 + α + π by ring, Real.cos_add_pi, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(Real.cos α - Real.sin α) / 4) * h2

/-- The second coordinate of the point at the angle `5π / 4 + α` of the circle of radius `√2 / 2`.
-/
theorem sqrt_two_div_two_mul_sin (α : ℝ) :
    √2 / 2 * Real.sin (5 * π / 4 + α) = -(Real.cos α + Real.sin α) / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show 5 * π / 4 + α = π / 4 + α + π by ring, Real.sin_add_pi, Real.sin_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (-(Real.cos α + Real.sin α) / 4) * h2

/-- The lift to `ℝ³` of a free homotopy from the diagonal loop on the boundary torus of the tube,
based at the point with angles `(a, b)`, to the loop over the circle through the corners: the
radius grows from `1 / 4` to `√2 / 2`, the angle turns from `b` to `5π / 4`, and the height is
interpolated. -/
noncomputable def homotopyLift (a b : ℝ) (q : I × I) : ℝ × ℝ × ℝ :=
  (1 / 2 + ((1 - (q.1 : ℝ)) / 4 + q.1 * (√2 / 2)) *
      Real.cos ((1 - (q.1 : ℝ)) * b + q.1 * (5 * π / 4) + 2 * π * q.2),
    1 / 2 + ((1 - (q.1 : ℝ)) / 4 + q.1 * (√2 / 2)) *
      Real.sin ((1 - (q.1 : ℝ)) * b + q.1 * (5 * π / 4) + 2 * π * q.2),
    (1 - (q.1 : ℝ)) * (a / (2 * π) + q.2) + q.1 * cornerZ q.2)

/-- The lifted homotopy is continuous. -/
theorem continuous_homotopyLift (a b : ℝ) : Continuous (homotopyLift a b) := by
  have := continuous_cornerZ
  unfold homotopyLift
  fun_prop

/-- The lifted homotopy stays off the fibre. -/
theorem proj_homotopyLift_notMem (a b : ℝ) (q : I × I) : proj (homotopyLift a b q) ∉ fibre := by
  have h2 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2' : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hq0 := q.1.2.1
  have hq1 := q.1.2.2
  have hR0 : 1 / 4 ≤ (1 - (q.1 : ℝ)) / 4 + q.1 * (√2 / 2) := by nlinarith
  have hR1 : (1 - (q.1 : ℝ)) / 4 + q.1 * (√2 / 2) ≤ √2 / 2 := by nlinarith
  have e : ((homotopyLift a b q).1 - 1 / 2) ^ 2 + ((homotopyLift a b q).2.1 - 1 / 2) ^ 2 =
      ((1 - (q.1 : ℝ)) / 4 + q.1 * (√2 / 2)) ^ 2 := by
    have := Real.sin_sq_add_cos_sq ((1 - (q.1 : ℝ)) * b + q.1 * (5 * π / 4) + 2 * π * q.2)
    simp only [homotopyLift]
    linear_combination ((1 - (q.1 : ℝ)) / 4 + q.1 * (√2 / 2)) ^ 2 * this
  refine proj_notMem_fibre_of_sq_add_sq_lt ?_ ?_
  · rw [e]
    positivity
  · rw [e]
    nlinarith

/-- The product of the parallel and the meridian of the tube is trivial in the abelianised
group of the complement of the fibre: it is conjugate to the loop over the circle through the
corners of the unit square, a commutator. -/
theorem abelianization_parallel_mul_meridian (h : Knot.IsTube fibre fibreTube)
    (p : Circle × Circle) : Abelianization.of (h.parallel p * h.meridian p) = 1 := by
  obtain ⟨u, w⟩ := p
  obtain ⟨a, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
  obtain ⟨b, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
  have hpi := Real.pi_pos
  let D : Path (h.boundaryTorus (Circle.exp a, Circle.exp b))
      (h.boundaryTorus (Circle.exp a, Circle.exp b)) :=
    { toFun := fun t => h.boundaryTorus
        (Circle.exp a * Circle.exp (2 * π * t), Circle.exp b * Circle.exp (2 * π * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hD : h.parallel (Circle.exp a, Circle.exp b) * h.meridian (Circle.exp a, Circle.exp b) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk D) := by
    have := FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.boundaryTorus)
      h.boundaryTorus.continuous (Circle.exp a) (Circle.exp b) 1 1
      ((Knot.torusParallelLoop (Circle.exp a, Circle.exp b)).map h.boundaryTorus.continuous)
      ((Knot.torusMeridianLoop (Circle.exp a, Circle.exp b)).map h.boundaryTorus.continuous) D
      (fun _ => rfl) (fun _ => rfl) (fun t => by simp [D])
    rw [zpow_one, zpow_one] at this
    exact this.symm
  let K : C(I × I, ↥fibreᶜ) :=
    ⟨fun q => ⟨proj (homotopyLift a b q), proj_homotopyLift_notMem a b q⟩,
      Continuous.subtype_mk (continuous_proj.comp (continuous_homotopyLift a b)) _⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    apply Subtype.ext
    show proj (homotopyLift a b (r, 0)) = proj (homotopyLift a b (r, 1))
    rw [← proj_smul ⟨0, 0, 1⟩ (homotopyLift a b (r, 0)), smul_def]
    refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [homotopyLift]
    · simp [homotopyLift]
    · simp only [homotopyLift, Set.Icc.coe_zero, Set.Icc.coe_one,
        cornerZ_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num),
        cornerZ_of_ge (show (1 : ℝ) / 2 ≤ 1 by norm_num)]
      push_cast
      ring
  have h₀ : ∀ s, D s = K (0, s) := by
    intro s
    apply Subtype.ext
    show fibreTube (Knot.torusInclusion
      (Circle.exp a * Circle.exp (2 * π * s), Circle.exp b * Circle.exp (2 * π * s))) =
      proj (homotopyLift a b (0, s))
    rw [← Circle.exp_add, ← Circle.exp_add, fibreTube_torusInclusion_exp]
    refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [homotopyLift]
      ring
    · simp [homotopyLift]
      ring
    · simp [homotopyLift]
      field_simp
  have h₁ : ∀ s, outerLoop s = K (1, s) := by
    intro s
    rw [outerLoop_apply]
    apply Subtype.ext
    show proj (cornerX s, cornerY s, cornerZ s) = proj (homotopyLift a b (1, s))
    refine congrArg proj (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [homotopyLift, Set.Icc.coe_one, sub_self, zero_div, zero_add, one_mul, zero_mul]
      rw [sqrt_two_div_two_mul_cos]
      unfold cornerX
      ring
    · simp only [homotopyLift, Set.Icc.coe_one, sub_self, zero_div, zero_add, one_mul, zero_mul]
      rw [sqrt_two_div_two_mul_sin]
      unfold cornerY
      ring
    · simp [homotopyLift]
  let δ : Path (h.boundaryTorus (Circle.exp a, Circle.exp b)) complBase :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := by fun_prop
      source' := (h₀ 0).symm.trans D.source
      target' := (h₁ 0).symm.trans outerLoop.source }
  have key := FundamentalGroup.transport_of_freeHomotopy K hK D outerLoop δ h₀ h₁ (fun _ => rfl)
  rw [hD]
  have h1 : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk D))) = 1 := by
    rw [key]
    exact abelianization_outerLoop
  have h2 := Abelianization.map_of
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk D)))
  rw [h1, map_one] at h2
  rw [h2]
  simp

/-- The product `parallel * meridian ^ m` of the tube is trivial in the abelianised group of the
complement of the fibre exactly for `m = 1`. -/
theorem abelianization_parallel_mul_meridian_zpow_eq_one_iff (h : Knot.IsTube fibre fibreTube)
    (p : Circle × Circle) (m : ℤ) :
    Abelianization.of (h.parallel p * h.meridian p ^ m) = 1 ↔ m = 1 := by
  set φ : FundamentalGroup ↥fibreᶜ (h.boundaryTorus p) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv _).toMonoidHom.comp (FundamentalGroup.map fibreAngle _) with hφ
  have hφ1 : ∀ g, Abelianization.of g = 1 → φ g = 1 := by
    intro g hg
    have := congrArg (Abelianization.lift φ) hg
    simpa using this
  have hp : φ (h.parallel p) = Multiplicative.ofAdd 1 :=
    fundamentalGroupEquiv_map_fibreAngle_parallel h p
  have hμ : φ (h.meridian p) = Multiplicative.ofAdd (-1) := by
    have := hφ1 _ (abelianization_parallel_mul_meridian h p)
    rw [map_mul, hp] at this
    rw [eq_inv_of_mul_eq_one_right this]
    rfl
  constructor
  · intro hm
    have := hφ1 _ hm
    rw [map_mul, map_zpow, hp, hμ, ← ofAdd_zsmul, ← ofAdd_add, ofAdd_eq_one] at this
    simp only [smul_eq_mul] at this
    omega
  · rintro rfl
    rw [zpow_one]
    exact abelianization_parallel_mul_meridian h p

/-! ### The parallel and the meridian in the fundamental group of the nilmanifold -/

/-- The inclusion of the complement of the fibre into the Heisenberg nilmanifold. -/
def complInclusion : C(↥fibreᶜ, HeisenbergNilmanifold) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The meridian of the tube is trivial in the fundamental group of the nilmanifold: it bounds a
disc of the tube. -/
theorem map_complInclusion_meridian (h : Knot.IsTube fibre fibreTube) (p : Circle × Circle) :
    FundamentalGroup.map complInclusion _ (h.meridian p) = 1 := by
  obtain ⟨u, w⟩ := p
  obtain ⟨a, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
  obtain ⟨b, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
  let F : ℝ × ℝ → HeisenbergNilmanifold := fun q => proj (1 / 2 + q.1, 1 / 2 + q.2, a / (2 * π))
  have hF : Continuous F := continuous_proj.comp (by fun_prop)
  let c : Path (Real.cos b / 4, Real.sin b / 4) (Real.cos b / 4, Real.sin b / 4) :=
    { toFun := fun t => (Real.cos (b + 2 * π * t) / 4, Real.sin (b + 2 * π * t) / 4)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have ha : F (Real.cos b / 4, Real.sin b / 4) =
      complInclusion (h.boundaryTorus (Circle.exp a, Circle.exp b)) :=
    (fibreTube_torusInclusion_exp a b).symm
  have e : ((Knot.torusMeridianLoop (Circle.exp a, Circle.exp b)).map
      h.boundaryTorus.continuous).map complInclusion.continuous =
      FundamentalGroup.planePath hF c ha ha := by
    ext t
    show fibreTube (Knot.torusInclusion (Circle.exp a, Circle.exp b * Circle.exp (2 * π * t))) =
      F (c t)
    rw [← Circle.exp_add, fibreTube_torusInclusion_exp]
    rfl
  have e' : FundamentalGroup.planePath hF (Path.refl (Real.cos b / 4, Real.sin b / 4)) ha ha =
      Path.refl _ := by
    ext t
    exact ha
  show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((Knot.torusMeridianLoop (Circle.exp a, Circle.exp b)).map
      h.boundaryTorus.continuous).map complInclusion.continuous)) = 1
  rw [e, Path.Homotopic.Quotient.eq.2 (FundamentalGroup.planePath_homotopic hF c (Path.refl _)
    ha ha), e']
  rfl

/-- The parallel of the tube is not trivial in the fundamental group of the nilmanifold: its
lift to `ℝ³` rises by one. -/
theorem map_complInclusion_parallel_ne_one (h : Knot.IsTube fibre fibreTube)
    (p : Circle × Circle) : FundamentalGroup.map complInclusion _ (h.parallel p) ≠ 1 := by
  obtain ⟨u, w⟩ := p
  obtain ⟨a, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
  obtain ⟨b, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
  have hpi := Real.pi_pos
  intro h1
  set γ := ((Knot.torusParallelLoop (Circle.exp a, Circle.exp b)).map
    h.boundaryTorus.continuous).map complInclusion.continuous with hγ
  have hγt : ∀ t : I, γ t = proj (1 / 2 + Real.cos b / 4, 1 / 2 + Real.sin b / 4,
      a / (2 * π) + t) := by
    intro t
    show fibreTube (Knot.torusInclusion (Circle.exp a * Circle.exp (2 * π * t), Circle.exp b)) = _
    rw [← Circle.exp_add, fibreTube_torusInclusion_exp]
    refine congrArg proj (Prod.ext rfl (Prod.ext rfl ?_))
    show (a + 2 * π * t) / (2 * π) = a / (2 * π) + t
    field_simp
  have hom : γ.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 h1
  have cov := isQuotientCoveringMap_proj.isCoveringMap
  have h0 : γ 0 = proj (1 / 2 + Real.cos b / 4, 1 / 2 + Real.sin b / 4, a / (2 * π)) := by
    rw [hγt]
    simp
  have h0' : (Path.refl (complInclusion (h.boundaryTorus (Circle.exp a, Circle.exp b)))) 0 =
      proj (1 / 2 + Real.cos b / 4, 1 / 2 + Real.sin b / 4, a / (2 * π)) := by
    rw [← h0]
    simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hom _ h0 h0'
  have e₁ : (⟨fun t : I => (1 / 2 + Real.cos b / 4, 1 / 2 + Real.sin b / 4, a / (2 * π) + t),
      by fun_prop⟩ : C(I, ℝ × ℝ × ℝ)) = cov.liftPath γ.toContinuousMap _ h0 :=
    (cov.eq_liftPath_iff' _).2 ⟨funext fun t => (hγt t).symm, by simp⟩
  have e₂ : ContinuousMap.const I (1 / 2 + Real.cos b / 4, 1 / 2 + Real.sin b / 4, a / (2 * π)) =
      cov.liftPath (Path.refl (complInclusion
        (h.boundaryTorus (Circle.exp a, Circle.exp b)))).toContinuousMap _ h0' :=
    (cov.eq_liftPath_iff' _).2 ⟨funext fun t => h0'.symm, rfl⟩
  rw [← e₁, ← e₂] at key
  have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) key
  simp at this

/-- The product of the parallel and the meridian of the tube is not the unit of the group of
the complement of the fibre. -/
theorem parallel_mul_meridian_ne_one (h : Knot.IsTube fibre fibreTube) (p : Circle × Circle) :
    h.parallel p * h.meridian p ≠ 1 := by
  intro h1
  have h2 := congrArg (FundamentalGroup.map complInclusion _) h1
  rw [map_mul, map_complInclusion_meridian, mul_one, map_one] at h2
  exact map_complInclusion_parallel_ne_one h p h2

/-- The meridian of the tube is not the unit of the group of the complement of the fibre. -/
theorem meridian_ne_one (h : Knot.IsTube fibre fibreTube) (p : Circle × Circle) :
    h.meridian p ≠ 1 := by
  intro h1
  have h2 := (abelianization_parallel_mul_meridian_zpow_eq_one_iff h p 1).2 rfl
  rw [h1, one_zpow] at h2
  have h3 := (abelianization_parallel_mul_meridian_zpow_eq_one_iff h p 0).1 (by
    rw [h1, one_zpow]
    exact h2)
  exact absurd h3 (by norm_num)

end HeisenbergNilmanifold
