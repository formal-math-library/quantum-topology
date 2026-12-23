import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A graded algebra of dimension two

The real vector space with the basis `1`, `h`, `e`, `p` is a graded algebra with `h` and `e` in
degree one, `p` in degree two and the products `h² = p`, `h e = 0`, `e² = t p`. For `t = -1` it is
the cohomology of the projective plane blown up in one point, with `h` the class of a line and `e`
that of the exceptional curve.

## Main definitions

* `Published3.BlowUpRing t`: this algebra, as the type of the coordinates.
* `Published3.BlowUpRing.part t`: its grading. `Published3.BlowUpRing.partOf t m` is the one in
  which `h` and `e` have degree `m`.
* `Published3.BlowUpRing.deg t`: the coordinate of degree two.
-/

noncomputable section

namespace Published3

/-- The algebra with the basis `1`, `h`, `e`, `p`, by coordinates. -/
def BlowUpRing (_ : ℝ) : Type := Fin 4 → ℝ
deriving AddCommGroup, Module ℝ

namespace BlowUpRing

variable {t : ℝ}

/-- The coordinates of an element. -/
def coord : BlowUpRing t →ₗ[ℝ] Fin 4 → ℝ where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The element with given coordinates. -/
def mk (x : Fin 4 → ℝ) : BlowUpRing t := x

@[simp] theorem coord_mk (x : Fin 4 → ℝ) : coord (mk x : BlowUpRing t) = x := rfl

theorem ext_coord {x y : BlowUpRing t} (h : ∀ i, coord x i = coord y i) : x = y := funext h

instance : Mul (BlowUpRing t) :=
  ⟨fun x y => mk ![coord x 0 * coord y 0, coord x 0 * coord y 1 + coord y 0 * coord x 1,
    coord x 0 * coord y 2 + coord y 0 * coord x 2, coord x 0 * coord y 3 + coord y 0 * coord x 3 +
      coord x 1 * coord y 1 + t * coord x 2 * coord y 2]⟩

instance : One (BlowUpRing t) := ⟨mk ![1, 0, 0, 0]⟩

theorem coord_one : coord (1 : BlowUpRing t) = ![1, 0, 0, 0] := rfl

theorem coord_mul (x y : BlowUpRing t) : coord (x * y) = ![coord x 0 * coord y 0,
    coord x 0 * coord y 1 + coord y 0 * coord x 1, coord x 0 * coord y 2 + coord y 0 * coord x 2,
    coord x 0 * coord y 3 + coord y 0 * coord x 3 + coord x 1 * coord y 1 +
      t * coord x 2 * coord y 2] := rfl

instance : CommRing (BlowUpRing t) :=
  { (inferInstance : AddCommGroup (BlowUpRing t)), (inferInstance : Mul (BlowUpRing t)),
    (inferInstance : One (BlowUpRing t)) with
    mul_comm := fun x y => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul] <;> ring
    mul_assoc := fun x y z => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul] <;> ring
    left_distrib := fun x y z => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul] <;> ring
    right_distrib := fun x y z => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul] <;> ring
    zero_mul := fun x => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul]
    mul_zero := fun x => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul]
    one_mul := fun x => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul, coord_one]
    mul_one := fun x => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul, coord_one] }

instance : Algebra ℝ (BlowUpRing t) :=
  Algebra.ofModule (fun r x y => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul] <;> ring)
    fun r x y => ext_coord fun i => by
      fin_cases i <;> simp [coord_mul] <;> ring

/-- The degrees of the basis vectors, if `h` and `e` have degree `m`. -/
def degree (m : ℕ) : Fin 4 → ℕ := ![0, m, m, 2 * m]

variable {m : ℕ}

variable (t m) in
/-- The grading with `h` and `e` in degree `m`: the vectors whose coordinates of other degrees
vanish. -/
def partOf (i : ℕ) : Submodule ℝ (BlowUpRing t) where
  carrier := {x | ∀ j, degree m j ≠ i → coord x j = 0}
  add_mem' hx hy j hj := by rw [map_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
  zero_mem' j _ := rfl
  smul_mem' r x hx j hj := by rw [map_smul, Pi.smul_apply, hx j hj, smul_zero]

variable (m) in
/-- The component of degree `i`. -/
def component (i : ℕ) : BlowUpRing t →ₗ[ℝ] partOf t m i where
  toFun x := ⟨mk fun j => if degree m j = i then coord x j else 0, fun j hj => if_neg hj⟩
  map_add' x y := Subtype.ext (ext_coord fun j => by
    simp only [coord_mk, map_add, Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp)
  map_smul' r x := Subtype.ext (ext_coord fun j => by
    simp only [coord_mk, map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp)

theorem coord_component (i : ℕ) (x : BlowUpRing t) (j : Fin 4) :
    coord (component m i x : BlowUpRing t) j = if degree m j = i then coord x j else 0 := rfl

instance : SetLike.GradedMonoid (partOf t m) where
  one_mem j hj := by fin_cases j <;> simp_all [degree, coord_one]
  mul_mem i k x y hx hy j hj := by
    have key : ∀ a b : Fin 4, degree m a + degree m b = degree m j → coord x a * coord y b = 0 :=
      fun a b hab => by
        by_cases ha : degree m a = i
        · rw [hy b (by omega), mul_zero]
        · rw [hx a ha, zero_mul]
    fin_cases j
    · simpa [coord_mul] using key 0 0 rfl
    · simpa [coord_mul, mul_comm (coord y 0)] using
        congrArg₂ (· + ·) (key 0 1 (by simp [degree])) (key 1 0 rfl)
    · simpa [coord_mul, mul_comm (coord y 0)] using
        congrArg₂ (· + ·) (key 0 2 (by simp [degree])) (key 2 0 rfl)
    · change coord x 0 * coord y 3 + coord y 0 * coord x 3 + coord x 1 * coord y 1 +
        t * coord x 2 * coord y 2 = 0
      linear_combination key 0 3 (by simp [degree]) + key 3 0 rfl +
        key 1 1 (by simp [degree, two_mul]) + t * key 2 2 (by simp [degree, two_mul])

theorem degree_lt (j : Fin 4) : degree m j < 2 * m + 1 := by
  fin_cases j <;> simp [degree] <;> omega

theorem sum_component (x : BlowUpRing t) :
    ∑ i ∈ Finset.range (2 * m + 1), (component m i x : BlowUpRing t) = x := ext_coord fun j => by
  rw [map_sum, Finset.sum_apply]
  simp only [coord_component]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (degree_lt j))]

theorem component_of_mem {i k : ℕ} {x : BlowUpRing t} (hx : x ∈ partOf t m k) :
    (component m i x : BlowUpRing t) = if i = k then x else 0 := ext_coord fun j => by
  rw [coord_component]
  by_cases hj : degree m j = k
  · by_cases hi : i = k
    · rw [if_pos (hj.trans hi.symm), if_pos hi]
    · rw [if_neg fun h => hi (h.symm.trans hj), if_neg hi, map_zero, Pi.zero_apply]
  · rw [hx j hj, ite_self]
    split_ifs
    · exact (hx j hj).symm
    · rfl

theorem eq_zero_of_mem {k : ℕ} (hk : 2 * m + 1 ≤ k) {x : BlowUpRing t} (hx : x ∈ partOf t m k) :
    x = 0 :=
  ext_coord fun j => hx j ((degree_lt j).trans_le hk).ne

instance : GradedAlgebra (partOf t m) :=
  { (inferInstance : SetLike.GradedMonoid (partOf t m)),
    DirectSum.Decomposition.ofLinearMap (partOf t m)
      (∑ i ∈ Finset.range (2 * m + 1), DirectSum.lof ℝ ℕ (fun i => partOf t m i) i ∘ₗ component m i)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply,
          DirectSum.coeLinearMap_lof, sum_component])
      (DirectSum.linearMap_ext ℝ fun k => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply,
          DirectSum.coeLinearMap_lof]
        have h (i : ℕ) (hi : i ≠ k) : component m i x.1 = 0 :=
          Subtype.ext ((component_of_mem x.2).trans (if_neg hi))
        have h' : component m k x.1 = x := Subtype.ext ((component_of_mem x.2).trans (if_pos rfl))
        rw [Finset.sum_eq_single k (fun i _ hi => by rw [h i hi, map_zero]) fun hk => ?_, h']
        rw [h', show x = 0 from Subtype.ext (eq_zero_of_mem (by simpa using hk) x.2),
          map_zero]) with }

variable (t) in
/-- The grading with `h` and `e` in degree one. -/
abbrev part : ℕ → Submodule ℝ (BlowUpRing t) := partOf t 1

variable (t) in
/-- The coordinate of degree two, the degree map. -/
def deg : BlowUpRing t →ₗ[ℝ] ℝ := LinearMap.proj 3 ∘ₗ coord

theorem deg_apply (x : BlowUpRing t) : deg t x = coord x 3 := rfl

theorem deg_mul (x y : BlowUpRing t) : deg t (x * y) = coord x 0 * coord y 3 +
    coord y 0 * coord x 3 + coord x 1 * coord y 1 + t * coord x 2 * coord y 2 := rfl

/-- The pairing is perfect if the form on the part generated by `h` and `e` is nondegenerate. -/
theorem eq_zero_of_deg_mul (ht : t ≠ 0) {x : BlowUpRing t} (hx : ∀ y, deg t (x * y) = 0) : x = 0 :=
  ext_coord fun j => by
    have h0 := hx (mk ![0, 0, 0, 1])
    have h1 := hx (mk ![0, 1, 0, 0])
    have h2 := hx (mk ![0, 0, 1, 0])
    have h3 := hx (mk ![1, 0, 0, 0])
    fin_cases j <;> simp_all [deg_mul]

theorem eq_smul_one {x : BlowUpRing t} (hx : x ∈ part t 0) : x = coord x 0 • 1 :=
  ext_coord fun j => by
    have h := hx j
    fin_cases j <;> simp_all [degree, coord_one]

theorem eq_of_deg {x y : BlowUpRing t} (hx : x ∈ part t 2) (hy : y ∈ part t 2)
    (h : deg t x = deg t y) : x = y :=
  ext_coord fun j => by
    have h1 := hx j
    have h2 := hy j
    fin_cases j <;> simp_all [degree, deg_apply]

instance : FiniteDimensional ℝ (BlowUpRing t) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin 4 → ℝ))

instance : Nontrivial (BlowUpRing t) := inferInstanceAs (Nontrivial (Fin 4 → ℝ))

/-- The algebra is generated by its elements of degree one. -/
theorem adjoin_part_one : Algebra.adjoin ℝ (part t 1 : Set (BlowUpRing t)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : (mk ![0, 1, 0, 0] : BlowUpRing t) ∈ Algebra.adjoin ℝ
      (part t 1 : Set (BlowUpRing t)) :=
    Algebra.subset_adjoin fun j hj => by fin_cases j <;> simp_all [degree]
  have h2 : (mk ![0, 0, 1, 0] : BlowUpRing t) ∈ Algebra.adjoin ℝ
      (part t 1 : Set (BlowUpRing t)) :=
    Algebra.subset_adjoin fun j hj => by fin_cases j <;> simp_all [degree]
  have hx : x = coord x 0 • 1 + coord x 1 • mk ![0, 1, 0, 0] + coord x 2 • mk ![0, 0, 1, 0] +
      coord x 3 • (mk ![0, 1, 0, 0] * mk ![0, 1, 0, 0]) := ext_coord fun j => by
    fin_cases j <;> simp [coord_mul, coord_one]
  rw [hx]
  exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _ h1 _)) (Subalgebra.smul_mem _ h2 _))
    (Subalgebra.smul_mem _ (mul_mem h1 h1) _)

variable (t) in
/-- The classes `a h + b e` with `|b| < a`, an open cone in degree one. -/
def cone : Set (BlowUpRing t) := {x | x ∈ part t 1 ∧ |coord x 2| < coord x 1}

/-- The class `h` of a line. -/
def line : BlowUpRing t := mk ![0, 1, 0, 0]

theorem mem_line : (line : BlowUpRing t) ∈ part t 1 := fun j hj => by
  fin_cases j <;> simp_all [degree, line]

theorem line_notMem_bot : (line : BlowUpRing t) ∉ (⊥ : Subalgebra ℝ (BlowUpRing t)) := fun h => by
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h
  rw [Algebra.algebraMap_eq_smul_one] at hr
  simpa [coord_one, line] using congrFun (congrArg coord hr) 1

/-- The product of the class of a line and a class of the cone is positive. -/
theorem deg_line_mul_pos {x : BlowUpRing t} (hx : x ∈ cone t) : 0 < deg t (line * x) := by
  have h : 0 < coord x 1 := (abs_nonneg _).trans_lt hx.2
  simpa [deg_mul, line] using h

/-- For `t = -1` the product of two classes of the cone is positive. -/
theorem deg_mul_pos {x y : BlowUpRing (-1)} (hx : x ∈ cone (-1)) (hy : y ∈ cone (-1)) :
    0 < deg (-1) (x * y) := by
  have h := mul_lt_mul'' hx.2 hy.2 (abs_nonneg _) (abs_nonneg _)
  have h' := (le_abs_self (coord x 2 * coord y 2)).trans_eq (abs_mul _ _)
  have hx0 := hx.1 0 (by decide)
  have hy0 := hy.1 0 (by decide)
  rw [deg_mul, hx0, hy0]
  linarith

/-- For `t = -1` the square of a class of degree one that is orthogonal to the cone is negative. -/
theorem deg_sq_neg {x y : BlowUpRing (-1)} (hx : x ∈ cone (-1)) (hy : y ∈ part (-1) 1)
    (h : x * y = 0) (hy' : y ≠ 0) : deg (-1) (y * y) < 0 := by
  have hx0 := hx.1 0 (by decide)
  have hy0 := hy 0 (by decide)
  have hy3 := hy 3 (by decide)
  have h3 := congrArg (deg (-1)) h
  rw [deg_mul, hx0, hy0, map_zero] at h3
  rw [deg_mul, hy0]
  have h1 : 0 < coord x 1 := (abs_nonneg _).trans_lt hx.2
  have h2 := sq_lt_sq.2 (hx.2.trans_eq (abs_of_pos h1).symm)
  have hy2 : coord y 2 ≠ 0 := fun h2 => by
    have hy1 : coord y 1 = 0 := by
      rw [h2] at h3
      simpa [h1.ne'] using h3
    exact hy' (ext_coord fun j => by fin_cases j <;> simp [hy0, hy1, h2, hy3])
  have h4 : 0 < coord y 2 ^ 2 := by positivity
  have h5 : coord x 1 ^ 2 * coord y 1 ^ 2 = coord x 2 ^ 2 * coord y 2 ^ 2 := by
    linear_combination (coord x 1 * coord y 1 + coord x 2 * coord y 2) * h3
  have h6 : coord x 1 ^ 2 * (coord y 1 ^ 2 - coord y 2 ^ 2) < 0 := by nlinarith
  nlinarith [pow_pos h1 2]

end BlowUpRing

end Published3
