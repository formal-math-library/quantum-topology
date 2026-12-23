/-
The solid torus around a cable curve: the two model pieces of the complement of the curve.
-/
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Homotopy.Equiv

/-!
# The model of a solid torus around a cable curve

In the solid torus `Circle × ℂ` the curve of type `(p, q)` is the set of the pairs `(z, w)` with
`‖w‖ = 1` and `w ^ q = z ^ p`.  The pairs with `w ^ q = ‖w‖ ^ q z ^ p` are the fins over the
curve.  A solid torus of radius `3` without the part of the fins of radius at least `1` deforms
onto the core, and the part off all fins deforms onto a circle that runs parallel to the curve.

* `Knot.CableModel.innerHomotopyEquiv`, `Knot.CableModel.offHomotopyEquiv`: the two deformations.
-/

open Set Topology unitInterval

namespace Knot.CableModel

/-- The fins over the curve of type `(p, q)`: the pairs `(z, w)` with `w ^ q = ‖w‖ ^ q z ^ p`. -/
def IsDir (p q : ℤ) (m : Circle × ℂ) : Prop :=
  m.2 ^ q = ((‖m.2‖ : ℝ) : ℂ) ^ q * (m.1 : ℂ) ^ p

variable {p q : ℤ}

/-- The core lies in the fins. -/
theorem isDir_zero (hq : 0 < q) (z : Circle) : IsDir p q (z, 0) := by
  simp [IsDir, zero_zpow q hq.ne']

/-- Multiplying the disc coordinate by a positive number preserves the fins. -/
theorem isDir_smul_iff {c : ℝ} (hc : 0 < c) (z : Circle) (w : ℂ) :
    IsDir p q (z, (c : ℂ) * w) ↔ IsDir p q (z, w) := by
  have h : (c : ℂ) ^ q ≠ 0 := zpow_ne_zero q (by exact_mod_cast hc.ne')
  simp only [IsDir]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul, mul_zpow,
    mul_zpow, mul_assoc]
  exact ⟨mul_left_cancel₀ h, congrArg _⟩

/-- A positive multiple of a point of the unit circle lies in the fins exactly when the point
satisfies the equation of the curve. -/
theorem isDir_mul_coe_iff {c : ℝ} (hc : 0 < c) (z u : Circle) :
    IsDir p q (z, (c : ℂ) * u) ↔ u ^ q = z ^ p := by
  rw [isDir_smul_iff hc]
  simp only [IsDir, Circle.norm_coe, Complex.ofReal_one, one_zpow, one_mul]
  rw [← Circle.coe_zpow, ← Circle.coe_zpow]
  exact ⟨fun h => Circle.ext h, fun h => congrArg Subtype.val h⟩

/-- The direction of the disc coordinate of a point off the fins does not satisfy the equation
of the curve. -/
theorem unitVector_zpow_ne {m : Circle × ℂ} (h : ¬ IsDir p q m) (hw : m.2 ≠ 0) :
    Circle.unitVector m.2 hw ^ q ≠ m.1 ^ p := by
  intro he
  have h1 := (isDir_mul_coe_iff (p := p) (q := q) (norm_pos_iff.2 hw) m.1
    (Circle.unitVector m.2 hw)).2 he
  rw [← Circle.norm_mul_unitVector m.2 hw] at h1
  exact h h1

/-- The two identities behind the parameter of a point off the fins: if `a ^ q = d ^ q z ^ (-p)`
and `u p + v q = 1`, then `b = z ^ v d ^ u a ^ (-u)` has `b ^ q = z` and `a b ^ p = d`. -/
theorem parameter_identities {G : Type*} [CommGroup G] {z d a : G} {u v : ℤ}
    (h : a ^ q = d ^ q * z ^ (-p)) (huv : u * p + v * q = 1) :
    (z ^ v * d ^ u * a ^ (-u)) ^ q = z ∧ a * (z ^ v * d ^ u * a ^ (-u)) ^ p = d := by
  have hA : q • Additive.ofMul a = q • Additive.ofMul d + (-p) • Additive.ofMul z := by
    rw [← ofMul_zpow, h, ofMul_mul, ofMul_zpow, ofMul_zpow]
  have hone : ∀ X : Additive G, (u * p + v * q) • X = X := fun X => by rw [huv, one_zsmul]
  constructor <;> apply Additive.ofMul.injective
  · simp only [ofMul_zpow, ofMul_mul]
    linear_combination (norm := module) (-u) • hA + hone (Additive.ofMul z)
  · simp only [ofMul_zpow, ofMul_mul]
    linear_combination (norm := module)
      v • hA + hone (Additive.ofMul d) - hone (Additive.ofMul a)

/-- The set of the fins is closed. -/
theorem isClosed_isDir (hq : 0 < q) : IsClosed {m : Circle × ℂ | IsDir p q m} := by
  refine isClosed_eq (continuous_snd.zpow₀ q fun _ => Or.inr hq.le) (Continuous.mul ?_ ?_)
  · exact (Complex.continuous_ofReal.comp continuous_snd.norm).zpow₀ q fun _ => Or.inr hq.le
  · exact (continuous_subtype_val.comp continuous_fst).zpow₀ p
      fun m => Or.inl (Circle.coe_ne_zero m.1)

/-- The inner piece of the model: the points of radius less than `3` that are not on the part of
the fins of radius at least `1`. -/
def inner (p q : ℤ) : Set (Circle × ℂ) := {m | ‖m.2‖ < 3 ∧ (IsDir p q m → ‖m.2‖ < 1)}

/-- The points of the model of radius less than `3` off all fins. -/
def offFins (p q : ℤ) : Set (Circle × ℂ) := {m | ‖m.2‖ < 3 ∧ ¬ IsDir p q m}

/-- The inner piece of the model is open. -/
theorem isOpen_inner (hq : 0 < q) : IsOpen (inner p q) := by
  have h : inner p q = {m : Circle × ℂ | ‖m.2‖ < 3} ∩
      ({m : Circle × ℂ | IsDir p q m}ᶜ ∪ {m : Circle × ℂ | ‖m.2‖ < 1}) := by
    ext m
    simp [inner, imp_iff_not_or]
  rw [h]
  exact (isOpen_lt continuous_snd.norm continuous_const).inter
    ((isClosed_isDir hq).isOpen_compl.union (isOpen_lt continuous_snd.norm continuous_const))

/-- The part off the fins is in the inner piece. -/
theorem offFins_subset_inner : offFins p q ⊆ inner p q :=
  fun _ hm => ⟨hm.1, fun h => absurd h hm.2⟩

/-- A point off the fins is off the core. -/
theorem snd_ne_zero (hq : 0 < q) {m : Circle × ℂ} (hm : m ∈ offFins p q) : m.2 ≠ 0 := by
  intro h
  apply hm.2
  have : m = (m.1, 0) := Prod.ext rfl h
  rw [this]
  exact isDir_zero hq m.1

/-- Shrinking the disc coordinate preserves the inner piece. -/
theorem shrink_mem_inner {m : Circle × ℂ} (hm : m ∈ inner p q) (τ : I) :
    (m.1, ((τ : ℝ) : ℂ) * m.2) ∈ inner p q := by
  have hn : ‖((τ : ℝ) : ℂ) * m.2‖ ≤ ‖m.2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg τ.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) τ.2.2
  refine ⟨lt_of_le_of_lt hn hm.1, fun h => ?_⟩
  rcases eq_or_lt_of_le τ.2.1 with h0 | h0
  · simp [← h0]
  · exact lt_of_le_of_lt hn (hm.2 ((isDir_smul_iff h0 _ _).1 h))

/-- The deformation of the inner piece onto the core. -/
noncomputable def innerHomotopyEquiv (p q : ℤ) :
    ContinuousMap.HomotopyEquiv ↥(inner p q) Circle where
  toFun := ⟨fun m => m.1.1, continuous_fst.comp continuous_subtype_val⟩
  invFun := ⟨fun z => ⟨(z, 0), by simp [inner]⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) fun z => by simp [inner]⟩
  left_inv :=
    ⟨{ toFun := fun x => ⟨(x.2.1.1, ((x.1 : ℝ) : ℂ) * x.2.1.2), shrink_mem_inner x.2.2 x.1⟩
       continuous_toFun := Continuous.subtype_mk (by fun_prop) _
       map_zero_left := fun m => by
         apply Subtype.ext
         show (m.1.1, (((0 : I) : ℝ) : ℂ) * m.1.2) = (m.1.1, 0)
         simp
       map_one_left := fun m => by
         apply Subtype.ext
         show (m.1.1, (((1 : I) : ℝ) : ℂ) * m.1.2) = m.1
         simp }⟩
  right_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id Circle)

/-! ### Off the fins -/

/-- The point of radius `ρ` at the parameter `s` of the curve, turned in the disc by the
fraction `ν` of the angle between neighbouring fins. -/
noncomputable def point (p q : ℤ) (ρ ν : ℝ) (s : Circle) : Circle × ℂ :=
  (s ^ q, (ρ : ℂ) * ((Circle.exp (2 * Real.pi * ν / q) * s ^ p : Circle) : ℂ))

/-- The norm of the disc coordinate of `Knot.CableModel.point`. -/
theorem norm_snd_point {ρ : ℝ} (hρ : 0 ≤ ρ) (ν : ℝ) (s : Circle) :
    ‖(point p q ρ ν s).2‖ = ρ := by
  show ‖(ρ : ℂ) * _‖ = ρ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, Circle.norm_coe, mul_one]

/-- For `0 < ν < 1` the point is off the fins. -/
theorem point_mem_offFins (hq : 0 < q) {ρ ν : ℝ} (hρ : 0 < ρ) (hρ3 : ρ < 3) (hν : 0 < ν)
    (hν1 : ν < 1) (s : Circle) : point p q ρ ν s ∈ offFins p q := by
  refine ⟨by rwa [norm_snd_point hρ.le], fun h => ?_⟩
  have h1 := (isDir_mul_coe_iff hρ _ _).1 h
  rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm p q, mul_eq_right, ← Circle.exp_zsmul,
    zsmul_eq_mul] at h1
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [mul_div_cancel₀ _ hq'] at h1
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
  have hk' : ν = k := by
    have : (2 * Real.pi) * (ν - k) = 0 := by linear_combination hk
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  rw [hk'] at hν hν1
  have h2 : (0 : ℤ) < k := by exact_mod_cast hν
  have h3 : k < 1 := by exact_mod_cast hν1
  omega

/-- The direction of the disc coordinate, off the fins. -/
noncomputable def dirMap (p : ℤ) {q : ℤ} (hq : 0 < q) : C(↥(offFins p q), Circle) :=
  Circle.unitVectorMap (fun m => m.1.2) (continuous_snd.comp continuous_subtype_val)
    fun m => snd_ne_zero hq m.2

/-- The angle `w ^ q z ^ (-p)` between a point and the fins. -/
noncomputable def finAngle (p : ℤ) {q : ℤ} (hq : 0 < q) : C(↥(offFins p q), Circle) where
  toFun m := dirMap p hq m ^ q * m.1.1 ^ (-p)
  continuous_toFun := ((dirMap p hq).continuous.zpow q).mul
    ((continuous_fst.comp continuous_subtype_val).zpow (-p))

/-- The angle between a point off the fins and the fins is not trivial. -/
theorem finAngle_ne_one (hq : 0 < q) (m : ↥(offFins p q)) : finAngle p hq m ≠ 1 := by
  intro h
  have h1 : dirMap p hq m ^ q * m.1.1 ^ (-p) = 1 := h
  rw [zpow_neg, mul_inv_eq_one] at h1
  exact unitVector_zpow_ne m.2.2 (snd_ne_zero hq m.2) h1

/-- The point of the unit circle that is minus a point different from `1` is not `-1`. -/
theorem coe_mul_exp_pi_mem_slitPlane {x : Circle} (hx : x ≠ 1) :
    ((x * Circle.exp Real.pi : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => hx ?_, Circle.coe_ne_zero _⟩
  have h1 := Circle.exp_arg (x * Circle.exp Real.pi)
  rw [h] at h1
  exact mul_eq_right.1 h1.symm

/-- The fraction of the angle between neighbouring fins at which a point off the fins lies. -/
noncomputable def fraction (p : ℤ) {q : ℤ} (hq : 0 < q) : C(↥(offFins p q), ℝ) where
  toFun m := (Complex.arg ((finAngle p hq m * Circle.exp Real.pi : Circle) : ℂ) + Real.pi) /
    (2 * Real.pi)
  continuous_toFun := by
    refine Continuous.div_const (Continuous.add (continuous_iff_continuousAt.2 fun m => ?_)
      continuous_const) _
    have hc : Continuous fun m => ((finAngle p hq m * Circle.exp Real.pi : Circle) : ℂ) :=
      continuous_subtype_val.comp ((finAngle p hq).continuous.mul continuous_const)
    exact ContinuousAt.comp
      (f := fun m => ((finAngle p hq m * Circle.exp Real.pi : Circle) : ℂ))
      (Complex.continuousAt_arg (coe_mul_exp_pi_mem_slitPlane (finAngle_ne_one hq m)))
      hc.continuousAt

/-- The fraction lies strictly between `0` and `1`. -/
theorem fraction_mem (hq : 0 < q) (m : ↥(offFins p q)) :
    0 < fraction p hq m ∧ fraction p hq m < 1 := by
  set x := ((finAngle p hq m * Circle.exp Real.pi : Circle) : ℂ) with hx
  have h1 := Complex.neg_pi_lt_arg x
  have h2 : Complex.arg x < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi x)
    (Complex.mem_slitPlane_iff_arg.1
      (coe_mul_exp_pi_mem_slitPlane (finAngle_ne_one hq m))).1
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · exact div_pos (by linarith) hp
  · exact (div_lt_one hp).2 (by linarith)

/-- The fraction is the angle to the fins, in turns. -/
theorem exp_fraction (hq : 0 < q) (m : ↥(offFins p q)) :
    Circle.exp (2 * Real.pi * fraction p hq m) = finAngle p hq m := by
  show Circle.exp (2 * Real.pi *
    ((Complex.arg ((finAngle p hq m * Circle.exp Real.pi : Circle) : ℂ) + Real.pi) /
      (2 * Real.pi))) = _
  rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_add, Circle.exp_arg,
    mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]

/-- The parameter of the curve next to a point off the fins, for `u p + v q = 1`. -/
noncomputable def parameter (p : ℤ) {q : ℤ} (hq : 0 < q) (u v : ℤ) :
    C(↥(offFins p q), Circle) where
  toFun m := m.1.1 ^ v * dirMap p hq m ^ u *
    Circle.exp (-(2 * Real.pi * fraction p hq m / q * u))
  continuous_toFun := (((continuous_fst.comp continuous_subtype_val).zpow v).mul
    ((dirMap p hq).continuous.zpow u)).mul (Circle.exp.continuous.comp (by fun_prop))

/-- A point off the fins is given by its radius, its fraction and its parameter. -/
theorem point_parameter (hq : 0 < q) {u v : ℤ} (huv : u * p + v * q = 1) (m : ↥(offFins p q)) :
    point p q ‖m.1.2‖ (fraction p hq m) (parameter p hq u v m) = m.1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  set θ := 2 * Real.pi * fraction p hq m / q with hθ
  set z := m.1.1 with hz
  set d := dirMap p hq m with hd
  have hexp : Circle.exp θ ^ q = d ^ q * z ^ (-p) := by
    rw [← Circle.exp_zsmul, zsmul_eq_mul, hθ, mul_div_cancel₀ _ hq', exp_fraction]
    rfl
  have he : Circle.exp (-(θ * u)) = Circle.exp θ ^ (-u) := by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hs : parameter p hq u v m = z ^ v * d ^ u * Circle.exp θ ^ (-u) := by
    rw [← he]
    rfl
  obtain ⟨hfst, hsnd⟩ := parameter_identities hexp huv
  rw [← hs] at hfst hsnd
  refine Prod.ext hfst ?_
  show ((‖m.1.2‖ : ℝ) : ℂ) * ((Circle.exp θ * parameter p hq u v m ^ p : Circle) : ℂ) = m.1.2
  rw [hsnd]
  exact (Circle.norm_mul_unitVector _ (snd_ne_zero hq m.2)).symm

/-- The circle parallel to the curve, halfway between the fins at radius `2`. -/
noncomputable def middleCircle (p : ℤ) {q : ℤ} (hq : 0 < q) : C(Circle, ↥(offFins p q)) where
  toFun s := ⟨point p q 2 (1 / 2) s,
    point_mem_offFins hq two_pos (by norm_num) one_half_pos one_half_lt_one s⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_id.zpow q).prodMk (continuous_const.mul ?_)) _
    exact continuous_subtype_val.comp (continuous_const.mul (continuous_id.zpow p))

/-- The parameter of a point of the middle circle is its parameter on that circle. -/
theorem parameter_middleCircle (hq : 0 < q) {u v : ℤ} (huv : u * p + v * q = 1) (s : Circle) :
    parameter p hq u v (middleCircle p hq s) = s := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  set e := Circle.exp (2 * Real.pi * (1 / 2) / q) with he
  have hd : dirMap p hq (middleCircle p hq s) = e * s ^ p := by
    obtain ⟨hv', h⟩ := Circle.eq_unitVector (u := e * s ^ p) two_pos
      (v := (middleCircle p hq s).1.2) rfl
    exact h.symm
  have hz : (middleCircle p hq s).1.1 = s ^ q := rfl
  have hf : finAngle p hq (middleCircle p hq s) = Circle.exp Real.pi := by
    show dirMap p hq (middleCircle p hq s) ^ q * (s ^ q) ^ (-p) = _
    rw [hd, mul_zpow, mul_assoc, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show p * q + q * -p = 0 by ring, zpow_zero, mul_one, he, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ _ hq']
    congr 1
    ring
  have hν : fraction p hq (middleCircle p hq s) = 1 / 2 := by
    show (Complex.arg ((finAngle p hq (middleCircle p hq s) * Circle.exp Real.pi : Circle) : ℂ) +
      Real.pi) / (2 * Real.pi) = 1 / 2
    rw [hf, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, Circle.coe_one, Complex.arg_one,
      zero_add]
    field_simp
  show (middleCircle p hq s).1.1 ^ v * dirMap p hq (middleCircle p hq s) ^ u *
    Circle.exp (-(2 * Real.pi * fraction p hq (middleCircle p hq s) / q * u)) = s
  rw [hz, hd, hν, mul_zpow, ← zpow_mul, ← zpow_mul, he, ← Circle.exp_zsmul, zsmul_eq_mul,
    mul_left_comm, ← zpow_add, mul_assoc (Circle.exp _), mul_comm (s ^ _), ← mul_assoc,
    ← Circle.exp_add, mul_comm (u : ℝ), add_neg_cancel, Circle.exp_zero, one_mul,
    show q * v + p * u = 1 by linear_combination huv, zpow_one]

/-- The deformation of the part off the fins onto the middle circle. -/
noncomputable def offHomotopyEquiv (p : ℤ) {q : ℤ} (hq : 0 < q) (u v : ℤ)
    (huv : u * p + v * q = 1) : ContinuousMap.HomotopyEquiv ↥(offFins p q) Circle where
  toFun := parameter p hq u v
  invFun := middleCircle p hq
  left_inv := by
    let F : I × ↥(offFins p q) → Circle × ℂ := fun x =>
      point p q ((1 - (x.1 : ℝ)) * 2 + x.1 * ‖x.2.1.2‖)
        ((1 - (x.1 : ℝ)) * (1 / 2) + x.1 * fraction p hq x.2) (parameter p hq u v x.2)
    have hF : ∀ x, F x ∈ offFins p q := by
      intro x
      have h0 := x.1.2.1
      have h1 := x.1.2.2
      obtain ⟨g0, g1⟩ := fraction_mem hq x.2
      have hr : 0 < ‖x.2.1.2‖ := norm_pos_iff.2 (snd_ne_zero hq x.2.2)
      have hr3 := x.2.2.1
      rcases eq_or_lt_of_le h0 with h | h
      · apply point_mem_offFins hq <;> rw [← h] <;> norm_num
      · exact point_mem_offFins hq (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) _
    have hFc : Continuous F := by
      have hs : Continuous fun x : I × ↥(offFins p q) => parameter p hq u v x.2 :=
        (parameter p hq u v).continuous.comp continuous_snd
      have hν : Continuous fun x : I × ↥(offFins p q) => fraction p hq x.2 :=
        (fraction p hq).continuous.comp continuous_snd
      refine (hs.zpow q).prodMk (Continuous.mul (Complex.continuous_ofReal.comp (by fun_prop))
        (continuous_subtype_val.comp (Continuous.mul (Circle.exp.continuous.comp (by fun_prop))
          (hs.zpow p))))
    exact ⟨{
      toFun := fun x => ⟨F x, hF x⟩
      continuous_toFun := hFc.subtype_mk hF
      map_zero_left := fun m => by
        apply Subtype.ext
        show point p q ((1 - ((0 : I) : ℝ)) * 2 + ((0 : I) : ℝ) * ‖m.1.2‖)
          ((1 - ((0 : I) : ℝ)) * (1 / 2) + ((0 : I) : ℝ) * fraction p hq m)
          (parameter p hq u v m) = point p q 2 (1 / 2) (parameter p hq u v m)
        simp
      map_one_left := fun m => by
        apply Subtype.ext
        show point p q ((1 - ((1 : I) : ℝ)) * 2 + ((1 : I) : ℝ) * ‖m.1.2‖)
          ((1 - ((1 : I) : ℝ)) * (1 / 2) + ((1 : I) : ℝ) * fraction p hq m)
          (parameter p hq u v m) = m.1
        simpa using point_parameter hq huv m }⟩
  right_inv := by
    have h : (parameter p hq u v).comp (middleCircle p hq) = ContinuousMap.id Circle :=
      ContinuousMap.ext fun s => parameter_middleCircle hq huv s
    rw [h]

end Knot.CableModel
