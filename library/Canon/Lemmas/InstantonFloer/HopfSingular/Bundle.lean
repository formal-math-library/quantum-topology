/-
The singular flat bundle of two functions without common zeros, on the doubled space.
-/
import Canon.Lemmas.InstantonFloer.HopfSingular.Cover
import Canon.Lemmas.Topology.FiberBundle.PotentialBundle

/-!
# The singular flat bundle of two functions without common zeros

Let `z₀` and `z₁` be two continuous complex functions without common zeros on a space `Y`.  Off
their zeros the flat `SO(3)` bundle with the half-turn about the first axis as its holonomy when
the direction of `z₀` turns once, and the half-turn about the second axis when the direction of
`z₁` turns once, is glued from frames that are determined by square roots of the two directions.
Turned back along the loops round the zeros of `z i` by half the angle of `z i`, either way, the
frames extend over the two sheets of the double cover: this is the bundle on the doubled space.

* `Coordinates.pot i w`: the frame over `Coordinates.baseSet i w`, in terms of the frame of the
  square roots `InstantonFloer.HopfSingular.half`.
* `Coordinates.pot_inv_mul_pot_of_ne`, `Coordinates.pot_inv_mul_pot_of_eq_neg`: the changes of
  frames.
* `Coordinates.potentials`, `Coordinates.bundle`: the bundle on the doubled space.
-/

open Set Topology Filter

noncomputable section

namespace InstantonFloer.HopfSingular

/-- The rotations about the first axis by an angle `0` or `π` and their conjugates by the exchange
of the axes commute. -/
theorem exchange_conj_mul_comm {a b : Circle} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    exchange * axisRotation a * exchange * axisRotation b =
      axisRotation b * (exchange * axisRotation a * exchange) := by
  rcases ha with rfl | rfl
  · rw [axisRotation_one, mul_one, exchange_mul_exchange, one_mul, mul_one]
  · rcases hb with rfl | rfl
    · rw [axisRotation_one, mul_one, one_mul]
    · have h := axisRotation_mul_halfTurn (-1)
      rw [axisRotation_neg_one, exchange_mul_rotationPi_mul_exchange, ← axisRotation_neg_one, h]
      simp

namespace Coordinates

variable {Y : Type} [TopologicalSpace Y] {K : Set Y} (Z : Coordinates K)

/-- The rotation that brings the first axis to the axis of the holonomy round the zeros of
`z i`. -/
def turn (i : Bool) : SO3 :=
  if i then exchange else 1

/-- The frame over the part `Coordinates.baseSet i w` of the doubled space. -/
def pot (i : Bool) (w : Circle) (y : Y) : SO3 :=
  turn i * (exchange * axisRotation (Z.sheet i w y * (half (phase (Z.z (!i) y)))⁻¹) * exchange) *
    (axisRotation (half (phase (Z.z i y))))⁻¹

/-- The quotient of two square roots of a point of the circle is `1` or `-1`. -/
theorem _root_.InstantonFloer.HopfSingular.mul_inv_eq_one_or {a b : Circle} (h : a ^ 2 = b ^ 2) :
    a * b⁻¹ = 1 ∨ a * b⁻¹ = -1 := by
  rcases eq_or_eq_neg_of_sq_eq h with rfl | rfl
  · exact Or.inl (mul_inv_cancel _)
  · exact Or.inr (by rw [neg_mul, mul_inv_cancel])

/-- The quotient of the square root on the side of `w` and the other square root is `1` or `-1`. -/
theorem sheet_mul_inv {i : Bool} {w : Circle} {y : Y} (h : y ∈ Z.openSet i w) :
    Z.sheet i w y * (half (phase (Z.z (!i) y)))⁻¹ = 1 ∨
      Z.sheet i w y * (half (phase (Z.z (!i) y)))⁻¹ = -1 :=
  mul_inv_eq_one_or (by rw [Z.sheet_sq h, half_sq])

/-- The change of frames between the zeros of `z₀` and those of `z₁`. -/
theorem pot_inv_mul_pot_false_true {w w' : Circle} {y : Y} (h : y ∈ Z.openSet false w)
    (h' : y ∈ Z.openSet true w') :
    (Z.pot false w y)⁻¹ * Z.pot true w' y =
      axisRotation (Z.sheet true w' y) * exchange * (axisRotation (Z.sheet false w y))⁻¹ := by
  have hX : exchange⁻¹ = exchange := inv_eq_of_mul_eq_one_left exchange_mul_exchange
  set r := Z.sheet false w y
  set r' := Z.sheet true w' y
  set s := half (phase (Z.z (!false) y)) with hs
  set s' := half (phase (Z.z (!true) y)) with hs'
  have ha : r * s⁻¹ = 1 ∨ r * s⁻¹ = -1 := Z.sheet_mul_inv h
  have hb : r' * s'⁻¹ = 1 ∨ r' * s'⁻¹ = -1 := Z.sheet_mul_inv h'
  have ha' : (r * s⁻¹)⁻¹ = 1 ∨ (r * s⁻¹)⁻¹ = -1 := ha.imp (fun h => by rw [h, inv_one]) fun h => by
    rw [h, inv_neg, inv_one]
  have key := exchange_conj_mul_comm ha' hb
  have h1 : (Z.pot false w y)⁻¹ =
      axisRotation s' * (exchange * axisRotation (r * s⁻¹)⁻¹ * exchange) := by
    change (1 * (exchange * axisRotation (r * s⁻¹) * exchange) * (axisRotation s')⁻¹)⁻¹ = _
    rw [one_mul, mul_inv_rev, inv_inv, mul_inv_rev, mul_inv_rev, hX, axisRotation_inv,
      mul_assoc exchange]
  have h2 : Z.pot true w' y = axisRotation (r' * s'⁻¹) * exchange * (axisRotation s)⁻¹ := by
    change exchange * (exchange * axisRotation (r' * s'⁻¹) * exchange) * (axisRotation s)⁻¹ = _
    rw [mul_assoc exchange (axisRotation _), ← mul_assoc exchange exchange, exchange_mul_exchange,
      one_mul]
  calc (Z.pot false w y)⁻¹ * Z.pot true w' y
      = axisRotation s' * (exchange * axisRotation (r * s⁻¹)⁻¹ * exchange *
          axisRotation (r' * s'⁻¹)) * exchange * (axisRotation s)⁻¹ := by
        rw [h1, h2]
        group
    _ = axisRotation (s' * (r' * s'⁻¹)) * exchange * axisRotation ((r * s⁻¹)⁻¹ * s⁻¹) := by
        rw [key, axisRotation_mul s', axisRotation_mul _ s⁻¹, axisRotation_inv s]
        simp only [mul_assoc]
        rw [← mul_assoc exchange exchange, exchange_mul_exchange, one_mul]
    _ = _ := by
        rw [mul_inv_rev, inv_inv, mul_comm s r⁻¹, mul_inv_cancel_right, mul_comm s',
          inv_mul_cancel_right, axisRotation_inv]

/-- **The changes of frames between the zeros of different functions.** -/
theorem pot_inv_mul_pot_of_ne {i j : Bool} (hij : i ≠ j) {w w' : Circle} {y : Y}
    (h : y ∈ Z.openSet i w) (h' : y ∈ Z.openSet j w') :
    (Z.pot i w y)⁻¹ * Z.pot j w' y =
      axisRotation (Z.sheet j w' y) * exchange * (axisRotation (Z.sheet i w y))⁻¹ := by
  have hX : exchange⁻¹ = exchange := inv_eq_of_mul_eq_one_left exchange_mul_exchange
  cases i <;> cases j
  · exact absurd rfl hij
  · exact Z.pot_inv_mul_pot_false_true h h'
  · have key := congrArg (·⁻¹) (Z.pot_inv_mul_pot_false_true h' h)
    simpa [hX, mul_assoc] using key
  · exact absurd rfl hij

/-- Frames of the same sheet are equal. -/
theorem pot_eq_of_eq {i : Bool} {w w' : Circle} {y : Y} (h : Z.sheet i w' y = Z.sheet i w y) :
    Z.pot i w' y = Z.pot i w y := by
  rw [pot, pot, h]

/-- **The change of frames between the two sheets** over the zeros of a function is the clutching
map. -/
theorem pot_inv_mul_pot_of_eq_neg {i : Bool} {w w' : Circle} {y : Y}
    (h : Z.sheet i w' y = -Z.sheet i w y) :
    (Z.pot i w y)⁻¹ * Z.pot i w' y = clutchingMap (Z.z i y) := by
  have hX : exchange⁻¹ = exchange := inv_eq_of_mul_eq_one_left exchange_mul_exchange
  set s := half (phase (Z.z i y)) with hs
  set r := Z.sheet i w y * (half (phase (Z.z (!i) y)))⁻¹ with hr
  have h1 : Z.pot i w' y = turn i * (exchange * axisRotation r * exchange) *
      (exchange * axisRotation (-1) * exchange) * (axisRotation s)⁻¹ := by
    have h2 : Z.sheet i w' y * (half (phase (Z.z (!i) y)))⁻¹ = r * -1 := by
      rw [h, hr, mul_neg_one, neg_mul]
    rw [pot, h2, axisRotation_mul]
    simp only [mul_assoc]
    rw [← mul_assoc exchange exchange, exchange_mul_exchange, one_mul]
  have h3 : Z.pot i w y = turn i * (exchange * axisRotation r * exchange) * (axisRotation s)⁻¹ :=
    rfl
  have h4 : axisRotation s⁻¹ = (axisRotation s)⁻¹ := axisRotation_inv s
  rw [h1, h3, clutchingMap_eq_axisRotation_mul, ← half_sq (phase (Z.z i y)), ← hs, sq,
    axisRotation_mul s s, mul_assoc (axisRotation s) (axisRotation s), axisRotation_mul_halfTurn,
    axisRotation_neg_one, exchange_mul_rotationPi_mul_exchange, h4]
  group

/-- The frames have continuous changes. -/
theorem continuousOn_pot_inv_mul_pot (i j : Bool) (w w' : Circle) :
    ContinuousOn (fun q : Z.Double => (Z.pot i w q.proj)⁻¹ * Z.pot j w' q.proj)
      (Z.baseSet i w ∩ Z.baseSet j w') := by
  have hr : ∀ i w, ContinuousOn (fun q : Z.Double => Z.sheet i w q.proj) (Z.baseSet i w) :=
    fun i w => (Z.continuousOn_sheet i w).comp Z.continuous_proj.continuousOn
      fun q hq => Z.proj_mem_of_mem_baseSet hq
  by_cases hij : i = j
  · subst hij
    intro q hq
    have hqw := Z.proj_mem_of_mem_baseSet hq.1
    have hqw' := Z.proj_mem_of_mem_baseSet hq.2
    have hc : ContinuousOn (fun q : Z.Double => Z.sheet i w' q.proj * (Z.sheet i w q.proj)⁻¹)
        (Z.baseSet i w ∩ Z.baseSet i w') :=
      ((hr i w').mono inter_subset_right).mul ((hr i w).mono inter_subset_left).inv
    have hpm : ∀ q ∈ Z.baseSet i w ∩ Z.baseSet i w',
        Z.sheet i w' q.proj * (Z.sheet i w q.proj)⁻¹ = 1 ∨
          Z.sheet i w' q.proj * (Z.sheet i w q.proj)⁻¹ = -1 := fun q hq =>
      mul_inv_eq_one_or (by
        rw [Z.sheet_sq (Z.proj_mem_of_mem_baseSet hq.1),
          Z.sheet_sq (Z.proj_mem_of_mem_baseSet hq.2)])
    have h11 : (1 : Circle) ≠ -1 := fun h => Circle.neg_ne_self 1 h.symm
    rcases hpm q hq with h | h
    · have hev : ∀ᶠ q' in 𝓝[Z.baseSet i w ∩ Z.baseSet i w'] q,
          Z.sheet i w' q'.proj = Z.sheet i w q'.proj := by
        filter_upwards [(hc q hq).eventually_ne (h.trans_ne h11), self_mem_nhdsWithin] with q' h1 h2
        exact mul_inv_eq_one.1 ((hpm q' h2).resolve_right h1)
      refine (continuousWithinAt_const (b := (1 : SO3))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev] with q' h1
        rw [Z.pot_eq_of_eq h1, inv_mul_cancel]
      · rw [Z.pot_eq_of_eq (mul_inv_eq_one.1 h), inv_mul_cancel]
    · have hneg : ∀ q' : Z.Double, Z.sheet i w' q'.proj * (Z.sheet i w q'.proj)⁻¹ = -1 →
          Z.sheet i w' q'.proj = -Z.sheet i w q'.proj := fun q' h1 => by
        rw [mul_inv_eq_iff_eq_mul.1 h1, neg_one_mul]
      have hev : ∀ᶠ q' in 𝓝[Z.baseSet i w ∩ Z.baseSet i w'] q,
          Z.sheet i w' q'.proj = -Z.sheet i w q'.proj := by
        filter_upwards [(hc q hq).eventually_ne (h.trans_ne h11.symm), self_mem_nhdsWithin]
          with q' h1 h2
        exact hneg q' ((hpm q' h2).resolve_left h1)
      have hz : Z.z i q.proj ≠ 0 := by
        intro h0
        rcases q with ⟨y | e, hy⟩
        · exact hy y rfl ((Z.mem_iff y).2 ⟨i, h0⟩)
        · have h1 : e.1.2 = Z.sheet i w e.1.1 := hq.1.2
          have h2 : e.1.2 = Z.sheet i w' e.1.1 := hq.2.2
          exact Circle.neg_ne_self _ ((hneg _ h).symm.trans (h2.symm.trans h1))
      have hcl : ContinuousAt (fun q : Z.Double => clutchingMap (Z.z i q.proj)) q := by
        have h1 : ContinuousAt (fun q : Z.Double => phase (Z.z i q.proj)) q :=
          ContinuousAt.comp (f := fun q : Z.Double => Z.z i q.proj)
            (continuousOn_phase.continuousAt (isOpen_ne.mem_nhds hz))
            ((Z.continuous_z i).comp Z.continuous_proj).continuousAt
        simp only [clutchingMap_eq_axisRotation_mul]
        exact (axisRotation.continuous.continuousAt.comp h1).mul continuousAt_const
      refine hcl.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev] with q' h1
        exact Z.pot_inv_mul_pot_of_eq_neg h1
      · exact Z.pot_inv_mul_pot_of_eq_neg (hneg _ h)
  · refine ContinuousOn.congr (f := fun q : Z.Double => axisRotation (Z.sheet j w' q.proj) *
      exchange * axisRotation (Z.sheet i w q.proj)⁻¹) ?_ fun q hq => by
        dsimp only
        rw [axisRotation_inv]
        exact Z.pot_inv_mul_pot_of_ne hij (Z.proj_mem_of_mem_baseSet hq.1)
          (Z.proj_mem_of_mem_baseSet hq.2)
    exact ((axisRotation.continuous.comp_continuousOn ((hr j w').mono inter_subset_right)).mul
      continuousOn_const).mul
        (axisRotation.continuous.comp_continuousOn ((hr i w).mono inter_subset_left).inv)

/-- The frames on the open cover of the doubled space. -/
def potentials : PrincipalBundle.Potentials (Bool × Circle) Z.Double SO3 where
  baseSet k := Z.baseSet k.1 k.2
  isOpen_baseSet k := Z.isOpen_baseSet k.1 k.2
  exists_mem q := by
    obtain ⟨i, w, h⟩ := Z.exists_mem_baseSet q
    exact ⟨(i, w), h⟩
  pot k q := Z.pot k.1 k.2 q.proj
  continuousOn_quotient k l := Z.continuousOn_pot_inv_mul_pot k.1 l.1 k.2 l.2

/-- **The singular flat bundle** of the two functions on the doubled space. -/
def bundle : SO3Bundle Z.Double :=
  Z.potentials.bundle

end Coordinates

end InstantonFloer.HopfSingular
