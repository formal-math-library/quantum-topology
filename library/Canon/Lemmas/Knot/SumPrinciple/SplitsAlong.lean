/-
Cutting a knot along a sphere at two parameters.
-/
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.ChartNormalChange
import Canon.Lemmas.PlaneIsotopy.Bijective

/-!
# Cutting a knot along a sphere at two parameters

A sphere `S` that a knot `j` of `ℝ³` crosses exactly twice, at the parameters `a < b < a + 2π`,
cuts the knot into the arc `[a, b]` and the arc `[b, a + 2π]`.  Each arc is closed up by half of
a closing circle, the image of the unit circle under a framed chart of the sphere
(`Knot.IsFramedChart`), and the two closed-up knots have the knot as a connected sum.  This file
packages the statement "the two arcs have the types `X` and `Y`" as a relation
`Knot.SplitsAlong S j a b X Y` in which the knot keeps its own parametrisation, so that several
spheres cutting the same knot are compared through intervals of one parameter.

## Main definitions

* `Knot.IsCrossingReparam φ a b`: `φ` is an orientation-preserving change of parameter of closed
  curves that sends `π / 2` to `a` and `3π / 2` to `b`.
* `Knot.HasFramedSumPrinciple S`: closures along framed charts of `S` exist, and a knot with a
  framed chart is a connected sum of two knots to which its closures along every framed chart
  are isotopic.  Presented spheres have the sum principle.
* `Knot.SplitsAlong S j a b X Y`: the set `S` cuts the knot `j` at the parameters `a` and `b`
  into an arc `[a, b]` of type `X` and an arc `[b, a + 2π]` of type `Y`.

## Main statements

* `Knot.SplitsAlong.isConnectedSum`: the knot is a connected sum of the two types.
* `Knot.SplitsAlong.unique`: the two types are determined up to isotopy.
* `Knot.SplitsAlong.swap`, `Knot.SplitsAlong.add_two_pi`, `Knot.SplitsAlong.sub_two_pi`: the
  two arcs may be exchanged, and the parameters shifted by a period.
* `Knot.SplitsAlong.of_eqOn`: the type of the arc `[a, b]` only depends on the knot near that
  arc.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- The map `φ : ℝ → ℝ` is a *crossing reparametrisation* for the parameters `a` and `b`: it is
smooth with positive derivative, commutes with the shift by `2π` (so it lifts an
orientation-preserving diffeomorphism of the circle), and sends `π / 2` to `a` and `3π / 2` to
`b`.  Then `a < b < a + 2π`, and the parameters with `cos t ≤ 0` correspond to the interval
`[a, b]` and its translates by multiples of `2π`. -/
structure IsCrossingReparam (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The change of parameter is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The change of parameter has positive derivative. -/
  deriv_pos : ∀ t, 0 < deriv φ t
  /-- The change of parameter commutes with the shift by the period. -/
  add_two_pi : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi
  /-- The parameter `π / 2` is sent to `a`. -/
  apply_left : φ (Real.pi / 2) = a
  /-- The parameter `3π / 2` is sent to `b`. -/
  apply_right : φ (3 * Real.pi / 2) = b

namespace IsCrossingReparam

variable {φ : ℝ → ℝ} {a b : ℝ}

/-- A crossing reparametrisation is strictly increasing. -/
theorem strictMono (h : IsCrossingReparam φ a b) : StrictMono φ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- The first crossing parameter is smaller than the second. -/
theorem lt (h : IsCrossingReparam φ a b) : a < b := by
  rw [← h.apply_left, ← h.apply_right]
  exact h.strictMono (by linarith [Real.pi_pos])

/-- The second crossing parameter is smaller than the first one shifted by a period. -/
theorem lt_add (h : IsCrossingReparam φ a b) : b < a + 2 * Real.pi := by
  rw [← h.apply_left, ← h.apply_right, ← h.add_two_pi]
  exact h.strictMono (by linarith [Real.pi_pos])

/-- A crossing reparametrisation commutes with the shifts by integer multiples of the period. -/
theorem add_int_mul (h : IsCrossingReparam φ a b) (t : ℝ) (n : ℤ) :
    φ (t + n * (2 * Real.pi)) = φ t + n * (2 * Real.pi) :=
  Link.add_int_mul_two_pi_of_add_two_pi h.add_two_pi t n

/-- The parameters that a crossing reparametrisation sends to `a` or `b` modulo the period are
those with vanishing cosine. -/
theorem cos_eq_zero_of_apply_eq (h : IsCrossingReparam φ a b) {t : ℝ} {n : ℤ}
    (ht : φ t = a + n * (2 * Real.pi) ∨ φ t = b + n * (2 * Real.pi)) : Real.cos t = 0 := by
  rcases ht with ht | ht
  · have h1 : φ t = φ (Real.pi / 2 + n * (2 * Real.pi)) := by rw [h.add_int_mul, h.apply_left, ht]
    rw [h.strictMono.injective h1, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
  · have h1 : φ t = φ (3 * Real.pi / 2 + n * (2 * Real.pi)) := by
      rw [h.add_int_mul, h.apply_right, ht]
    rw [h.strictMono.injective h1, Real.cos_add_int_mul_two_pi]
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- A parameter with vanishing cosine is sent to `a` or to `b`, up to a multiple of the
period. -/
theorem exists_apply_eq_of_cos_eq_zero (h : IsCrossingReparam φ a b) {t : ℝ}
    (ht : Real.cos t = 0) :
    ∃ n : ℤ, φ t = a + n * (2 * Real.pi) ∨ φ t = b + n * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 ht
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
  · refine ⟨n, Or.inl ?_⟩
    have h1 : t = Real.pi / 2 + n * (2 * Real.pi) := by rw [hm]; push_cast; ring
    rw [h1, h.add_int_mul, h.apply_left]
  · refine ⟨n, Or.inr ?_⟩
    have h1 : t = 3 * Real.pi / 2 + n * (2 * Real.pi) := by rw [hm]; push_cast; ring
    rw [h1, h.add_int_mul, h.apply_right]

/-- The parameters with nonpositive cosine are sent into the translates of `[a, b]`. -/
theorem exists_mem_Icc_of_cos_nonpos (h : IsCrossingReparam φ a b) {t : ℝ}
    (ht : Real.cos t ≤ 0) :
    ∃ n : ℤ, φ t - n * (2 * Real.pi) ∈ Set.Icc a b := by
  -- write `t = s + n * 2π` with `s ∈ (-π/2, 3π/2]`
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t (-(Real.pi / 2))
  simp only [zsmul_eq_mul, Set.mem_Ioc] at hn
  set s := t + n * (2 * Real.pi) with hs
  have hcos : Real.cos s ≤ 0 := by rw [hs, Real.cos_add_int_mul_two_pi]; exact ht
  have hs1 : Real.pi / 2 ≤ s := by
    by_contra hlt
    have : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨hn.1, lt_of_not_ge hlt⟩
    linarith
  have hs2 : s ≤ 3 * Real.pi / 2 := by linarith [hn.2]
  refine ⟨-n, ?_⟩
  have h1 : φ t - ((-n : ℤ) : ℝ) * (2 * Real.pi) = φ s := by
    rw [hs, h.add_int_mul]; push_cast; ring
  rw [h1]
  exact ⟨by rw [← h.apply_left]; exact h.strictMono.monotone hs1,
    by rw [← h.apply_right]; exact h.strictMono.monotone hs2⟩

/-- A crossing reparametrisation is a bijection of the line. -/
theorem bijective (h : IsCrossingReparam φ a b) : Function.Bijective φ := by
  refine ⟨h.strictMono.injective, fun y => ?_⟩
  have hcont : Continuous φ := h.contDiff.continuous
  set n : ℤ := ⌊(y - φ 0) / (2 * Real.pi)⌋ with hn
  have h1 : φ (0 + n * (2 * Real.pi)) ≤ y := by
    rw [h.add_int_mul]
    have := Int.floor_le ((y - φ 0) / (2 * Real.pi))
    rw [le_div_iff₀ Real.two_pi_pos] at this
    linarith
  have h2 : y ≤ φ (0 + (n + 1 : ℤ) * (2 * Real.pi)) := by
    rw [h.add_int_mul]
    have := Int.lt_floor_add_one ((y - φ 0) / (2 * Real.pi))
    rw [div_lt_iff₀ Real.two_pi_pos] at this
    push_cast
    linarith
  have hle : (0 : ℝ) + n * (2 * Real.pi) ≤ 0 + (n + 1 : ℤ) * (2 * Real.pi) := by
    push_cast; linarith [Real.two_pi_pos]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

/-- A crossing reparametrisation has a smooth inverse with positive derivative that commutes
with the shift by the period. -/
theorem exists_inverse (h : IsCrossingReparam φ a b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧ (∀ t, φ (ψ t) = t) ∧ ∀ t, ψ (φ t) = t := by
  have hbij := h.bijective
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (h.contDiff.differentiable (by simp) x).hasDerivAt
  have hder : ∀ x, ∃ f' : ℝ ≃L[ℝ] ℝ, HasFDerivAt φ (f' : ℝ →L[ℝ] ℝ) x := fun x => by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ x) (h.deriv_pos x).ne'), ?_⟩
    have hE : ((ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv φ x) (h.deriv_pos x).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ x) := by
      ext
      simp
    rw [hE]
    exact (hd x).hasFDerivAt
  set e := Equiv.ofBijective φ hbij with he
  have hψ : ContDiff ℝ ∞ e.symm := PlaneIsotopy.contDiff_symm_of_bijective h.contDiff hbij hder
  have h1 : ∀ t, φ (e.symm t) = t := fun t => e.apply_symm_apply t
  have h2 : ∀ t, e.symm (φ t) = t := fun t => e.symm_apply_apply t
  refine ⟨e.symm, hψ, fun t => ?_, fun t => ?_, h1, h2⟩
  · have hψd : HasDerivAt e.symm (deriv e.symm t) t :=
      (hψ.differentiable (by simp) t).hasDerivAt
    have hcomp : HasDerivAt (fun s => φ (e.symm s)) (deriv φ (e.symm t) * deriv e.symm t) t :=
      (hd (e.symm t)).comp t hψd
    have hid : HasDerivAt (fun s => φ (e.symm s)) 1 t := by
      have : (fun s => φ (e.symm s)) = id := funext h1
      rw [this]
      exact hasDerivAt_id t
    have heq := hcomp.unique hid
    have hpos := h.deriv_pos (e.symm t)
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  · apply hbij.1
    rw [h1, h.add_two_pi, h1]

end IsCrossingReparam

/-- The half turn about the `z`-axis has determinant `1`. -/
theorem det_rotZ_pi : (rotZ Real.pi).det = 1 := by
  rw [EuclideanSpace.det_of_forall_apply_zero (rotZ Real.pi)
    (fun v hv => by rw [rotZ_pi]; simp [hv])]
  simp [rotZ_pi]

/-- The half turn about the `z`-axis moves the point of the unit circle with parameter `t` to the
point with parameter `t + π`. -/
theorem rotZ_pi_unknotCurve (t : ℝ) : rotZ Real.pi (unknotCurve t) = unknotCurve (t + Real.pi) := by
  rw [rotZ_pi]
  ext i
  fin_cases i <;> simp [unknotCurve, Real.cos_add_pi, Real.sin_add_pi]

/-- The set `S` of `ℝ³` has the *sum principle*: every knot `j` with a framed chart `τ` at `S`
has closures along `τ`, namely knots that follow `j` on one of the two arcs into which `S` cuts
it and the image under `τ` of the unit circle on the other; and such a knot is a connected sum of
two knots `K₁`, `K₂` to which the closures of all its reparametrisations that keep the first
crossing parameter, along all their framed charts, are isotopic. -/
def HasFramedSumPrinciple (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∀ (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), IsFramedChart S (j 0) τ →
      ∃ κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else τ (unknotCurve t)) ∧
          ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j 0 t) ∧
    ∀ (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (τ₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), IsFramedChart S (j 0) τ₀ →
      ∃ K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum K₁ K₂ j ∧
        ∀ (φ : ℝ → ℝ) (j' κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
          (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ φ →
          (∀ t, 0 < deriv φ t) → (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) →
          (∃ m : ℤ, φ (Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi)) →
          (∀ t, j' 0 t = j 0 (φ t)) → IsFramedChart S (j' 0) τ →
          (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j' 0 t else τ (unknotCurve t)) →
          (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j' 0 t) →
          κ₁.IsotopicB K₁ ∧ κ₂.IsotopicB K₂

/-- The set `S` *cuts the knot `j` at the parameters `a` and `b` into the types `X` and `Y`*:
after a change of parameter that moves `a` and `b` to `π / 2` and `3π / 2`, the knot has a framed
chart `τ` at `S`, so it meets `S` exactly at the parameters `a`, `b` and their translates by
multiples of `2π`; the arc `[a, b]` of the knot closed by half of the closing circle of `τ` is a
knot isotopic to `X`, and the arc `[b, a + 2π]` closed by the other half is a knot isotopic to
`Y`. -/
def SplitsAlong (S : Set (EuclideanSpace ℝ (Fin 3)))
    (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ)
    (X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ (φ : ℝ → ℝ) (j' κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsCrossingReparam φ a b ∧ (∀ t, j' 0 t = j 0 (φ t)) ∧ IsFramedChart S (j' 0) τ ∧
      (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j' 0 t else τ (unknotCurve t)) ∧
      (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j' 0 t) ∧
      κ₁.IsotopicB X ∧ κ₂.IsotopicB Y

namespace SplitsAlong

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {j X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}

/-- The first cutting parameter is smaller than the second. -/
theorem lt (h : SplitsAlong S j a b X Y) : a < b := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, -⟩ := h
  exact hφ.lt

/-- The second cutting parameter is smaller than the first one shifted by a period. -/
theorem lt_add (h : SplitsAlong S j a b X Y) : b < a + 2 * Real.pi := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, -⟩ := h
  exact hφ.lt_add

/-- The knot meets the set only at the two cutting parameters and their translates by multiples
of the period. -/
theorem exists_eq_of_mem (h : SplitsAlong S j a b X Y) {t : ℝ} (ht : j 0 t ∈ S) :
    ∃ n : ℤ, t = a + n * (2 * Real.pi) ∨ t = b + n * (2 * Real.pi) := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -⟩ := h
  obtain ⟨s, rfl⟩ := hφ.bijective.2 t
  rw [← hj'] at ht
  exact hφ.exists_apply_eq_of_cos_eq_zero (hτ.2.2.2.2.2 s ht)

/-- The knot meets the set at the first cutting parameter. -/
theorem mem_left (h : SplitsAlong S j a b X Y) : j 0 a ∈ S := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -⟩ := h
  obtain ⟨η, hη, hjτ⟩ := hτ.2.2.2.2.1
  rw [← hφ.apply_left, ← hj', hjτ _ (by rw [Real.cos_pi_div_two, abs_zero]; exact hη),
    hτ.2.2.2.1]
  simp [unknotCurve]

/-- The knot meets the set at the second cutting parameter. -/
theorem mem_right (h : SplitsAlong S j a b X Y) : j 0 b ∈ S := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -⟩ := h
  obtain ⟨η, hη, hjτ⟩ := hτ.2.2.2.2.1
  have hc : Real.cos (3 * Real.pi / 2) = 0 := by
    have h2 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  rw [← hφ.apply_right, ← hj', hjτ _ (by rw [hc, abs_zero]; exact hη), hτ.2.2.2.1]
  simp [unknotCurve, hc]

/-- Cutting a knot into two types only depends on the isotopy classes of the types. -/
theorem congr {X' Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : SplitsAlong S j a b X Y)
    (hX : X.IsotopicB X') (hY : Y.IsotopicB Y') : SplitsAlong S j a b X' Y' := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  exact ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁.trans hX, hκ₂.trans hY⟩

/-- **The sum principle.**  A knot that a set with the sum principle cuts into the types `X`
and `Y` is a connected sum of `X` and `Y`. -/
theorem isConnectedSum (hS : HasFramedSumPrinciple S) (h : SplitsAlong S j a b X Y) :
    IsConnectedSum X Y j := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  obtain ⟨K₁, K₂, hsum, hall⟩ := hS.2 j' τ hτ
  obtain ⟨hK₁, hK₂⟩ := hall id j' κ₁ κ₂ τ contDiff_id (fun t => by simp) (fun t => rfl)
    ⟨0, by simp⟩ (fun t => rfl) hτ h₁ h₂
  have hjj' : j.IsotopicB j' :=
    Link.isotopic_of_reparam (fun _ => φ) (fun _ => hφ.contDiff) (fun _ => hφ.deriv_pos)
      (fun _ => hφ.add_two_pi) (fun i t => by rw [Fin.fin_one_eq_zero i]; exact hj' t)
  exact hsum.congr (hK₁.symm.trans hκ₁) (hK₂.symm.trans hκ₂) hjj'.symm

/-- **Independence of the chart.**  The two types into which a set with the sum principle cuts a
knot at given parameters are determined up to isotopy. -/
theorem unique (hS : HasFramedSumPrinciple S) {X' Y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : SplitsAlong S j a b X Y) (h' : SplitsAlong S j a b X' Y') :
    X.IsotopicB X' ∧ Y.IsotopicB Y' := by
  obtain ⟨φ, j₁, κ₁, κ₂, τ, hφ, hj₁, hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  obtain ⟨φ', j₂, κ₁', κ₂', τ', hφ', hj₂, hτ', h₁', h₂', hκ₁', hκ₂'⟩ := h'
  obtain ⟨ψ, hψ, hψd, hψper, hφψ, hψφ⟩ := hφ.exists_inverse
  obtain ⟨K₁, K₂, -, hall⟩ := hS.2 j₁ τ hτ
  obtain ⟨hK₁, hK₂⟩ := hall id j₁ κ₁ κ₂ τ contDiff_id (fun t => by simp) (fun t => rfl)
    ⟨0, by simp⟩ (fun t => rfl) hτ h₁ h₂
  have hd : ∀ t, HasDerivAt (fun s => ψ (φ' s)) (deriv ψ (φ' t) * deriv φ' t) t := fun t =>
    ((hψ.differentiable (by simp) (φ' t)).hasDerivAt).comp t
      ((hφ'.contDiff.differentiable (by simp) t).hasDerivAt)
  obtain ⟨hK₁', hK₂'⟩ := hall (fun s => ψ (φ' s)) j₂ κ₁' κ₂' τ' (hψ.comp hφ'.contDiff)
    (fun t => by rw [(hd t).deriv]; exact mul_pos (hψd _) (hφ'.deriv_pos t))
    (fun t => by rw [hφ'.add_two_pi, hψper])
    ⟨0, by simp only [Int.cast_zero, zero_mul, add_zero]
           rw [hφ'.apply_left, ← hφ.apply_left, hψφ]⟩
    (fun t => by rw [hj₂, hj₁, hφψ]) hτ' h₁' h₂'
  exact ⟨hκ₁.symm.trans (hK₁.trans (hK₁'.symm.trans hκ₁')),
    hκ₂.symm.trans (hK₂.trans (hK₂'.symm.trans hκ₂'))⟩

/-- The parameters of a cut may be shifted forward by a period. -/
theorem add_two_pi (h : SplitsAlong S j a b X Y) :
    SplitsAlong S j (a + 2 * Real.pi) (b + 2 * Real.pi) X Y := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  refine ⟨fun t => φ t + 2 * Real.pi, j', κ₁, κ₂, τ, ⟨hφ.contDiff.add contDiff_const, fun t => ?_,
    fun t => by rw [hφ.add_two_pi], by rw [hφ.apply_left], by rw [hφ.apply_right]⟩,
    fun t => by rw [hj', j.periodic 0 (φ t)], hτ, h₁, h₂, hκ₁, hκ₂⟩
  have : deriv (fun t => φ t + 2 * Real.pi) t = deriv φ t := deriv_add_const _
  rw [this]
  exact hφ.deriv_pos t

/-- The parameters of a cut may be shifted backward by a period. -/
theorem sub_two_pi (h : SplitsAlong S j a b X Y) :
    SplitsAlong S j (a - 2 * Real.pi) (b - 2 * Real.pi) X Y := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  refine ⟨fun t => φ t - 2 * Real.pi, j', κ₁, κ₂, τ, ⟨hφ.contDiff.sub contDiff_const, fun t => ?_,
    fun t => by rw [hφ.add_two_pi]; ring, by rw [hφ.apply_left], by rw [hφ.apply_right]⟩,
    fun t => ?_, hτ, h₁, h₂, hκ₁, hκ₂⟩
  · have : deriv (fun t => φ t - 2 * Real.pi) t = deriv φ t := deriv_sub_const _
    rw [this]
    exact hφ.deriv_pos t
  · have := j.periodic 0 (φ t - 2 * Real.pi)
    rw [sub_add_cancel] at this
    rw [hj', this]

/-- **Exchange of the two arcs.**  If a set cuts a knot at `a` and `b` into the types `X` and
`Y`, it cuts it at `b` and `a + 2π` into the types `Y` and `X`: the framed chart is turned by
half a turn about the `z`-axis. -/
theorem swap (h : SplitsAlong S j a b X Y) : SplitsAlong S j b (a + 2 * Real.pi) Y X := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  obtain ⟨hτc, hτi, hτd, hτS, ⟨η, hη, hjτ⟩, hjS⟩ := hτ
  have hsh : ∀ _ : Fin 1, ContDiff ℝ ∞ (fun t : ℝ => t + Real.pi) := fun _ =>
    contDiff_id.add contDiff_const
  have hshd : ∀ (_ : Fin 1) (t : ℝ), 0 < deriv (fun t : ℝ => t + Real.pi) t := fun _ t => by
    have hd : HasDerivAt (fun t : ℝ => t + Real.pi) 1 t := (hasDerivAt_id t).add_const Real.pi
    rw [hd.deriv]
    exact one_pos
  have hshp : ∀ (_ : Fin 1) (t : ℝ),
      (fun t : ℝ => t + Real.pi) (t + 2 * Real.pi) = (fun t : ℝ => t + Real.pi) t + 2 * Real.pi :=
    fun _ t => by ring
  have hiso : ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (L.reparam (fun _ t => t + Real.pi) hsh hshd hshp).IsotopicB L := fun L =>
    (Link.isotopic_reparam L _ hsh hshd hshp).symm
  have hinv : ∀ p : EuclideanSpace ℝ (Fin 3), rotZ Real.pi (rotZ Real.pi p) = p := fun p => by
    rw [rotZ_pi, rotZ_pi]
    ext i
    fin_cases i <;> simp
  have hcos : ∀ t, |Real.cos (t + Real.pi)| = |Real.cos t| := fun t => by
    rw [Real.cos_add_pi, abs_neg]
  refine ⟨fun t => φ (t + Real.pi), j'.reparam (fun _ t => t + Real.pi) hsh hshd hshp,
    κ₂.reparam (fun _ t => t + Real.pi) hsh hshd hshp,
    κ₁.reparam (fun _ t => t + Real.pi) hsh hshd hshp, fun x => τ (rotZ Real.pi x),
    ⟨hφ.contDiff.comp (contDiff_id.add contDiff_const), fun t => ?_, fun t => ?_, ?_, ?_⟩,
    fun t => hj' _, ⟨hτc.comp (rotZ Real.pi).contDiff, fun x y hxy => ?_, fun x => ?_, fun x => ?_,
      ⟨η, hη, fun t ht => ?_⟩, fun t ht => ?_⟩, fun t => ?_, fun t => ?_, (hiso κ₂).trans hκ₂,
    (hiso κ₁).trans hκ₁⟩
  · rw [deriv_comp_add_const]
    exact hφ.deriv_pos _
  · have : t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi := by ring
    rw [this, hφ.add_two_pi]
  · have : Real.pi / 2 + Real.pi = 3 * Real.pi / 2 := by ring
    rw [this, hφ.apply_right]
  · have : 3 * Real.pi / 2 + Real.pi = Real.pi / 2 + 2 * Real.pi := by ring
    rw [this, hφ.add_two_pi, hφ.apply_left]
  · have := hτi hxy
    rw [← hinv x, ← hinv y, this]
  · have hcomp : fderiv ℝ (fun x => τ (rotZ Real.pi x)) x =
        (fderiv ℝ τ (rotZ Real.pi x)).comp (rotZ Real.pi) := by
      have := fderiv_comp x (hτc.differentiable (by simp) (rotZ Real.pi x))
        (rotZ Real.pi).differentiableAt
      rw [ContinuousLinearMap.fderiv] at this
      exact this
    rw [hcomp]
    have hdet : ((fderiv ℝ τ (rotZ Real.pi x)).comp (rotZ Real.pi)).det =
        (fderiv ℝ τ (rotZ Real.pi x)).det * (rotZ Real.pi).det := LinearMap.det_comp _ _
    rw [hdet, det_rotZ_pi, mul_one]
    exact hτd _
  · rw [hτS, rotZ_pi]
    simp
  · beta_reduce
    rw [Link.reparam_apply, rotZ_pi_unknotCurve]
    exact hjτ _ (by rwa [hcos])
  · have := hjS _ ht
    rwa [Real.cos_add_pi, neg_eq_zero] at this
  · beta_reduce
    rw [Link.reparam_apply, Link.reparam_apply, h₂, rotZ_pi_unknotCurve, Real.cos_add_pi]
    rcases lt_trichotomy (Real.cos t) 0 with hc | hc | hc
    · rw [if_neg (by linarith), if_pos hc.le]
    · rw [if_pos (by linarith), if_pos hc.le]
      exact (hjτ _ (by rw [hcos, hc, abs_zero]; exact hη)).symm
    · rw [if_pos (by linarith), if_neg (by linarith)]
  · beta_reduce
    rw [Link.reparam_apply, Link.reparam_apply, h₁, rotZ_pi_unknotCurve, Real.cos_add_pi]
    rcases lt_trichotomy (Real.cos t) 0 with hc | hc | hc
    · rw [if_neg (by linarith), if_pos hc.le]
    · rw [if_pos (by linarith), if_pos hc.le]
      exact hjτ _ (by rw [hcos, hc, abs_zero]; exact hη)
    · rw [if_pos (by linarith), if_neg (by linarith)]

/-- **Locality.**  Let a set with the sum principle cut the knot `j` at `a` and `b` into the
types `X` and `Y`.  A knot `j₂` that agrees with `j` on a neighbourhood of the arc `[a, b]` and
meets the set only at the parameters `a`, `b` and their translates is cut at `a` and `b` into
the same first type `X` and some second type: the same framed chart serves, and the closure of
the arc `[a, b]` is the same knot. -/
theorem of_eqOn (hS : HasFramedSumPrinciple S) (h : SplitsAlong S j a b X Y)
    {j₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ t ∈ Set.Ioo (a - ε) (b + ε), j₂ 0 t = j 0 t)
    (hcross : ∀ t, j₂ 0 t ∈ S →
      ∃ n : ℤ, t = a + n * (2 * Real.pi) ∨ t = b + n * (2 * Real.pi)) :
    ∃ Y₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, SplitsAlong S j₂ a b X Y₂ := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  obtain ⟨hτc, hτi, hτd, hτS, ⟨η, hη, hjτ⟩, hjS⟩ := hτ
  set j₂' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    j₂.reparam (fun _ => φ) (fun _ => hφ.contDiff) (fun _ => hφ.deriv_pos)
      (fun _ => hφ.add_two_pi) with hj₂'
  have happ : ∀ t, j₂' 0 t = j₂ 0 (φ t) := fun t => rfl
  -- the two knots agree on the translates of the interval
  have hagree : ∀ (t : ℝ) (n : ℤ), φ t - n * (2 * Real.pi) ∈ Set.Ioo (a - ε) (b + ε) →
      j₂ 0 (φ t) = j 0 (φ t) := fun t n hmem => by
    rw [← (j₂.periodic 0).sub_int_mul_eq n, heq _ hmem, (j.periodic 0).sub_int_mul_eq n]
  -- the germs at the two crossings
  have hgerm : ∃ η' > 0, ∀ t, |Real.cos t| < η' → j₂' 0 t = τ (unknotCurve t) := by
    refine exists_pos_forall_abs_cos_lt (p := fun t => j₂' 0 t = τ (unknotCurve t))
      (fun t => ?_) (fun t ht => ?_)
    · show (j₂' 0 (t + 2 * Real.pi) = τ (unknotCurve (t + 2 * Real.pi))) =
        (j₂' 0 t = τ (unknotCurve t))
      rw [j₂'.periodic 0 t, periodic_unknotCurve t]
    · obtain ⟨n, hn⟩ := hφ.exists_apply_eq_of_cos_eq_zero ht
      have hcont : Continuous fun s => φ s - n * (2 * Real.pi) :=
        hφ.contDiff.continuous.sub continuous_const
      have h1 : ∀ᶠ s in 𝓝 t, φ s - n * (2 * Real.pi) ∈ Set.Ioo (a - ε) (b + ε) := by
        refine hcont.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ?_)
        have hab := hφ.lt
        rcases hn with hn | hn <;> rw [hn] <;> constructor <;> linarith
      have h2 : ∀ᶠ s in 𝓝 t, |Real.cos s| < η := by
        have hc : Continuous fun s => |Real.cos s| := Real.continuous_cos.abs
        refine hc.continuousAt.eventually_lt_const ?_
        beta_reduce
        rw [ht, abs_zero]
        exact hη
      filter_upwards [h1, h2] with s hs1 hs2
      rw [happ, hagree s n hs1, ← hj', hjτ s hs2]
  have hfr : IsFramedChart S (j₂' 0) τ :=
    ⟨hτc, hτi, hτd, hτS, hgerm, fun t ht => by
      obtain ⟨n, hn⟩ := hcross _ ht
      exact hφ.cos_eq_zero_of_apply_eq hn⟩
  obtain ⟨κ₁', κ₂', h₁', h₂'⟩ := hS.1 j₂' τ hfr
  have hκeq : κ₁' = κ₁ := Link.ext fun i t => by
    rw [Fin.fin_one_eq_zero i, h₁', h₁]
    split_ifs with hc
    · obtain ⟨n, hn⟩ := hφ.exists_mem_Icc_of_cos_nonpos hc
      rw [happ, hj', hagree t n ⟨by linarith [hn.1], by linarith [hn.2]⟩]
    · rfl
  exact ⟨κ₂', φ, j₂', κ₁', κ₂', τ, hφ, happ, hfr, h₁', h₂', hκeq ▸ hκ₁, .refl _⟩

end SplitsAlong

end Knot
