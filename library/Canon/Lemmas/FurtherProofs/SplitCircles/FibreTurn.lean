/-
Half turns of the fibres in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.SplitCircles.Descent
import Canon.Lemmas.FurtherProofs.SplitCircles.HalfTurn

/-!
# Half turns of the fibres

In split coordinates of an orbifold a weight determines half turns of the fibres.  They are smooth
functions of the coordinates, do not depend on the choice of the coordinates of a regular point, and
are locally constant off a compact set.

## Main definitions

* `FurtherProofs.SplitCircles.halfTurnUnit e φ`: the axis of a half turn.
* `FurtherProofs.SplitCircles.fibreTurn U he χ p`: the half turn of the fibre.

## Main results

* `FurtherProofs.SplitCircles.IsTurnWeight.fderiv_conj`: derivatives of half turns.
* `FurtherProofs.SplitCircles.IsTurnWeight.exists_isCompact`: where the half turns are locally
  constant.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.fibreTurn_eq`: other coordinates.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

namespace SplitCircles

open InstantonKnot.Official (conjugation)

variable {D : Set (ℝ × ℝ)} {e : ℍ[ℝ]} {χ : ℝ × ℝ → ℝ}

/-- The imaginary unit `i * exp (φ * e)`. -/
def halfTurnUnit (e : ℍ[ℝ]) (φ : ℝ) : ℍ[ℝ] := unitI * (Real.cos φ + Real.sin φ • e)

section Units

theorem halfTurnUnit_eq (e : ℍ[ℝ]) (φ : ℝ) :
    halfTurnUnit e φ = Real.cos φ • unitI + Real.sin φ • (unitI * e) := by
  rw [halfTurnUnit, mul_add, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, mul_smul_comm]

theorem contDiff_halfTurnUnit (e : ℍ[ℝ]) : ContDiff ℝ ∞ (halfTurnUnit e) := by
  simp only [funext (halfTurnUnit_eq e)]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

variable (he : e = ⟨0, 0, 1, 0⟩ ∨ e = ⟨0, 0, 0, 1⟩)
include he

/-- The components of `j` and `k`. -/
theorem re_eq_zero_and_of_or : e.re = 0 ∧ e.imI = 0 ∧
    (e.imJ = 1 ∧ e.imK = 0 ∨ e.imJ = 0 ∧ e.imK = 1) := by
  rcases he with rfl | rfl
  exacts [⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩]

theorem norm_halfTurnUnit (φ : ℝ) : ‖halfTurnUnit e φ‖ = 1 := by
  obtain ⟨h0, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := re_eq_zero_and_of_or he <;>
  · have h : ‖halfTurnUnit e φ‖ * ‖halfTurnUnit e φ‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [halfTurnUnit, h0, h1, h2, h3]
    exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith [norm_nonneg (halfTurnUnit e φ)])

theorem star_halfTurnUnit (φ : ℝ) : star (halfTurnUnit e φ) = -halfTurnUnit e φ := by
  obtain ⟨h0, h1, -⟩ := re_eq_zero_and_of_or he
  ext <;> simp [halfTurnUnit, h0, h1]

/-- The half turns after a turn of the first angle. -/
private theorem halfTurnUnit_neg_mul (φ : ℝ) :
    halfTurnUnit e (-φ) * star unitI = star unitI * halfTurnUnit e φ := by
  obtain ⟨h0, h1, -⟩ := re_eq_zero_and_of_or he
  ext <;> simp [halfTurnUnit, h0, h1]

/-- The half turns after a turn of the second angle. -/
private theorem halfTurnUnit_mul_star {s t : ℝ} (h : s • e = star unitJ * (t • e) * unitJ)
    (c : ℝ) : halfTurnUnit e (s * c) * star unitJ = -(star unitJ * halfTurnUnit e (t * c)) := by
  obtain ⟨h0, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := re_eq_zero_and_of_or he
  · obtain rfl : s = t := by simpa [h0, h1, h2, h3] using congrArg QuaternionAlgebra.imJ h
    ext <;> simp [halfTurnUnit, h0, h1, h2, h3]
  · obtain rfl : s = -t := by simpa [h0, h1, h2, h3] using congrArg QuaternionAlgebra.imK h
    ext <;> simp [halfTurnUnit, h0, h1, h2, h3]

end Units

section Angle

namespace IsTurnWeight

variable (hχ : IsTurnWeight D e χ)
include hχ

/-- The images of a quaternion under the half turns. -/
theorem contDiff_conj (c : ℍ[ℝ]) : ContDiff ℝ ∞ fun p =>
    halfTurnUnit e (turnAngle χ p) * c * star (halfTurnUnit e (turnAngle χ p)) := by
  have h := (contDiff_halfTurnUnit e).comp (contDiff_turnAngle hχ.contDiff)
  simp only [star_halfTurnUnit hχ.eq_or_eq]
  exact (h.mul contDiff_const).mul h.neg

/-- **The derivatives of the half turns.** -/
theorem fderiv_conj (c : ℍ[ℝ]) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p => halfTurnUnit e (turnAngle χ p) * c * star (halfTurnUnit e (turnAngle χ p)))
      p v = -⁅fderiv ℝ (turnAngle χ) p v • e, halfTurnUnit e (turnAngle χ p) * c *
        star (halfTurnUnit e (turnAngle χ p))⁆ := by
  have h0 : e * e = -1 ∧ ∀ φ, halfTurnUnit e φ * e = -(e * halfTurnUnit e φ) := by
    obtain ⟨h0, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := re_eq_zero_and_of_or hχ.eq_or_eq <;>
      refine ⟨?_, fun φ => ?_⟩ <;> ext <;> simp [halfTurnUnit, h0, h1, h2, h3]
  have h1 (φ : ℝ) : HasDerivAt (halfTurnUnit e) (-(e * halfTurnUnit e φ)) φ := by
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq
      (((Real.hasDerivAt_cos φ).smul_const unitI).add
        ((Real.hasDerivAt_sin φ).smul_const (unitI * e))) (.of_forall (halfTurnUnit_eq e))) ?_
    rw [← h0.2, halfTurnUnit_eq, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, h0.1]
    simp only [mul_neg, mul_one, smul_neg, neg_smul]
    exact add_comm _ _
  have h2 := (h1 _).scomp 0
    (((contDiff_turnAngle hχ.contDiff).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v)
  have h3 := ((hχ.contDiff_conj c).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt v
  have h4 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  rw [h3.unique (HasDerivAt.congr_of_eventuallyEq ((h2.mul_const c).mul h2.neg)
    (.of_forall fun s => congrArg (_ * ·) (star_halfTurnUnit hχ.eq_or_eq _))),
    star_halfTurnUnit hχ.eq_or_eq]
  simp only [Function.comp_apply, Pi.neg_apply, h4]
  set g := halfTurnUnit e (turnAngle χ p)
  have h5 : g * c * (e * g) = -(g * c * g * e) := by
    rw [mul_assoc (g * c), h0.2, mul_neg, neg_neg]
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, neg_neg, smul_neg, h5]
  rw [mul_assoc e, mul_assoc e]
  abel

/-- **Off a compact set** the angle is locally constant. -/
theorem exists_isCompact : ∃ Z ⊆ wide D, IsCompact Z ∧ ∀ p ∉ Z, p.1 ∈ Icc 0 (2 * Real.pi) →
    p.2.1 ∈ Icc 0 (2 * Real.pi) → ∀ᶠ p' in 𝓝 p, turnAngle χ p' = turnAngle χ p := by
  obtain ⟨B, hB⟩ := hχ.exists_eq_zero
  let G : Set (ℝ × ℝ) := {x | ∃ s, ∀ᶠ y in 𝓝 x, χ y = s}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun x ⟨s, hs⟩ =>
    hs.eventually_nhds.mono fun y hy => ⟨s, hy⟩
  refine ⟨(Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (-B) B) ∩
    (Prod.fst ⁻¹' Icc (Real.pi / 2) (3 * Real.pi / 2) ∪ Prod.snd ⁻¹' Gᶜ), ?_,
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_Icc.preimage continuous_fst).union
        (hG.isClosed_compl.preimage continuous_snd)), fun p hp h1 h2 => ?_⟩
  · rintro p ⟨-, hp | hp⟩
    · exact .inl ⟨⟨by linarith [hp.1, Real.pi_pos], by linarith [hp.2, Real.pi_pos]⟩, trivial⟩
    · refine .inr fun h => hp ?_
      obtain ⟨s, -, hs⟩ := hχ.eventually_eq (frontier_subset_closure h)
      exact ⟨s, hs⟩
  by_cases h3 : B < |p.2.2|
  · have h4 : ∀ᶠ p' : ℝ × ℝ × ℝ in 𝓝 p, turnAngle χ p' = 0 := by
      have h5 : Continuous fun p : ℝ × ℝ × ℝ => |p.2.2| := by fun_prop
      filter_upwards [h5.continuousAt.eventually (lt_mem_nhds h3)] with p' hp'
      rw [turnAngle, hB _ hp'.le, zero_mul]
    filter_upwards [h4] with p' hp'
    rw [hp', h4.self_of_nhds]
  · have h4 : ¬(p.1 ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) ∨ p.2 ∉ G) := fun h =>
      hp ⟨⟨h1, h2, abs_le.1 (not_lt.1 h3)⟩, h⟩
    rw [not_or, not_not, mem_Icc, not_and_or, not_le, not_le] at h4
    obtain ⟨h4, s, hs⟩ := h4
    have h5 : ∀ᶠ p' : ℝ × ℝ × ℝ in 𝓝 p, halfAngle p'.1 = halfAngle p.1 := by
      rcases h4 with h4 | h4
      · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h4)] with p' hp'
        rw [halfAngle_of_le hp'.le, halfAngle_of_le h4.le]
      · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h4)] with p' hp'
        rw [halfAngle_of_ge hp'.le, halfAngle_of_ge h4.le]
    filter_upwards [h5, continuousAt_snd.eventually hs] with p' hp' hp''
    rw [turnAngle, turnAngle, hp', hp'', hs.self_of_nhds]

end IsTurnWeight

end Angle

section Fibres

/-- The half turn of the fibre over the point with the coordinates `p`. -/
def fibreTurn (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (he : e = ⟨0, 0, 1, 0⟩ ∨ e = ⟨0, 0, 0, 1⟩)
    (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (U p).trans ((conjugation _ (norm_halfTurnUnit he (turnAngle χ p))).trans (U p).symm)

variable {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (he : e = ⟨0, 0, 1, 0⟩ ∨ e = ⟨0, 0, 0, 1⟩)
  (χ : ℝ × ℝ → ℝ) {p p' : ℝ × ℝ × ℝ}

theorem apply_fibreTurn (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (p : ℝ × ℝ × ℝ) (a : ℍ[ℝ]) :
    U p (fibreTurn U he χ p a) =
      halfTurnUnit e (turnAngle χ p) * U p a * star (halfTurnUnit e (turnAngle χ p)) :=
  (U p).apply_symm_apply _

/-- Half turns are involutions. -/
theorem fibreTurn_fibreTurn (p : ℝ × ℝ × ℝ) (a : ℍ[ℝ]) :
    fibreTurn U he χ p (fibreTurn U he χ p a) = a := by
  refine (U p).injective ?_
  set g := halfTurnUnit e (turnAngle χ p) with hg
  have h1 : g * g = -1 := by
    have h2 := Quaternion.self_mul_star g
    rw [star_halfTurnUnit he, Quaternion.normSq_eq_norm_mul_self, norm_halfTurnUnit he] at h2
    rw [← neg_neg (g * g), ← mul_neg, h2]
    simp
  rw [apply_fibreTurn, apply_fibreTurn, ← hg, star_halfTurnUnit he]
  have h2 : g * (g * U p a * -g) * -g = g * g * U p a * (g * g) := by noncomm_ring
  rw [h2, h1]
  simp

/-- Half turns respect products. -/
theorem fibreTurn_mul (hU : ∀ a b, U p (a * b) = U p a * U p b) (a b : ℍ[ℝ]) :
    fibreTurn U he χ p (a * b) = fibreTurn U he χ p a * fibreTurn U he χ p b := by
  refine (U p).injective ?_
  rw [hU, apply_fibreTurn, apply_fibreTurn, apply_fibreTurn, hU]
  have h := (FarTopology.Excision.ParallelFrame.unit_mul_star
    (norm_halfTurnUnit he (turnAngle χ p))).2
  simp only [mul_assoc]
  rw [← mul_assoc (star _) (halfTurnUnit _ _), h, one_mul]

/-- The half turns at two points agree if the gauges and the axes are conjugate. -/
private theorem fibreTurn_eq {w : ℍ[ℝ]} (hU : ∀ a, U p' a = star w * U p a * w)
    (hw : halfTurnUnit e (turnAngle χ p') * star w = star w * halfTurnUnit e (turnAngle χ p) ∨
      halfTurnUnit e (turnAngle χ p') * star w = -(star w * halfTurnUnit e (turnAngle χ p))) :
    fibreTurn U he χ p' = fibreTurn U he χ p := by
  refine LinearIsometryEquiv.ext fun a => (U p').injective ?_
  rw [apply_fibreTurn, hU, hU, apply_fibreTurn]
  set g := halfTurnUnit e (turnAngle χ p)
  set g' := halfTurnUnit e (turnAngle χ p')
  have h1 : g' * (star w * U p a * w) * star g' = g' * star w * U p a * star (g' * star w) := by
    rw [star_mul, star_star]
    noncomm_ring
  rw [h1]
  rcases hw with h | h <;> rw [h] <;> simp only [star_neg, star_mul, star_star] <;> noncomm_ring

end Fibres

end SplitCircles

namespace Orbifold.QuaternionBundle.IsSplit

open OrbifoldSpace SplitCircles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {D : Set (ℝ × ℝ)}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {e : ℍ[ℝ]}
  {χ : ℝ × ℝ → ℝ} (h : F.IsSplit D q U) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
include h hD'

/-- Each regular point has coordinates in one period. -/
theorem exists_mem_Ico (x : RegularPart I X) :
    ∃ p ∈ wide D, q p = x ∧ p.1 ∈ Ico 0 (2 * Real.pi) ∧ p.2.1 ∈ Ico 0 (2 * Real.pi) := by
  obtain ⟨⟨t, y, z⟩, hp, rfl⟩ := h.exists_eq x
  have h1 (t : ℝ) : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
    exact ⟨k, by simpa using hk⟩
  obtain ⟨l, hl⟩ := h1 y
  have h2 (t : ℝ) : (t, y + l * (2 * Real.pi), z) ∈ wide D ↔ (t, y, z) ∈ wide D := by
    have h3 : Function.Periodic (fun y => (t, y, z) ∈ wide D) (2 * Real.pi) :=
      fun y => propext (add_mem_wide_iff hD' _ y z)
    exact (h3.int_mul l y).to_iff
  by_cases ht : t ∈ Ioo 0 (2 * Real.pi)
  · exact ⟨_, (h2 t).2 hp, ((h.eq_iff hp ((h2 t).2 hp)).2 ⟨0, l, by simp⟩).symm,
      Ioo_subset_Ico_self ht, hl⟩
  · obtain ⟨k, hk⟩ := h1 t
    have h3 : (t + k * (2 * Real.pi), y + l * (2 * Real.pi), z) ∈ wide D :=
      (h2 _).2 (.inr (hp.resolve_left fun h => ht h.1))
    exact ⟨_, h3, ((h.eq_iff hp h3).2 ⟨k, l, by simp⟩).symm, hk, hl⟩

/-- **The half turns do not depend on the coordinates.** -/
theorem fibreTurn_eq (hD : IsOpen D) (hχ : IsTurnWeight D e χ) {p p' : ℝ × ℝ × ℝ}
    (hp : p ∈ wide D) (hp' : p' ∈ wide D) (hq : q p = q p')
    (ht : p.1 ∈ Ioo (-(Real.pi / 2)) (2 * Real.pi)) (ht' : p'.1 ∈ Ico 0 (2 * Real.pi)) :
    fibreTurn U hχ.eq_or_eq χ p' = fibreTurn U hχ.eq_or_eq χ p := by
  classical
  obtain ⟨k, l, rfl⟩ := (h.eq_iff hp hp').1 hq
  obtain ⟨t, y, z⟩ := p
  simp only [Prod.mk_add_mk, add_zero] at hp' ht ht' ⊢
  -- turns of the second angle
  have h1 : Function.Periodic (fun y => (t + k * (2 * Real.pi), y, z) ∈ wide D) (2 * Real.pi) :=
    fun y => propext (add_mem_wide_iff hD' _ y z)
  have h2 : (t + k * (2 * Real.pi), y, z) ∈ wide D := (h1.int_mul l y).mp hp'
  have h3 : Function.Periodic (fun y => if (t + k * (2 * Real.pi), y, z) ∈ wide D then
      fibreTurn U hχ.eq_or_eq χ (t + k * (2 * Real.pi), y, z) else .refl ℝ ℍ[ℝ]) (2 * Real.pi) :=
    fun y => by
      dsimp only
      by_cases hp : (t + k * (2 * Real.pi), y, z) ∈ wide D
      · rw [if_pos hp, if_pos ((h1 y).mpr hp)]
        exact SplitCircles.fibreTurn_eq _ _ (fun a => h.apply_turn a hp)
          (.inr (halfTurnUnit_mul_star hχ.eq_or_eq (hχ.turn y z) _))
      · rw [if_neg hp, if_neg (mt (h1 y).mp hp)]
  have h4 := h3.int_mul l y
  rw [if_pos hp', if_pos h2] at h4
  rw [h4]
  -- turns of the first angle
  have hk : k = 0 ∨ k = 1 := by
    have h5 : (k : ℝ) < 2 := by nlinarith [ht.1, ht'.2, Real.pi_pos]
    have h6 : (-1 : ℝ) < k := by nlinarith [ht.2, ht'.1, Real.pi_pos]
    have h5 : k < 2 := by exact_mod_cast h5
    have h6 : -1 < k := by exact_mod_cast h6
    omega
  rcases hk with rfl | rfl
  · simp
  rw [Int.cast_one, one_mul] at ht' ⊢
  have hx : (y, z) ∉ frontier D := hp.resolve_left fun h => by linarith [h.1.1, ht'.2]
  have h5 : halfAngle t = -(Real.pi / 2) := halfAngle_of_le (by linarith [ht'.2, Real.pi_pos])
  have h6 : halfAngle (t + 2 * Real.pi) = Real.pi / 2 := halfAngle_of_ge (by linarith [ht.1])
  refine SplitCircles.fibreTurn_eq _ _ (fun a => h.apply_add hD hx t a) ?_
  simp only [turnAngle, h5, h6]
  by_cases hxD : (y, z) ∈ D
  · rw [turnUnit_of_mem hxD, star_one, mul_one, one_mul]
    obtain ⟨s, hs, hs'⟩ := hχ.eventually_eq (subset_closure hxD)
    rw [hs'.self_of_nhds]
    rcases hs with rfl | rfl | rfl
    exacts [.inr (by simp [halfTurnUnit]), .inl (by simp), .inr (by simp [halfTurnUnit])]
  · rw [turnUnit_of_notMem hxD, mul_neg, ← halfTurnUnit_neg_mul hχ.eq_or_eq, neg_neg]
    exact .inl rfl

end Orbifold.QuaternionBundle.IsSplit

end FurtherProofs
