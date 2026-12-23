/-
Half turns of bundles over orbifolds with split coordinates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.SplitCircles.Slice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half turns in split coordinates

Let an orbifold have split coordinates off two circles.  The half turns of the imaginary quaternions
about a unit which turns by a right angle near some of the discs, and is `i` far away, are an
automorphism of the bundle of order two.  It carries the flat connection of the coordinates to one
whose holonomies through these discs have the other sign.

## Main definitions

* `FurtherProofs.SplitCircles.turnAngle χ`: the angle of the unit, with the weight `χ`.
* `FurtherProofs.SplitCircles.IsTurnWeight D e χ`: the weights for which the half turns are those
  of a bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHalfTurn F q U e χ V b`: the automorphism `V` and the
  connection `b`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs

namespace SplitCircles

/-- A smooth function of the first angle that increases from `- π / 2` to `π / 2`. -/
def halfAngle (t : ℝ) : ℝ := Real.pi * (Real.smoothTransition (t / Real.pi - 1 / 2) - 1 / 2)

theorem halfAngle_of_le {t : ℝ} (ht : t ≤ Real.pi / 2) : halfAngle t = -(Real.pi / 2) := by
  rw [halfAngle, Real.smoothTransition.zero_of_nonpos]
  · ring
  · rw [sub_nonpos, div_le_iff₀ Real.pi_pos]
    linarith

theorem halfAngle_of_ge {t : ℝ} (ht : 3 * Real.pi / 2 ≤ t) : halfAngle t = Real.pi / 2 := by
  rw [halfAngle, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le, le_div_iff₀ Real.pi_pos]
    linarith

theorem contDiff_halfAngle {n : ℕ∞} : ContDiff ℝ n halfAngle := by
  have h := Real.smoothTransition.contDiff (n := n)
  unfold halfAngle
  fun_prop

/-- The angle with the weight `χ`. -/
def turnAngle (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := χ p.2 * halfAngle p.1

theorem contDiff_turnAngle {χ : ℝ × ℝ → ℝ} {n : ℕ∞} (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n (turnAngle χ) :=
  (hχ.comp contDiff_snd).mul (contDiff_halfAngle.comp contDiff_fst)

/-- The unit `e` is `j` or `k`, and `χ` is a weight for rotations about it.  The weight repeats as
this unit does, and near the discs it is `0`, `1` or `- 1`. -/
structure IsTurnWeight (D : Set (ℝ × ℝ)) (e : ℍ[ℝ]) (χ : ℝ × ℝ → ℝ) : Prop where
  eq_or_eq : e = ⟨0, 0, 1, 0⟩ ∨ e = ⟨0, 0, 0, 1⟩
  contDiff : ContDiff ℝ ∞ χ
  turn (y z : ℝ) : χ (y + 2 * Real.pi, z) • e = star ⟨0, 0, 1, 0⟩ * (χ (y, z) • e) * ⟨0, 0, 1, 0⟩
  eventually_eq {x : ℝ × ℝ} : x ∈ closure D → ∃ s ∈ ({-1, 0, 1} : Set ℝ), ∀ᶠ y in 𝓝 x, χ y = s
  exists_eq_zero : ∃ B, ∀ x : ℝ × ℝ, B ≤ |x.2| → χ x = 0

end SplitCircles

namespace Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}

/-- The automorphism `V` of the bundle is the half turn about `i * exp (θ * e)`, where `θ` is the
angle with the weight `χ`.  It carries the reference connection to that with the form `b`. -/
structure QuaternionBundle.IsHalfTurn (F : QuaternionBundle T) (q : ℝ × ℝ × ℝ → RegularPart I X)
    (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (e : ℍ[ℝ]) (χ : ℝ × ℝ → ℝ) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  isBundleMap : F.IsBundleMap F (.refl X) V (fun _ => 1) b
  apply_apply (x : X) (a : ℍ[ℝ]) : V x (V x a) = a
  apply_eq {p : ℝ × ℝ × ℝ} : p ∈ slab → ∀ a,
    let g : ℍ[ℝ] := ⟨0, 1, 0, 0⟩ * (Real.cos (turnAngle χ p) + Real.sin (turnAngle χ p) • e)
    U p (V (val (q p)) a) = g * U p a * star g
  pullForm_eq {p : ℝ × ℝ × ℝ} : p ∈ slab → ∀ v,
    T.onRegular.pullForm q U (b ∘ val) p v = fderiv ℝ (turnAngle χ) p v • e

end Orbifold

end FurtherProofs
