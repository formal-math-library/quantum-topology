/-
The value of the standard handle, and handles on cables of the round unknot.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.Value
import Canon.Lemmas.FurtherNotions.Models.Twist.Handle.HandleValue

/-!
# Handles on cables of the round unknot

In `gl₂` Khovanov–Rozansky homology over a field of characteristic zero the standard handle has the
value of two dots.  The parallels of the round unknot are latitudes of a great sphere, so the
framings of its cables are ignored, and a cylinder over a cable with a handle on a parallel has
twice the map of the dot there.

## Main definitions and results

* `FoamCat.KirbyColour.IsHandleValue`: the value of the standard handle.
* `FoamCat.KirbyColour.exists_isHandleValue`: it is that of two dots.
* `FoamCat.KirbyColour.ignoresFraming_unknotCable`: the framings of the cables.
* `FoamCat.KirbyColour.totalMap_eq_of_unknotCable`: the maps of the handled cylinders.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2}

/-- What the value of the standard handle says of an algebra: every diagram without balls on the
standard handle has the value of twice the dot `x`. -/
abbrev IsHandleValue (A : Lasagna.Theory.{0} k 2)
    (x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) : Prop :=
  ∀ U : Lasagna.Diagram (fun e : Empty => (e.elim : Lasagna.SphereLink)) Lasagna.roundUnknot,
    U.surface.carrier = flatHandle →
      DirectSum.of (fun q => A.space Lasagna.roundUnknot q)
          (U.surface.degree 2 fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        (2 : k) • DirectSum.of (fun q => A.space Lasagna.roundUnknot q) (0, ((2 : ℕ) : ℤ) - 1) x

/-- **The standard handle has the value of two dots.** -/
theorem exists_isHandleValue [CharZero k] (hA : A.IsKhRTwo) :
    ∃ x, A.IsDot x ∧ IsHandleValue A x := by
  obtain ⟨x, hx⟩ := Lasagna.Theory.exists_isDot_of_isKhRTwo hA
  exact ⟨x, hx, fun U hU =>
    Lasagna.Theory.of_evaluate_standardHandle hA.hasUnlinkValues hx U
      (hU.trans flatHandle_eq_carrier)⟩

/-- The height on the sphere of the circle of radius `exp r` about the origin. -/
private def height (r : ℝ) : ℝ := (Real.exp r ^ 2 - 1) / (Real.exp r ^ 2 + 1)

/-- The parallels of the round unknot on the sphere. -/
private theorem stereoInv_parallelCurve {m : Fin 1 → ℕ} (a : Parallel m) (t : ℝ) :
    (Knot.stereoInv (parallelCurve HandledUnknot.unknotTube a t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * Real.exp (copyRadius a.2) / (Real.exp (copyRadius a.2) ^ 2 + 1) *
          Real.cos (parallelSign a.2 * t),
        2 * Real.exp (copyRadius a.2) / (Real.exp (copyRadius a.2) ^ 2 + 1) *
          Real.sin (parallelSign a.2 * t), 0, height (copyRadius a.2)] := by
  have hp : parallelCurve HandledUnknot.unknotTube a t =
      !₂[Real.exp (copyRadius a.2) * Real.cos (parallelSign a.2 * t),
        Real.exp (copyRadius a.2) * Real.sin (parallelSign a.2 * t), 0] := by
    refine (HandledUnknot.unknotTube_apply (parallelSign a.2 * t) (copyRadius a.2)).trans ?_
    rw [Complex.ofReal_re, Complex.ofReal_im]
  have hn : ‖parallelCurve HandledUnknot.unknotTube a t‖ ^ 2 = Real.exp (copyRadius a.2) ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, hp]
    simp only [Matrix.cons_val]
    linear_combination
      Real.exp (copyRadius a.2) ^ 2 * Real.cos_sq_add_sin_sq (parallelSign a.2 * t)
  rw [Knot.stereoInv_apply, hn, hp]
  ext i
  fin_cases i <;> simp [height] <;> ring

/-- **All framings of the cables of the round unknot are ignored.** -/
theorem ignoresFraming_unknotCable (hA : A.HasUnlinkValues) (m : Fin 1 → ℕ)
    {K : Lasagna.SphereLink} (hK : K.carrier = (framedCable HandledUnknot.unknotTube m).carrier) :
    A.IgnoresFraming K := by
  classical
  have hpos : ∀ r, 0 < Real.exp r ^ 2 + 1 := fun r => by positivity
  refine hA.ignoresFraming_of_latitudes (u := EuclideanSpace.single 3 1)
    (v := EuclideanSpace.single 2 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
    (S := Finset.univ.image fun a : Parallel m => height (copyRadius a.2)) ?_ (hK.trans ?_)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro a
    rw [abs_lt, height, lt_div_iff₀ (hpos _), div_lt_iff₀ (hpos _)]
    constructor <;> nlinarith [Real.exp_pos (copyRadius a.2)]
  · ext p
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, Finset.mem_image,
      Finset.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨i, t, c, -, rfl⟩, rfl⟩
      have h := stereoInv_parallelCurve ((Fintype.equivFin (Parallel m)).symm i) t
      exact ⟨congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h, _,
        (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h).symm⟩
    · rintro ⟨h2, a, h3⟩
      set r := copyRadius a.2
      set ρ := 2 * Real.exp r / (Real.exp r ^ 2 + 1)
      have hρ : 0 < ρ := by positivity
      have hρh : ρ ^ 2 + height r ^ 2 = 1 := by
        have := (hpos r).ne'
        simp only [ρ, height]
        field_simp
        ring
      have hn := Knot.norm_sq_eq_sum_four (p : EuclideanSpace ℝ (Fin 4))
      rw [norm_eq_of_mem_sphere, h2, ← h3] at hn
      let z : ℂ := ⟨(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1⟩
      have hz : ‖z‖ = ρ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z]
        linarith
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz.trans_ne hρ.ne')
      refine ⟨_, ⟨Fintype.equivFin (Parallel m) a, parallelSign a.2 * z.arg, 1, one_pos, rfl⟩,
        Subtype.ext ?_⟩
      show (Knot.stereoInv (parallelCurve HandledUnknot.unknotTube
        ((Fintype.equivFin (Parallel m)).symm (Fintype.equivFin (Parallel m) a)) _) :
          EuclideanSpace ℝ (Fin 4)) = p
      rw [Equiv.symm_apply_apply, stereoInv_parallelCurve, ← mul_assoc, parallelSign_mul_self,
        one_mul, Complex.cos_arg hz0, Complex.sin_arg, hz]
      ext i
      fin_cases i <;> simp [z, h2, h3, r, ρ, mul_div_cancel₀, hρ.ne']

/-- **A handle on a parallel of the round unknot is twice a dot.** -/
theorem totalMap_eq_of_unknotCable (hA : A.HasUnlinkValues)
    {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : IsHandleValue A x)
    {m : Fin 1 → ℕ} {a : Parallel m}
    {S : Knot.LinkCobordism (alternatingCable HandledUnknot.unknotTube m)
      (alternatingCable HandledUnknot.unknotTube m)}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable HandledUnknot.unknotTube m)
      (framedCable HandledUnknot.unknotTube m)}
    (hS : IsHandledCylinder HandledUnknot.unknotTube m a S) (hE : E.IsShellOver S) :
    A.totalMap E = (2 : k) • parallelDot HandledUnknot.unknotTube A a x :=
  totalMap_eq_parallelDot_of_handle A (ignoresFraming_unknotCable hA m rfl) x 2 hx hS hE

end FoamCat.KirbyColour

end
