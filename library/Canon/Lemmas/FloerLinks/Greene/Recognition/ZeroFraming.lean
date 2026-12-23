/-
The zero-framed tube behind a tube whose push-off links the knot a known number of times.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.FloerLinks.Greene.Recognition.Linking
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# From the linking of a push-off to the zero framing

A positive tube whose push-off `t ↦ U (t, -i)` links the knot `m` times is the `m`-fold twist of
a positive zero-framed tube.

## Main results

* `FloerLinks.Greene.exists_zeroFramed_of_hasLinking`: the zero-framed tube.
-/

open Metric Set
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

/-- A map of the circle winds as often as its degree. -/
theorem hasWinding_degree (g : C(Circle, Circle)) {f : ℝ → Circle}
    (hf : ∀ t, f t = g (Circle.exp t)) : HasWinding f (Circle.degree g) := by
  obtain ⟨l, hl⟩ := Circle.exists_lift g
  refine ⟨l, l.continuous, fun t => (hl t).trans (hf t).symm, ?_⟩
  simpa using Circle.lift_add_two_pi l.continuous hl 0

variable {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The zero framing behind the linking of a push-off**: if the push-off of a positive tube
links the knot `m` times, the tube is the `m`-fold twist of a positive zero-framed tube. -/
theorem exists_zeroFramed_of_hasLinking {U : Knot.Tube k}
    (hUo : U.PreservesOrientation (Manifold.sphereOrientation 3))
    {m : ℤ} (hlk : HasLinking k (fun t => U 0 (t, -Complex.I)) m) :
    ∃ T : Knot.Tube k, T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (t : ℝ) (z : ℂ),
        U 0 (t, z) = T 0 (t, Complex.exp (((m * t : ℝ) : ℂ) * Complex.I) * z) := by
  obtain ⟨j, hz, -⟩ := U.existsUnique_isZeroFramed_twist_sphere
  have ho : (U.twist j).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    (Knot.Tube.twist_preserves_iff j).2 (hUo i)
  have htw : ∀ (t : ℝ) (z : ℂ),
      U 0 (t, z) = U.twist j 0 (t, Complex.exp (((-(j 0) : ℤ) * t : ℝ) * Complex.I) * z) := by
    intro t z
    rw [Knot.Tube.twist_apply, ← mul_assoc, ← Complex.exp_add]
    push_cast
    simp
  obtain ⟨u, hu⟩ := FloerAnalysis.Surgery.exists_circleMap_degree_tube k (U.twist j) ho hz
  -- the meridian and the push-off, as maps of the circle
  let μ : C(Circle, k.complement) := ⟨fun v => ⟨U 0 (0, (v : ℂ)),
    U.mem_complement 0 0 v.coe_ne_zero⟩, ((U.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  let c : C(Circle, k.complement) := ⟨fun v => ⟨U 0 ((1 : ℤ) * Complex.arg (v : ℂ), -Complex.I),
    U.mem_complement 0 _ (neg_ne_zero.2 Complex.I_ne_zero)⟩,
    (((U.continuous_apply_int_mul_arg 0 1).comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  have hμ : Circle.degree (u.comp μ) = 1 :=
    hu μ (fun _ => 0) (fun t => t) (fun _ => 1) 1 0 continuous_const continuous_id
      continuous_const (fun _ => one_pos) (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
      fun s => by
        show U 0 (0, _) = _
        rw [htw]
        simp [Circle.coe_exp]
  have hc : Circle.degree (u.comp c) = -(j 0) :=
    hu c (fun t => t) (fun t => (-(j 0) : ℤ) * t + -(π / 2)) (fun _ => 1) (-(j 0)) 1 continuous_id
      (by fun_prop) continuous_const (fun _ => one_pos) (fun _ => rfl) (fun _ => by simp)
      (fun _ => by ring) fun s => by
        show U 0 ((1 : ℤ) * _, _) = _
        rw [U.apply_int_mul_arg_exp, Int.cast_one, one_mul, htw]
        congr 2
        push_cast
        rw [add_mul, Complex.exp_add, neg_mul ((π : ℂ) / 2), Complex.exp_neg,
          Complex.exp_pi_div_two_mul_I, Complex.inv_I]
        ring
  have hw := hlk U hUo u (fun μ' hμ' => hμ ▸ hasWinding_degree (u.comp μ) fun t =>
      congrArg u (Subtype.ext ((hμ' t).trans (by simp [μ, Circle.coe_exp]))))
    (fun t => c (Circle.exp t)) fun t => by
      show U 0 ((1 : ℤ) * _, _) = _
      rw [U.apply_int_mul_arg_exp, Int.cast_one, one_mul]
  obtain rfl : m = -(j 0) := by
    rw [← hc]
    exact hw.unique (hasWinding_degree (u.comp c) fun _ => rfl)
  exact ⟨U.twist j, hz, ho, htw⟩

end FloerLinks.Greene

end
