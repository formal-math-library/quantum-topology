/-
Loops in the plane with a parameter of period one are the knots in the plane.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Port.Manifold.PlaneCurves.Loop
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Loop

/-!
# Loops in the plane and their isotopy

`Canon.PlaneCurves.IsLoop c` says that `c : ℝ → ℂ` is a smooth regular curve of period one without
double points, and `Canon.PlaneCurves.LoopIsotopic` joins two of these by a smooth family of them.
The official notion is a link with one component in the plane, `Knot.Link 𝓘(ℝ, ℂ) ℂ 1`, whose
parameter has period `2π`, with the isotopy `Knot.Link.IsotopicB`.

## Main results

* `Published2.Links.PlaneCurves.loopEquiv`: the loops are the knots in the plane, by the change of
  the parameter from `t` to `t / 2π`.
* `Published2.Links.PlaneCurves.loopIsotopic_iff`: two loops are isotopic exactly when the knots
  are.
* `Published2.Links.PlaneCurves.port_loopIsotopic_iff`: the same for the other copy of the loops,
  `Port.PlaneCurves.IsLoop`.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PlaneCurves

open Canon.PlaneCurves

/-- The factor between the two parameters is not zero. -/
theorem two_pi_ne_zero : 2 * Real.pi ≠ 0 :=
  Real.two_pi_pos.ne'

/-- **The loops of the plane are the knots in the plane**: a smooth regular curve of period one
without double points is a link with one component in the plane, with the parameter `t / 2π`. -/
def loopEquiv : {c : ℝ → ℂ // IsLoop c} ≃ Knot.Link 𝓘(ℝ, ℂ) ℂ 1 where
  toFun c := Knot.Link.ofContDiff (fun _ t => c.1 ((2 * Real.pi)⁻¹ * t))
    (fun _ => c.2.contDiff.comp (contDiff_const.mul contDiff_id))
    (fun _ t => by
      change c.1 ((2 * Real.pi)⁻¹ * (t + 2 * Real.pi)) = _
      rw [mul_add, inv_mul_cancel₀ two_pi_ne_zero, c.2.periodic])
    (fun _ t => by
      rw [deriv_comp_mul_left]
      exact smul_ne_zero (inv_ne_zero two_pi_ne_zero) (c.2.deriv_ne _))
    (fun i j s t h => by
      obtain ⟨m, hm⟩ := c.2.inj _ _ h
      refine ⟨Subsingleton.elim i j, -m, ?_⟩
      have := congrArg (2 * Real.pi * ·) hm
      simp only [mul_add, mul_inv_cancel_left₀ two_pi_ne_zero] at this
      push_cast
      linarith)
  invFun K := ⟨fun t => K 0 (2 * Real.pi * t),
    { contDiff := (K.contDiff 0).comp (contDiff_const.mul contDiff_id)
      periodic := fun t => by
        change K 0 (2 * Real.pi * (t + 1)) = _
        rw [mul_add, mul_one, K.periodic]
      inj := fun s t h => by
        obtain ⟨-, m, hm⟩ := K.injective h
        refine ⟨-m, mul_left_cancel₀ two_pi_ne_zero ?_⟩
        push_cast
        linarith
      deriv_ne := fun t => by
        rw [deriv_comp_mul_left]
        exact smul_ne_zero two_pi_ne_zero (K.deriv_ne_zero 0 _) }⟩
  left_inv c := Subtype.ext (funext fun t => congrArg c.1 (inv_mul_cancel_left₀ two_pi_ne_zero t))
  right_inv K := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact congrArg (K 0) (mul_inv_cancel_left₀ two_pi_ne_zero t)

/-- The value of the knot of a loop. -/
theorem loopEquiv_apply (c : {c : ℝ → ℂ // IsLoop c}) (i : Fin 1) (t : ℝ) :
    loopEquiv c i t = c.1 ((2 * Real.pi)⁻¹ * t) :=
  rfl

/-- The loop of a knot. -/
theorem loopEquiv_symm_apply (K : Knot.Link 𝓘(ℝ, ℂ) ℂ 1) (t : ℝ) :
    (loopEquiv.symm K).1 t = K 0 (2 * Real.pi * t) :=
  rfl

/-- **Isotopy of loops is isotopy of knots in the plane**: a smooth family of loops joins two loops,
with their parameters, exactly when the knots of the loops are isotopic as parametrised links. -/
theorem loopIsotopic_iff (c c' : {c : ℝ → ℂ // IsLoop c}) :
    LoopIsotopic c.1 c'.1 ↔ (loopEquiv c).IsotopicB (loopEquiv c') := by
  constructor
  · rintro ⟨Φ, hΦ, hl, h0, h1⟩
    refine ⟨fun s => loopEquiv ⟨Φ s, hl s⟩, fun i => ?_, congrArg loopEquiv (Subtype.ext h0),
      congrArg loopEquiv (Subtype.ext h1)⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact hΦ.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  · rintro ⟨F, hF, h0, h1⟩
    refine ⟨fun s => (loopEquiv.symm (F s)).1, ?_, fun s => (loopEquiv.symm (F s)).2, ?_, ?_⟩
    · have h := hF 0
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
      exact h.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    · simp only [h0, Equiv.symm_apply_apply]
    · simp only [h1, Equiv.symm_apply_apply]

/-- The two copies of the notion of a loop in the plane are the same. -/
theorem port_isLoop_iff (c : ℝ → ℂ) : Port.PlaneCurves.IsLoop c ↔ IsLoop c :=
  ⟨fun h => ⟨h.contDiff, h.periodic, h.inj, h.deriv_ne⟩,
    fun h => ⟨h.contDiff, h.periodic, h.inj, h.deriv_ne⟩⟩

/-- **Isotopy of loops is isotopy of knots in the plane**, for the other copy of the loops and their
isotopy. -/
theorem port_loopIsotopic_iff (c c' : {c : ℝ → ℂ // IsLoop c}) :
    Port.PlaneCurves.LoopIsotopic c.1 c'.1 ↔ (loopEquiv c).IsotopicB (loopEquiv c') := by
  simp only [← loopIsotopic_iff, Port.PlaneCurves.LoopIsotopic, LoopIsotopic, port_isLoop_iff]

end Published2.Links.PlaneCurves
