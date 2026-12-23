/-
Loops of a lens space and the core of its splitting of genus one.
-/
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel

/-!
# Loops of a lens space and the core

A loop of `L(p, q)` that lifts to a path from `x` to the image of `x` under the `a`-th power of
`(z, w) ↦ (ζ z, ζ ^ q w)` is freely homotopic to `q a` times the image of the circle `z = 0`: this
power turns the circle by `q a / p` of a full turn, and paths of the sphere with the same ends are
homotopic.

## Main results

* `exists_homotopy_core`: the free homotopy.
-/

open Metric Set Topology unitInterval FundamentalGroup
open scoped Real

noncomputable section

namespace FurtherTheorems.BergeKnots

open Manifold3 Manifold3.ComplexSphere FloerLinks.Greene

variable {p : ℕ} {q : ℤ} {b : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
  (hb : ∀ t, (b t : EuclideanSpace ℂ (Fin 2)) = !₂[0, Complex.exp (t * Complex.I)])

include hb

/-- The point `(0, exp (i t))` moves continuously. -/
theorem continuous_core : Continuous b := by
  refine continuous_induced_rng.2 (((PiLp.continuous_toLp 2 _).comp
    (continuous_pi (f := fun t : ℝ => ![0, Complex.exp (t * Complex.I)]) fun i => ?_)).congr
      fun t => (hb t).symm)
  fin_cases i
  · exact continuous_const
  · show Continuous fun t : ℝ => Complex.exp (t * Complex.I)
    fun_prop

/-- The power of the generator with exponent `a` turns the circle `z = 0` by `q a / p` of a full
turn. -/
theorem rot_core (a : ℤ) (t : ℝ) :
    rot (Circle.exp (2 * π / p) ^ a) (Circle.exp (2 * π / p) ^ (q * a)) (b t) =
      b (t + (q * a : ℤ) * (2 * π / p)) := by
  refine rot_eq_iff.2 ⟨by simp [hb], ?_⟩
  rw [← Circle.exp_intCast_mul]
  simp only [hb, Circle.coe_exp]
  show Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- Whole turns of the circle `z = 0` do nothing. -/
theorem core_add_int_mul (t : ℝ) (m : ℤ) : b (t + m * (2 * π)) = b t := by
  have e : Complex.exp ((t + m * (2 * π) : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  apply Subtype.ext
  rw [hb, hb, e]

/-- **A loop whose exponent is `a` is freely homotopic to `q a` times the core.** -/
theorem exists_homotopy_core (hp : 0 < p) {γ : ℝ → LensSpace p q}
    (hper : ∀ t, γ (t + 2 * π) = γ t) {a c : ℤ} (h : HasExponent (LensSpace.mk p q) p q γ a)
    (hc : c ≡ q * a [ZMOD p]) :
    ∃ F : C(I × ℝ, LensSpace p q), (∀ t, F (0, t) = γ t) ∧
      (∀ t, F (1, t) = LensSpace.mk p q (b (c * t / p))) ∧ ∀ s t, F (s, t + 2 * π) = F (s, t) := by
  obtain ⟨Γ, hΓ, hΓ2⟩ := h
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hf : Continuous (LensSpace.mk p q) := continuous_quotient_mk'
  set R := rot (Circle.exp (2 * π / p) ^ a) (Circle.exp (2 * π / p) ^ (q * a)) with hR
  have hRf : ∀ x, LensSpace.mk p q (R x) = LensSpace.mk p q x := fun x =>
    ((LensSpace.mk_eq_mk_iff p q x _).2 ⟨a, rfl, rfl⟩).symm
  -- the two loops and a path between their starts, in the sphere
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ComplexSphere.simplyConnectedSpace
  obtain ⟨m, hm⟩ := hc.symm.dvd
  have hcore : ∀ t : ℝ, b (c * (t + 2 * π) / p) = R (b (c * t / p)) := fun t => by
    rw [hR, rot_core hb]
    have e : c * (t + 2 * π) / p = c * t / p + (q * a : ℤ) * (2 * π / p) + m * (2 * π) := by
      have : (c : ℝ) = (q * a : ℤ) + p * m := by
        have := congrArg (Int.cast : ℤ → ℝ) hm
        push_cast at this ⊢
        linarith
      field_simp
      rw [this]
      ring
    rw [e, core_add_int_mul hb]
  let P : Path (Γ 0) (R (Γ 0)) :=
    { toFun := fun u => Γ (2 * π * u)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa using hΓ2 }
  let D : Path (b (c * 0 / p)) (R (b (c * 0 / p))) :=
    { toFun := fun u => b (c * (2 * π * u) / p)
      continuous_toFun := (continuous_core hb).comp (by fun_prop)
      source' := by simp
      target' := by simpa using hcore 0 }
  obtain ⟨δ⟩ := PathConnectedSpace.joined (Γ 0) (b (c * 0 / p))
  have hPD : P.Homotopic (δ.trans (D.trans (δ.map R.continuous).symm)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  -- the loops below
  have hR' : ∀ x, LensSpace.mk p q x = LensSpace.mk p q (R x) := fun x => (hRf x).symm
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap ((P.map hf).cast rfl (hR' _))
  obtain ⟨ℓ', hℓ'⟩ := exists_circleMap ((D.map hf).cast rfl (hR' _))
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_circleMap
    ((δ.map hf).trans (((D.map hf).cast rfl (hR' _)).trans (δ.map hf).symm))
  obtain ⟨H⟩ : ℓ.Homotopic ℓ' := by
    refine (homotopic_of_path_homotopic ?_ hℓ hℓ₁).trans (homotopic_of_conj _ _ hℓ₁ hℓ')
    refine ((hPD.map ⟨_, hf⟩).pathCast rfl (hR' _)).trans (of_eq (Path.ext (funext fun t => ?_)))
    rw [Path.cast_coe, Path.map_trans, Path.map_trans]
    refine Path.trans_apply_congr (fun _ => rfl) (fun u => ?_) t
    exact Path.trans_apply_congr (γ₂ := ((δ.map R.continuous).symm).map hf)
      (γ₂' := (δ.map hf).symm) (fun _ => rfl) (fun v => hRf _) u
  have hall : ∀ {g : ℝ → LensSpace p q} {L : C(Circle, LensSpace p q)},
      (∀ t, g (t + 2 * π) = g t) → (∀ u : I, L (Circle.exp (2 * π * u)) = g (2 * π * u)) →
        ∀ t, L (Circle.exp t) = g t := fun {g L} hg hL t => by
    have hg' : Function.Periodic g (2 * π) := hg
    have ht : t = 2 * π * Int.fract (t / (2 * π)) + ⌊t / (2 * π)⌋ * (2 * π) := by
      rw [mul_comm (2 * π), ← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ (by positivity)]
    rw [ht, hg'.int_mul _ _, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact hL ⟨Int.fract (t / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨⟨fun x => H (x.1, Circle.exp x.2), by fun_prop⟩, fun t => ?_, fun t => ?_, fun s t => ?_⟩
  · show H (0, Circle.exp t) = _
    rw [H.apply_zero]
    refine hall hper (fun u => (hℓ u).trans (hΓ _ ⟨by have := u.2.1; positivity, ?_⟩)) t
    nlinarith [u.2.2, Real.pi_pos]
  · show H (1, Circle.exp t) = _
    rw [H.apply_one]
    exact hall (g := fun t => LensSpace.mk p q (b (c * t / p)))
      (fun t => by rw [hcore, hRf]) hℓ' t
  · show H (s, _) = H (s, _)
    rw [Circle.exp_add_two_pi]

end FurtherTheorems.BergeKnots
