import Canon.Lemmas.FurtherTheory.StolzTeichner.CirclePairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.PfaffianLine
import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusSpinors

/-!
# The Pfaffian line of a torus

In a fermionic twist the line of the torus with periodic spin structure is odd, the lines of the
others are even.  The rotation of the square torus has two lifts to its spinors, and each acts on
the line by its own factor.

## Main results

* `FurtherTheory.SuperTorus.exists_isFreeOn_periodic`: the line of the periodic spin structure.
* `FurtherTheory.SuperTorus.exists_isFreeOn_torus`: the lines of the other spin structures.
* `FurtherTheory.SuperTorus.map_squareMap`: the rotation of the square torus.
-/

open TopologicalSpace Set Module
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

namespace SuperTorus

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im} {s : ℤˣ × ℤˣ}
  {T : Twist.{0} 𝓘(ℝ, Unit) Unit} (F : Fermion T)

include F in
/-- The line of the torus with periodic spin structure is odd. -/
theorem exists_isFreeOn_periodic : ∃ e : (T.obj (pointTorus hτ h0 1)).sections ⊤,
    (T.obj (pointTorus hτ h0 1)).IsFreeOn e ∧ (T.obj (pointTorus hτ h0 1)).HasDegree e 1 := by
  have := Module.finite_of_finrank_pos (finrank_periodic (hτ := hτ) (h0 := h0) ▸ one_pos)
  exact F.exists_isFreeOn isPoint_superDomain _ finrank_periodic

include F in
/-- The lines of the other tori are even. -/
theorem exists_isFreeOn_torus (hs : s ≠ 1) : ∃ e : (T.obj (pointTorus hτ h0 s)).sections ⊤,
    (T.obj (pointTorus hτ h0 s)).IsFreeOn e ∧ (T.obj (pointTorus hτ h0 s)).HasDegree e 0 := by
  have key : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (W : Submodule ℂ M), W = ⊥ →
      Module.Finite ℂ W ∧ finrank ℂ W = 0 := by
    rintro M _ _ _ rfl
    exact ⟨inferInstance, finrank_bot ℂ M⟩
  obtain ⟨_, hk⟩ := key _ (closedSpinors_pointTorus (hτ := hτ) (h0 := h0) hs)
  exact F.exists_isFreeOn isPoint_superDomain _ hk

/-- The rotation of the square torus by `v` multiplies the forms of degree `k` on its harmonic
spinors by `v ^ k`. -/
theorem relates_squareMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) {k : ℕ} {d d' :
    (pointTorus (τ := fun _ => Complex.I) contDiffOn_const im_I_pos 1).closedSpinors [⋀^Fin k]→ₗ[ℂ]
      ℂ} : Fermion.Relates (squareMap hv).toMap d d' ↔ d' = (v : ℂ) ^ k • d := by
  have h {M : Type} [AddCommGroup M] [Module ℂ M] (x y : M) :
      x = ((v⁻¹ : Circle) : ℂ) ^ k • y ↔ y = (v : ℂ) ^ k • x := by
    rw [Circle.coe_inv, inv_pow, eq_inv_smul_iff₀ (pow_ne_zero _ v.coe_ne_zero), eq_comm]
  exact (Fermion.relates_iff_smul (squareMap hv).toMap fun _ ha =>
    isPullback_squareMap hv ha).trans (h d d')

include F in
/-- The rotation of the square torus by `v` multiplies its line by `v`. -/
theorem map_squareMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I)
    (x : (T.obj (pointTorus contDiffOn_const im_I_pos 1)).sections ⊤) :
    (T.map (squareMap hv)).app ⊤ x = (v : ℂ) • x := by
  have hk := finrank_periodic (τ := fun _ => Complex.I) (hτ := contDiffOn_const) (h0 := im_I_pos)
  have := Module.finite_of_finrank_pos (hk ▸ one_pos)
  refine (F.map_eq_smul isPoint_superDomain _ (squareMap hv) (Circle.coe_ne_zero v⁻¹)
    (fun a ha => isPullback_squareMap hv ha) x).trans ?_
  rw [hk, pow_one, Circle.coe_inv, inv_inv]

end SuperTorus

end FurtherTheory

end
