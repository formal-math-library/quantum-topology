/-
The Liouville form of ℂ³.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactArea
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# The Liouville form of `ℂ³`

The standard form of `ℂ³` is the derivative of a one-form that vanishes on `ℝ³`.

## Main definitions and results

* `SkeinCount.FlatPair.liouville`: the one-form.
* `SkeinCount.FlatPair.vanishesOn_liouville`: it vanishes on `ℝ³`.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinCount.FlatPair

open SkeinsOnBranes.Flat

/-- The one-form `½ ∑ (x dy - y dx)` of `ℂ³`. -/
def liouville : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 / 2 : ℝ) • form.curryLeft

/-- The values of the one-form `½ ∑ (x dy - y dx)`. -/
theorem liouville_apply (z v : Fin 3 → ℂ) : liouville z ![v] = 1 / 2 * form ![z, v] := rfl

/-- The one-form is smooth. -/
theorem isSmoothForm_liouville : IsSmoothForm 𝓘(ℝ, Fin 3 → ℂ) (M := Fin 3 → ℂ) liouville :=
  (isSmoothForm_self_iff _).2 liouville.contDiff

/-- The standard symplectic form is the derivative of the one-form. -/
theorem extDeriv_liouville :
    symplectic.toFun = Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℂ) (M := Fin 3 → ℂ) liouville := by
  rw [extDeriv_self]
  funext z
  show form = _root_.extDeriv liouville z
  rw [_root_.extDeriv, liouville.fderiv, liouville,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- It vanishes on `ℝ³`. -/
theorem vanishesOn_liouville {L : Set (Fin 3 → ℂ)} (hL : L ⊆ range real) :
    VanishesOn (X := Fin 3 → ℂ) liouville L := by
  intro γ hγ hd
  have him : ∀ (k : Fin 3), ∀ᶠ t in 𝓝 (0 : ℝ), (γ t k).im = 0 := fun k => hγ.mono fun t ht => by
    obtain ⟨x, hx⟩ := hL ht
    rw [← hx, real_apply, Complex.ofReal_im]
  have hv : ∀ k, (fderiv ℝ γ 0 1 k).im = 0 := fun k => by
    have h1 := (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ)
      k)).hasFDerivAt.comp (0 : ℝ) hd.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun _ : ℝ => (0 : ℝ)) _ 0 := h1.congr_of_eventuallyEq
      ((him k).mono fun t ht => ht.symm)
    exact DFunLike.congr_fun (h2.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ))) 1
  have h0 : form ![γ 0, fderiv ℝ γ 0 1] = 0 := by
    rw [form_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hv k, (him k).self_of_nhds]; ring
  rw [mfderiv_eq_fderiv]
  exact (liouville_apply _ _).trans ((congrArg (1 / 2 * ·) h0).trans (mul_zero _))

end SkeinCount.FlatPair
