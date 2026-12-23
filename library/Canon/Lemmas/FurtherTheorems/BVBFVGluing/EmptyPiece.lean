/-
Lemmas on the gluing with an empty piece and on maps of the interval.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.IntervalForms
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyModel

/-!
# The seam and the classes of a gluing with an empty piece

A manifold is glued from the empty one and itself along nothing.  An integral over this seam is
zero, and a compatible identification keeps every class of the manifold.

The map of the unit interval onto one of its halves halves the length form.

## Main results

* `FurtherTheorems.BVBFVGluing.integral_emptyGluing`
* `FurtherTheorems.BVBFVGluing.componentA_emptyGluing`
* `FurtherTheorems.BVBFVGluing.componentB_emptyGluing`
* `FurtherTheorems.BVBFVGluing.pullback_halfMap_dt`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV BVBFV.EmptyModel BVBFV.IntervalModel FieldTheoryResults.BVBFV.EmptyPieceModel
open Manifold.IntervalForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P : PolarisedManifold n}

/-- An integral over nothing is zero. -/
theorem integral_emptyGluing {k : ℕ}
    (α : (x : (emptyGluing P).S) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 n) (emptyGluing P).seamOrientation α = 0 := by
  unfold Manifold.integral
  split_ifs
  · exact finsum_eq_zero_of_forall_eq_zero fun c => (c : Empty).elim
  · rfl

variable {b₁ : ∀ g h, ResidualFields (emptyPiece n) g →ₗ[ℝ] ResidualFields (emptyPiece n) h →ₗ[ℝ] ℝ}
  {b₂ b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual (emptyPiece n) P g}

/-- An `A`-class is its component on the piece. -/
theorem componentA_emptyGluing (h : IsCompatibleIdentification (emptyGluing P) b₁ b₂ b Φ) (p : ℕ)
    (x : P.cohomologyA p) : componentA P p (Φ _ (residualA P p x)).2 = x := by
  obtain ⟨α, rfl⟩ := classA_surjective P p x
  obtain ⟨α', α₂, -, h₂, e₂, e'⟩ := (h.2.2.2.1 _ α 0 (funext fun x => (x : Empty).elim)).2
    (funext fun x => (x : Empty).elim)
  rw [e₂, ← e']
  exact congrArg _ (Subtype.ext (Subtype.ext (h₂.trans (Manifold.pullback_id _))))

/-- A `B`-class is its component on the piece. -/
theorem componentB_emptyGluing (h : IsCompatibleIdentification (emptyGluing P) b₁ b₂ b Φ) (q : ℕ)
    (y : P.cohomologyB q) : componentB P q (Φ _ (residualB P q y)).2 = y := by
  obtain ⟨β, rfl⟩ := classB_surjective P q y
  exact (h.2.2.2.2 _ β β (Manifold.pullback_id _).symm).1

/-- A smooth map of the unit interval, as a map of the polarised manifold. -/
def intervalMap {f : unitInterval → unitInterval} (hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f) :
    C^∞⟮𝓡∂ (0 + 1), (interval Set.univ).M; 𝓡∂ (0 + 1), (interval Set.univ).M⟯ :=
  ⟨f, hf⟩

/-- The length form of the interval is halved on a half of it. -/
theorem pullback_halfMap_dt (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Manifold.pullback (𝓡∂ 1) (𝓡∂ 1) (halfMap a ha) dt = (1 / 2 : ℝ) • dt := by
  refine (Manifold.extDeriv_pullback isSmoothForm_ofFun_coe (contMDiff_halfMap a ha)).symm.trans ?_
  funext z
  ext v
  refine (extDeriv_ofFun_comp_apply z (F := fun s : ℝ => a + 1 / 2 * s)
    (((hasDerivAt_id _).const_mul (1 / 2 : ℝ)).const_add a) v).trans ?_
  show _ = (1 / 2 : ℝ) * dt z v
  rw [dt_apply]
  ring

end FurtherTheorems.BVBFVGluing

end
