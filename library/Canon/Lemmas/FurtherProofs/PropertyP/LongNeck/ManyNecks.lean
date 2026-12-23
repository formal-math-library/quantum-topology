/-
Finitely many necks in a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutTubes
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.ProductNeck

/-!
# Finitely many necks

A twisted space contains finitely many disjoint necks with the same slices.  Then tubes are cut out
of the necks.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isComplement`: the tubes are cut out.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N M E' H' ι : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}

/-- **Tubes are cut out of a product part.**  The rest of the space is a half. -/
theorem TwistedHalf.IsTube.exists_isComplement [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction (Fin 2 → ℤˣ) M] [CompactSpace M] [Nonempty M]
    {g : Fin 3 → (y : M) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
    {B : M → Matrix (Fin 4) (Fin 4) ℝ} {b : M → ℍ[ℝ]} {c : N → ℍ[ℝ]} {φ : ℤˣ → N → M}
    {R : TwistedHalf (fun i y => -g i y) (fun y => -B y) b} {τ : R.toPiece → ℝ}
    {k : OpenPartialHomeomorph (ℝ × N) R.toPiece} (hR : R.IsTube f A c φ τ k) {X : TwistedSpace}
    {S : Set ℝ} {σ : X → ℝ} {j : OpenPartialHomeomorph (ℝ × N) X}
    (h : IsProductPart (Fin 2 → ℤˣ) f X.frame S σ A j) (hS : IsOpen S)
    (hc : ∀ t ∈ S, ∀ y, X.complexField (j (t, y)) = c y) (ha : Ioo (-12) 12 ⊆ S) :
    ∃ (L : TwistedHalf g B b) (l : L.toPiece → X.toPiece),
      L.IsComplement l fun x => j (3 * tubeTime ((k.symm x).1 / 3), (k.symm x).2) := by
  let θ : ℝ → ℝ := fun t => 3 * tubeTime (t / 3)
  have hθ : ∀ t, HasDerivAt θ (deriv tubeTime (t / 3)) t := fun t => by
    have h1 := (contDiff_tubeTime.differentiable (by simp) (t / 3)).hasDerivAt
    exact ((h1.comp t ((hasDerivAt_id t).div_const 3)).const_mul 3).congr_deriv (by ring)
  have hθS : ∀ t, θ t ∈ S := fun t => ha (abs_lt.1 (by
    rw [abs_mul, abs_of_pos three_pos]
    linarith [abs_tubeTime_lt (t / 3)]))
  obtain ⟨h1, h2⟩ := h.isPart_time (X := X.toPiece) hR.isProductPart hS (θ := θ)
    (contDiff_const.mul (contDiff_tubeTime.comp (contDiff_id.div_const 3)))
    (fun t => (hθ t).deriv ▸ deriv_tubeTime_pos _) hθS
  refine X.exists_isComplement_of_frame R hR.card_eq h1 (fun x hx => h2 x ?_) fun x _ => ?_
  · rw [hR.neckTime_eq] at hx
    have h3 : |τ x / 3| < 3 := by
      by_contra! h3
      rw [abs_div, abs_of_pos (three_pos (α := ℝ)), le_div_iff₀ three_pos] at h3
      rw [lineEndTime_eq (by linarith)] at hx
      linarith
    have h4 : tubeTime =ᶠ[𝓝 (τ x / 3)] id := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h3] with t ht
      exact tubeTime_eq_self (le_of_lt ht)
    rw [(hθ _).deriv, h4.deriv_eq, deriv_id]
  · obtain ⟨p, rfl⟩ : ∃ p, k p = x :=
      ⟨_, k.right_inv (hR.isProductPart.target_eq.superset (mem_univ _))⟩
    rw [hR.complexField_eq, k.left_inv (hR.isProductPart.mem_source (mem_univ _))]
    exact hc _ (hθS _) _

end FurtherProofs.PropertyP
