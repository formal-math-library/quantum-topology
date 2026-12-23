/-
Boundary fields of one piece as boundary fields of a glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction
import Canon.Lemmas.Manifold.SumForm

/-!
# Boundary fields of one piece

A form on the boundary of the first piece that vanishes off the `A`-part vanishes on the seam, so
it is a form on the boundary of the glued manifold, zero on the part from the second piece.

## Main definitions

* `FurtherProofs.outerForm`: this form.

## Main results

* `FurtherProofs.restrict_outerForm`: its restrictions to the pieces.
* `FurtherProofs.extDeriv_outerForm`: its exterior derivative.
* `FurtherProofs.eventually_outerForm_eq_zero`: where it vanishes.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open BVBFV Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {q : ℕ}

/-- A form on the boundary of the first piece and zero on the second give one on the boundary of
the glued manifold. -/
theorem exists_outerForm (α : formsOn P₁ P₁.aPart q) :
    ∃ β : formsOn P P.aPart q, β.1 = pullback (𝓡 n) (𝓡 n) G.outer (sumForm α.1 0) := by
  obtain ⟨θ, hθ, h₁, h₂⟩ := exists_sum_form (M := P₁.N) (M' := P₂.N) α.2.1
    (isSmoothForm_zero (I := 𝓡 n) (M := P₂.N) (V := ℝ) (k := q))
  obtain rfl : θ = sumForm α.1 0 := by
    rw [← BoundaryGluing.sumForm_pullback θ, h₁, h₂]
  refine ⟨⟨_, hθ.pullback G.outer_spec.1, fun y hy => ?_⟩, rfl⟩
  refine BoundaryKernel.pullback_eq_zero_apply ?_
  rw [G.outer_spec.2.2.2.2, Set.mem_preimage] at hy
  rcases h : G.outer y with z | z
  · exact α.2.2 z fun hz => hy (Or.inl ⟨z, hz, h.symm⟩)
  · rfl

/-- A boundary form of the first piece on the boundary of the glued manifold. -/
def outerForm (α : formsOn P₁ P₁.aPart q) : formsOn P P.aPart q :=
  (exists_outerForm G α).choose

/-- Forms on the `A`-part vanish on the seam. -/
theorem eq_zero_on_seam (α : formsOn P₁ P₁.aPart q) (s : G.S) : α.1 (G.seam₁ s) = 0 :=
  α.2.2 _ (G.seam₁_spec.2.2.2.2 (Set.mem_range_self s))

/-- **The restrictions to the pieces.** -/
theorem restrict_outerForm (α : formsOn P₁ P₁.aPart q) :
    G.restrictLeft G.outer_aPart_left q (outerForm G α) = α ∧
      G.restrictRight G.outer_aPart_right q (outerForm G α) = 0 := by
  obtain ⟨h₁, h₂⟩ := G.restrict_unique G.outer_aPart_left G.outer_aPart_right (outerForm G α) α 0
    (fun s => ⟨eq_zero_on_seam G α s, rfl⟩) (exists_outerForm G α).choose_spec
  exact ⟨h₁.symm, h₂.symm⟩

/-- **The exterior derivative** is that of the form on the piece. -/
theorem extDeriv_outerForm (α : formsOn P₁ P₁.aPart q) (α' : formsOn P₁ P₁.aPart (q + 1))
    (h : α'.1 = extDeriv (𝓡 n) α.1) :
    (outerForm G α').1 = extDeriv (𝓡 n) (outerForm G α).1 := by
  obtain ⟨θ, hθ, h₁, h₂⟩ := exists_sum_form (M := P₁.N) (M' := P₂.N) α.2.1
    (isSmoothForm_zero (I := 𝓡 n) (M := P₂.N) (V := ℝ) (k := q))
  have hs : θ = sumForm α.1 0 := by
    rw [← BoundaryGluing.sumForm_pullback θ, h₁, h₂]
  have h0 : extDeriv (𝓡 n) (0 : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) = 0 :=
    (extDerivLinear (𝓡 n) P₂.N q).map_zero
  rw [show (outerForm G α).1 = pullback (𝓡 n) (𝓡 n) G.outer θ from
      (exists_outerForm G α).choose_spec.trans (by rw [hs]), extDeriv_pullback hθ G.outer_spec.1,
    ← BoundaryGluing.sumForm_pullback (extDeriv (𝓡 n) θ), ← extDeriv_pullback hθ ContMDiff.inl,
    ← extDeriv_pullback hθ ContMDiff.inr, h₁, h₂, h0, ← h]
  exact (exists_outerForm G α').choose_spec

/-- Multiples of boundary forms of the first piece. -/
theorem outerForm_smul (r : ℝ) (α : formsOn P₁ P₁.aPart q) :
    outerForm G (r • α) = r • outerForm G α := by
  have h : sumForm (P₂ := P₂) (r • α.1) 0 = r • sumForm (P₂ := P₂) α.1 0 := by
    funext x
    rcases x with z | z
    · rfl
    · exact (smul_zero r).symm
  refine Subtype.ext ((exists_outerForm G (r • α)).choose_spec.trans ?_)
  refine Eq.trans ?_ (congrArg (r • ·) (exists_outerForm G α).choose_spec.symm)
  exact (congrArg (pullback (𝓡 n) (𝓡 n) G.outer) h).trans (pullback_smul ..)

/-- The form vanishes near a point if that on the piece does near its image. -/
theorem eventually_outerForm_eq_zero (α : formsOn P₁ P₁.aPart q) {y : P.N}
    (h : ∀ z, G.outer y = Sum.inl z → ∀ᶠ x in 𝓝 z, α.1 x = 0) :
    ∀ᶠ x in 𝓝 y, (outerForm G α).1 x = 0 := by
  have h' : ∀ᶠ x in 𝓝 (G.outer y), sumForm (P₂ := P₂) α.1 0 x = 0 := by
    rcases hy : G.outer y with z | z
    · rw [nhds_inl, Filter.eventually_map]
      exact h z hy
    · rw [nhds_inr, Filter.eventually_map]
      exact Filter.Eventually.of_forall fun x => rfl
  filter_upwards [G.outer_spec.1.continuous.continuousAt.eventually h'] with x hx
  rw [show (outerForm G α).1 = _ from (exists_outerForm G α).choose_spec]
  exact BoundaryKernel.pullback_eq_zero_apply hx

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
