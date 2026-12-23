/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ThomForm
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.SymbolProduct

/-!
# Thom classes of fixed spaces

The group fixes a vector space with coordinates and acts trivially on its spinors.  The Thom class
does not depend on the form, so that we can take the sum of the squares of the coordinates.  Then it
is the product of the Bott elements of the coordinates, up to a sign.

## Main results

* `KTheory.SpaceK.exists_pullFixed_scalarThomClass`: the product of the Bott elements.
-/

noncomputable section

open Matrix Topology
open scoped OnePoint

namespace KTheory.SpaceK

variable {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [LocallyCompactSpace V] [MulAction K V] [ContinuousSMul K V] {q : V → ℝ} (S : SpinorModule K V q)
  (hS : ∀ k, S.rep k = 1) (hV : ∀ (k : K) (v : V), k • v = v) {n : ℕ} (e : V ≃L[ℝ] (Fin n → ℂ))

variable (K) in
/-- Complex coordinates as a sum of lines. -/
def toLines : V ≃ₜ FixedLines K n :=
  e.toHomeomorph.trans (Homeomorph.piCongrRight fun _ => (WeightLine.toComplex 1).symm)

universe w

include hS in
/-- **The Thom class of a fixed space is the product of the Bott elements** of its coordinates, up
to a sign. -/
theorem exists_pullFixed_scalarThomClass : ∃ ε : ℤˣ, ∀ {X : Type w} [TopologicalSpace X]
    [CompactSpace X] (c : Fin n → C(X, OnePoint (WeightLine (1 : K →ₜ* Circle))))
    (C : C(X, OnePoint V)), IsCollapse c (((toLines K e).onePointCongr : C(_, _)).comp C) →
      pullFixed hV C S.scalarThomClass =
        (ε : ℤ) • ∏ i, pullFixed smul_line (c i) (bottElement 1) := by
  obtain ⟨S', hS', hrep⟩ := S.exists_form
    (T := (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toLinearMap ∘ₗ e.toLinearMap)
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.injective.comp e.injective)
    (fun k v => by rw [hV]) (q' := fun v => linesNorm (e v)) fun v => by
      rw [EuclideanSpace.norm_sq_eq]
      simp [linesNorm]
  have he (k : K) (v : V) (i : Fin n) : e (k • v) i = ((1 : K →ₜ* Circle) k : ℂ) * e v i := by
    rw [hV]
    simp
  have hL := S'.isLinearSymbol e he fun _ => rfl
  have hr : S'.evenRep = 1 := MonoidHom.ext fun k =>
    (congrArg (fun M : Matrix _ _ ℂ => M.submatrix Subtype.val Subtype.val) (hrep k (hS k))).trans
      (submatrix_one _ Subtype.val_injective)
  have hr' : S'.oddRep = 1 := MonoidHom.ext fun k =>
    (congrArg (fun M : Matrix _ _ ℂ => M.submatrix Subtype.val Subtype.val) (hrep k (hS k))).trans
      (submatrix_one _ Subtype.val_injective)
  obtain ⟨ε, hε⟩ := exists_pullFixed_symbolClass hL hr hr' (S'.card_parts e)
  refine ⟨ε, fun {X} _ _ c C hC => ?_⟩
  have hf (k : K) (v : V) : toLines K e (k • v) = k • toLines K e v := by
    rw [hV, smul_lines]
  have h : S'.scalarThomClass =
      (hL.isProperSymbol.comp_homeomorph (toLines K e) hf).symbolClass _ _ :=
    symbolClass_congr _ _ (funext fun v => congrArg S'.halfClifford (e.symm_apply_apply v).symm)
      rfl S'.continuous_evenRep S'.continuous_oddRep
  rw [← hε c _ hC, ← hS', h, ← hL.isProperSymbol.map_symbolClass_comp _ hf]
  exact k0_map_map_eq _ _ _ _ _ _ (fun _ => rfl) _

end KTheory.SpaceK
