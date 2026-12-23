/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointRatios

/-!
# Generators on charts

Let a scheme be glued from the quotients of charts modulo a group.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.isGenerator_pull`: a section of a line bundle generates
  its inverse image on a chart that it cuts out.
-/

universe u v w

open CategoryTheory AlgebraicGeometry

/-- The section that cuts out a chart generates the line bundle there. -/
theorem AlgebraicGeometry.QuotientCharts.Quotient.isGenerator_pull {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] {Y : Type w} [Category.{v} Y]
    {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
    {A : QuotientCharts H π ι} (Q : A.Quotient) {N : Q.pt.left.Modules} [N.IsQuasicoherent]
    (hN : N.IsInvertible) {σ : ι → Γ(N, ⊤)}
    (hσ : ∀ i, (Scheme.Modules.nonvanishingLocus N (σ i) : Set Q.pt.left) =
      Set.range (Q.chart i).left) (i : ι) :
    Scheme.Modules.IsGenerator ((Q.pullModule N).obj (A.obj i)) (Q.pull N (σ i) (A.obj i)) := by
  have h : ⊤ ≤ Q.toPt (A.obj i) ⁻¹ᵁ Scheme.Modules.nonvanishingLocus N (σ i) := fun x _ ↦ by
    change Q.toPt (A.obj i) x ∈ (Scheme.Modules.nonvanishingLocus N (σ i) : Set Q.pt.left)
    rw [hσ, show Q.toPt (A.obj i) = _ from congrArg (·.left) (Q.q_obj i)]
    exact ⟨_, rfl⟩
  have h₁ := (isGenerator_res_nonvanishingLocus hN (σ i)).pullbackSection_of_le
    (Q.toPt (A.obj i)) hN.isQuasicoherent h
  rw [Scheme.Modules.pullbackSection_res] at h₁
  exact (Scheme.Modules.res_self _).subst (motive := fun s ↦ Scheme.Modules.IsGenerator _ s) h₁
