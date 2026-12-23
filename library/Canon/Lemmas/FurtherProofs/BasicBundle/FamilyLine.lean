/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.ChartValue
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedByWord

/-!
# Lines of bundles

The words that glue two bundles on a curve under a simply connected group are joined by a line of
words, so the two bundles are members of one family over the affine line.

## Main results

* `HopfAlgebra.CellDatum.exists_family_line`
-/

noncomputable section

open TensorProduct Polynomial HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

/-- Two bundles under a simply connected group are members of one family over the line. -/
theorem HopfAlgebra.CellDatum.exists_family_line {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) {C : TwoChartCurve k} (E : C.Disc) [Algebra.FiniteType k H]
    [Module.Finite ℤ X] [ConnectedSpace (PrimeSpectrum H)]
    [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (T T' : TwoChartTorsor H C k) :
    ∃ F : TwoChartTorsor H C k[X], Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
      Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T') := by
  obtain ⟨w, hw⟩ := D.exists_isGluedBy_word E hD T
  obtain ⟨w', hw'⟩ := D.exists_isGluedBy_word E hD T'
  have h (w : List (ι × k ⊗[k] C.A)) : D.word w ∈ D.elementary _ := list_prod_mem fun y hy ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
    exact D.x_mem_elementary _ _
  obtain ⟨v, hv⟩ := D.exists_word_eq (mul_mem (h w') (inv_mem (h w)))
  obtain ⟨W, h₁, h₀⟩ := D.exists_word_deformation v w
  obtain ⟨F, hF⟩ := TwoChartTorsor.exists_isGluedBy (D.word W)
  refine ⟨F, (hF.nonempty_hom_iff hw).2 ⟨1, 1, ?_⟩, (hF.nonempty_hom_iff hw').2 ⟨1, 1, ?_⟩⟩
  · simpa [D.map_word] using h₀
  · rw [D.map_word, h₁, D.word_append, hv]
    simp
