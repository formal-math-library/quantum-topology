/-
The conjecture of Kronheimer and Mrowka reduced to one grid diagram of each knot.
-/
import Canon.Lemmas.Dowlin.Reduction
import Canon.Lemmas.GaugeAnalysis.KnotSummands
import Canon.Lemmas.KnotFloer.EulerCharacteristic
import Canon.Lemmas.KnotFloer.HatInvariance
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Instanton knot homology and knot Floer homology: what is left of the conjecture

The conjecture of Kronheimer and Mrowka says of a knot `K` that data for its instanton knot
homology exist, that for all of them the homology is a finite-dimensional direct sum of the
summands `KHI(K, i)`, and that these are isomorphic to the groups `HFK-hat(K, i) ⊗ ℂ` of every grid
diagram of `K`.  Proved here are the finiteness, the independence of the summands, the existence of
grid diagrams with sign assignments, and that all of them have the same ranks.  So the conjecture
for `K` is equivalent to three claims: data exist, the summands span, and their dimensions are the
ranks of the hat homology of one grid diagram.

## Main results

* `FurtherProofs.nonempty_hatSum_linearEquiv`: the hat homology in one Alexander grading depends
  only on the knot.
* `FurtherProofs.khi_conjecture_iff`: what is left of the conjecture.
-/

open scoped Manifold DirectSum TensorProduct
open Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The hat knot Floer homology of a grid diagram in one Alexander grading, over all Maslov
gradings, is finitely generated. -/
theorem finite_hatSum {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (i : ℤ) :
    Module.Finite ℤ (⨁ d : ℤ, KnotFloer.hatHomology G S u (d : ℚ) i) := by
  have : ∀ d : ℤ, Module.Finite ℤ (KnotFloer.hatHomology G S u (d : ℚ) i) := fun d =>
    KnotFloer.finite_hatHomology G S u d i
  exact Grid.finite_directSum_of_finite_nontrivial (R := ℤ)
    (fun d : ℤ => KnotFloer.hatHomology G S u (d : ℚ) i)
    ((KnotFloer.finite_setOf_nontrivial_hatHomology G S u).preimage
      (f := fun d : ℤ => ((d : ℚ), i)) fun a _ b _ h => by simpa using h)

/-- The hat knot Floer homology in one Alexander grading is the same for any two grid diagrams of a
knot, sign assignments and columns. -/
theorem nonempty_hatSum_linearEquiv {n n' : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'}
    (hG : G.Presents K) (hG' : G'.Presents K) (S : Grid.SignAssignment n)
    (S' : Grid.SignAssignment n') (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (i : ℤ) :
    Nonempty ((⨁ d : ℤ, KnotFloer.hatHomology G S u (d : ℚ) i) ≃ₗ[ℤ]
      ⨁ d : ℤ, KnotFloer.hatHomology G' S' u' (d : ℚ) i) :=
  ⟨(DFinsupp.mapRange.addEquiv fun d : ℤ =>
    (KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G G' hG hG' S S' u u' d
      i).some).toIntLinearEquiv⟩

/-- The complex dimension of `A ⊗ ℂ` is the rank of `A`. -/
theorem finrank_complex_tensor (A : Type*) [AddCommGroup A] :
    finrank ℂ (ℂ ⊗[ℤ] A) = finrank ℤ A :=
  (TensorProduct.isBaseChange ℤ A ℂ).finrank_eq

/-- **What is left of the conjecture of Kronheimer and Mrowka.**  The conjecture holds for the knot
`K` exactly when data for its instanton knot homology exist and for each of them the summands span
the homology and have the ranks of the hat knot Floer homology of one grid diagram as their
dimensions. -/
theorem khi_conjecture_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (Nonempty (KnotData K) ∧
      (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K ∧ Nonempty (Grid.SignAssignment n)) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧
          iSupIndep D.khi ∧ ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K →
            ∀ (S : Grid.SignAssignment n)
              (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (i : ℤ),
              Nonempty (↥(D.khi i) ≃ₗ[ℂ]
                (ℂ ⊗[ℤ] (⨁ d : ℤ, KnotFloer.hatHomology G S u (d : ℚ) i)))) ↔
      Nonempty (KnotData K) ∧ ∀ D : KnotData K,
        D.knotHomology ≤ ⨆ i, D.khi i ∧
          ∃ (n : ℕ) (G : Grid.Diagram n) (S : Grid.SignAssignment n)
            (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}), G.Presents K ∧
              ∀ i : ℤ, finrank ℂ ↥(D.khi i) =
                finrank ℤ (⨁ d : ℤ, KnotFloer.hatHomology G S u (d : ℚ) i) := by
  constructor
  · rintro ⟨hD, ⟨n, G, hG, ⟨S⟩⟩, h⟩
    refine ⟨hD, fun D => ⟨(h D).2.1.ge, n, G, S, ⟨fun c => c.out, fun c => Quotient.out_eq c⟩, hG,
      fun i => ?_⟩⟩
    obtain ⟨e⟩ := (h D).2.2.2 n G hG S ⟨fun c => c.out, fun c => Quotient.out_eq c⟩ i
    rw [e.finrank_eq, finrank_complex_tensor]
  · rintro ⟨hD, h⟩
    refine ⟨hD, KnotFloer.exists_grid_with_signs K, fun D => ?_⟩
    have hfin := GaugeAnalysis.finiteDimensional_khi D
    refine ⟨hfin, le_antisymm (GaugeAnalysis.iSup_khi_le D) (h D).1, GaugeAnalysis.iSupIndep_khi D,
      fun n G hG S u i => ?_⟩
    obtain ⟨n', G', S', u', hG', hrank⟩ := (h D).2
    obtain ⟨e⟩ := nonempty_hatSum_linearEquiv hG hG' S S' u u' i
    have := finite_hatSum G S u i
    have : FiniteDimensional ℂ ↥(D.khi i) :=
      Submodule.finiteDimensional_of_le (inf_le_left : D.khi i ≤ _)
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    exact (hrank i).trans (e.finrank_eq.symm.trans (finrank_complex_tensor _).symm)

end FurtherProofs

end
