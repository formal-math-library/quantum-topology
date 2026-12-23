import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordParts
import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Canon.Lemmas.StrandChord.GroupLikeSeries

/-!
# Series of chord diagrams whose coproduct is their square

Read as series of Jacobi diagrams on the strands, they are group-like.

## Main results

* `FurtherNotions.BracketedIntegral.mem_groupLikeSeries`
-/

open scoped TensorProduct

noncomputable section

namespace FurtherNotions.BracketedIntegral

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace Jacobi.Strands StrandChord
open PowerSeries (coeff)

variable {K : Type*} [CommRing K] {m : ℕ}

/-- The splitting of a chord diagram, read as a Jacobi diagram. -/
theorem splitHom_chords {c : ChordAlgebra K (Fin m) →ₗ[K] StrandSpace K (Fin m)}
    (hc : ∀ D, c (.of K _ D) = of K _ (chordTangle D)) (x : ChordAlgebra K (Fin m)) :
    splitHom K (Fin m) (c x) = TensorProduct.map c c (ChordAlgebra.comul K (Fin m) x) := by
  refine LinearMap.congr_fun (f := (splitTensor K (Fin m)).comp c)
    (g := (TensorProduct.map c c).comp (ChordAlgebra.comul K (Fin m)))
    (LinearMap.ext_on_range (ChordAlgebra.span_range_of K) fun D => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, ChordAlgebra.comul_of, map_sum, splitTensor,
    splitMap_of, splitSum_chordTangle]
  exact Finset.sum_congr rfl fun C _ => by rw [TensorProduct.map_tmul, hc, hc]; rfl

/-- **A series of chord diagrams whose coproduct is its square is group-like** as a series of Jacobi
diagrams. -/
theorem mem_groupLikeSeries {W : CompletedChordAlgebra K (Fin m)}
    (hW : CompletedChordAlgebra.IsComulSquare K W)
    {G : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))}
    (hG : ∀ d, GradedCompletion.component _ d G =
      (completedChordsToJacobi K (fun _ : Fin m => false) W).1 d) :
    G ∈ groupLikeSeries K (Fin m) := by
  obtain ⟨c, hc, e⟩ : ∃ c : ChordAlgebra K (Fin m) →ₗ[K] StrandSpace K (Fin m),
      (∀ D, c (.of K _ D) = of K _ (chordTangle D)) ∧
        ∀ d, coeff d G.1 = c (GradedCompletion.component (ChordAlgebra.degreePart K _) d W) :=
    ⟨chordsToJacobi K fun _ => false, chordsToJacobi_of K _, hG⟩
  refine PowerSeries.ext fun d => ?_
  have h : splitHom K (Fin m) (coeff d G.1) = ∑ p ∈ Finset.antidiagonal d,
      coeff p.1 G.1 ⊗ₜ[K] coeff p.2 G.1 := by
    simp only [e, splitHom_chords hc, hW d, map_sum, TensorProduct.map_tmul]
  rw [squareSeries, PowerSeries.coeff_mul]
  refine (PowerSeries.coeff_map _ _ _).trans (h.trans (Finset.sum_congr rfl fun p _ => ?_))
  refine Eq.trans ?_ (congrArg₂ (· * ·) (PowerSeries.coeff_map _ _ _)
    (PowerSeries.coeff_map _ _ _)).symm
  simp

end FurtherNotions.BracketedIntegral
