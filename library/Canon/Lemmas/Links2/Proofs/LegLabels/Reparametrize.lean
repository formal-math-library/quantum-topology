/-
Linear changes of the colours on the legs of Jacobi diagrams, in the proofs and officially.
-/
import Canon.Lemmas.Links2.LegLabels.Reparametrize
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesTranslation

/-!
# Linear changes of the colours on the legs

The proofs replace the colours on the legs of Jacobi diagrams linearly, by a matrix of scalars, when
there are finitely many new colours.  The official change of variables takes a combination of new
colours for every old one and needs no finiteness.  For finitely many new colours a matrix is the
same as such a family of combinations, and then the two operations agree, on diagrams and on series.

## Main results

* `Published2.Links.LegLabels.mixHom_eq_reparametrize`,
  `Published2.Links.LegLabels.reparametrize_eq_mixHom`: changes of colours on diagrams.
* `Published2.Links.LegLabels.mix_eq_reparametrizeSeries`,
  `Published2.Links.LegLabels.reparametrizeSeries_eq_mix`: changes of colours on series.
-/

open FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace Published2.LegLabels

noncomputable section

namespace Published2.Links.LegLabels

universe u

variable {k : Type u} [CommRing k] {C D : Type} [Fintype D]

/-- **Linear changes of the colours of diagrams.** For finitely many new colours, the official
change of variables for a family of combinations `M` of new colours is the map of the proofs for
the matrix of their coefficients. -/
theorem reparametrize_eq_mixHom (M : C → D →₀ k) :
    (reparametrize M).toLinearMap = mixHom fun c => M c := by
  classical
  refine hom_ext fun n L _ _ G col => ?_
  rw [AlgHom.toLinearMap_apply, reparametrize_of_eq_sum, mixHom_of]

/-- Every linear change of colours of the proofs, given by a matrix `M`, is the official change of
variables for the combinations with the coefficients `M`. -/
theorem mixHom_eq_reparametrize (M : C → D → k) :
    mixHom M = (reparametrize fun c => Finsupp.equivFunOnFinite.symm (M c)).toLinearMap := by
  rw [reparametrize_eq_mixHom]
  rfl

/-- **Linear changes of the colours of series.** For finitely many new colours, the official change
of variables on series for a family of combinations `M` of new colours is the map of the proofs for
the matrix of their coefficients. -/
theorem reparametrizeSeries_eq_mix (M : C → D →₀ k) :
    reparametrizeSeries M = JacobiSeries.mix fun c => M c := by
  refine AlgHom.ext fun x => GradedCompletion.ext fun n => ?_
  rw [reparametrizeSeries, JacobiSeries.mix, GradedCompletion.component_map,
    GradedCompletion.component_map]
  exact LinearMap.congr_fun (reparametrize_eq_mixHom M) _

/-- Every linear change of colours of series in the proofs, given by a matrix `M`, is the official
change of variables for the combinations with the coefficients `M`. -/
theorem mix_eq_reparametrizeSeries (M : C → D → k) :
    JacobiSeries.mix M = reparametrizeSeries fun c => Finsupp.equivFunOnFinite.symm (M c) := by
  rw [reparametrizeSeries_eq_mix]
  rfl

end Published2.Links.LegLabels

end
