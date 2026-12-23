import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.CyclicWords
import Canon.Other.Proofs.FiniteType.KashiwaraVergne
import Canon.Published2.KashiwaraVergne.TwistedDifferential

/-!
# The differential `δ̃` on power series in one variable

The proofs use the map that sends a power series `a` in one variable to the class of
`a(x) + a(y) - a(log (exp x * exp y))` in the space of cyclic words in two variables.  It is the
official differential on cyclic words in one variable, at the class of `a(x)`.

## Main result

* `Published2.Links.KashiwaraVergne.trEquiv_twistedCoboundary`: the two maps agree.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

open KV KV.Ass

variable {K : Type*} [Field K]

/-- The values of a power series at a series without constant term agree. -/
theorem seriesEquiv_evalSeries {X : Type*} (a : PowerSeries K) (s : Canon.FreeSeries K X)
    (hs : Canon.GradedCompletion.component 0 s = 0) :
    seriesEquiv K X (Canon.GradedCompletion.evalSeries s hs a) =
      evalSeries a (seriesEquiv K X s) := by
  refine (seriesEquiv_seriesSum _).trans (congrArg Ass.sum (funext fun k => ?_))
  rw [map_smul, map_pow]

variable [CharZero K]

/-- The official differential of `a(x)` is `a(x) + a(y) - a(log (exp x * exp y))`. -/
theorem twistedDifferential_evalSeries_gen (a : PowerSeries K) :
    Published2.KashiwaraVergne.twistedDifferential K 1 (evalSeries a (gen 0)) =
      evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1)) := by
  have hgen : ∀ {n : ℕ} (i : Fin n), coeff [] (gen i : Ass K (Fin n)) = 0 := fun i => by
    simp [coeff_gen]
  have key : ∀ b : Fin 1 → Ass K (Fin 2), coeff [] (b 0) = 0 →
      subst b (evalSeries a (gen 0)) = evalSeries a (b 0) := fun b hb => by
    rw [map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst _) a (hgen 0),
      subst_gen_of_coeff_nil hb]
  simp only [Published2.KashiwaraVergne.twistedDifferential, LinearMap.add_apply,
    LinearMap.smul_apply, Fin.sum_univ_one]
  rw [key, key, key]
  · simp
    abel
  · exact hgen _
  · exact coeff_nil_ch _ _
  · exact hgen _

/-- **The map `δ̃` is the official differential**, for every power series in one variable. -/
theorem trEquiv_twistedCoboundary (a : PowerSeries K) :
    trEquiv K (Fin 2) (Canon.twistedCoboundary a) =
      Published2.KashiwaraVergne.twistedDifferentialTr K 1 (tr.mk (evalSeries a (gen 0))) := by
  rw [Canon.twistedCoboundary, trEquiv_tr, map_sub, map_add, seriesEquiv_evalSeries,
    seriesEquiv_evalSeries, seriesEquiv_evalSeries, seriesEquiv_var, seriesEquiv_var,
    seriesEquiv_bch, ← twistedDifferential_evalSeries_gen]
  rfl

end Published2.Links.KashiwaraVergne
