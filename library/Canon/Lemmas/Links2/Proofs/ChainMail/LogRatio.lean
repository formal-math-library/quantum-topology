import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Published2.LogRatio

/-!
# Log-ratio coordinates of the open tetrahedron

The proofs on chain-mail links read the inner points of a tetrahedron by the logarithms of the
ratios of their barycentric coordinates to the first one.  These are the official additive log-ratio
transformation and its inverse, the additive logistic transformation, with four parts of which the
first is the reference part.

## Main results

* `Published2.Links.LogRatio.logRatio_eq_additive`: the coordinates, for positive weights.
* `Published2.Links.LogRatio.expPoint_eq_logistic`: their inverse, at every point of space.
-/

namespace Published2.Links.LogRatio

/-- For four positive weights the coordinates of the proofs are the official additive log-ratio
coordinates with the first weight as reference part. -/
theorem logRatio_eq_additive {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    Canon.ChainMail.logRatio w = WithLp.toLp 2 (Published2.LogRatio.additive 0 w) := by
  ext j
  simp [Canon.ChainMail.logRatio_apply, Published2.LogRatio.additive,
    Real.log_div (hw _).ne' (hw 0).ne']

/-- The point of the tetrahedron that the proofs attach to a point of space is the official additive
logistic transformation of it, with the first part as reference part. -/
theorem expPoint_eq_logistic (z : EuclideanSpace ℝ (Fin 3)) :
    Canon.ChainMail.expPoint z = Published2.LogRatio.logistic 0 z := by
  refine Subtype.ext (funext fun i => ?_)
  simp [Canon.ChainMail.expPoint, Published2.LogRatio.logistic, Fin.insertNth_zero']

end Published2.Links.LogRatio
