import Canon.Lemmas.Riemannian.Elliptisation.GaussBonnetSphere
import Canon.Published3.Complex.FubiniStudyPotential

/-!
# The potential of the round metric

The function `Riemannian.Conformal.roundPotential`, whose Laplacian is the area density of the round
sphere, is the Kähler potential of the Fubini–Study metric.
-/

namespace Published3.Links.FubiniStudyPotential

/-- The potential of the round metric is that of the Fubini–Study metric. -/
theorem roundPotential_eq : Riemannian.Conformal.roundPotential = fubiniStudyPotential :=
  funext fun z => congrArg (fun t => Real.log (1 + t)) (Complex.normSq_eq_norm_sq z)

end Published3.Links.FubiniStudyPotential
