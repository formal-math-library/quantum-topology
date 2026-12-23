import Canon.Lemmas.Gauge.ChernSimons.Euclidean
import Canon.Published2.GaugeTheory.Pullback

/-!
# The pullback of a connection from the torus

The pull-back of a connection from the torus `ℝᵈ / ℤᵈ` to `ℝᵈ` which the computations of the
Chern-Simons functional use, `Gauge.Connection.pullbackFlatTorus`, is the pullback of connections
along a smooth map, `Published2.GaugeTheory.pullback`, for the covering projection and for every
connection on the torus.
-/

open Manifold
open scoped ContDiff Matrix.Norms.L2Operator

namespace Published2.Links.Gauge

/-- The pull-back of a connection from the torus is its pullback along the covering projection. -/
theorem pullbackFlatTorus_eq_pullback {n d : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (A : _root_.Gauge.Connection (𝓡 d) (FlatTorus d) G) :
    A.pullbackFlatTorus =
      GaugeTheory.pullback ⟨FlatTorus.proj, FlatTorus.contMDiff_proj ∞⟩ A := by
  have h : FlatTorus.pullback A.toFun =
      DifferentialForm.pullback (𝓡 d) (𝓡 d) FlatTorus.proj A.toFun := by
    funext z
    refine (ContinuousAlternatingMap.ext fun v => ?_)
    change A.toFun (FlatTorus.proj z) v = A.toFun (FlatTorus.proj z) fun i =>
      mfderiv (𝓡 d) (𝓡 d) FlatTorus.proj z (v i)
    rw [FlatTorus.mfderiv_proj]
    rfl
  cases A
  unfold _root_.Gauge.Connection.pullbackFlatTorus GaugeTheory.pullback
  congr 1

end Published2.Links.Gauge
