import Canon.Lemmas.Links2.Proofs.KZ.ConfigTransport
import Canon.Published2.PathTransport.Holonomy

/-!
# The holonomy representation of the Knizhnik–Zamolodchikov form

For elements `T i j` of an algebra for which the form `(2πi)⁻¹ ∑_{i < j} d log (z i - z j) T i j` is
flat, the proofs send the class of a loop of configurations to the transport of the form along the
loop (`KZ.transportHom`).  This is the official holonomy representation
(`Published2.PathTransport.holonomy`) of that transport, at every configuration.  The proofs use
Mathlib's fundamental group, in which the right factor is run through first, and the opposite monoid
of power series; officially the fundamental group is turned around instead.

## Main definitions

* `transport`: the transport of the form as an official path transport, with values in the units of
  the power series over the algebra.

## Main results

* `coeff_transport`: along a piecewise smooth path it is the official formal transport.
* `holonomy_transport`: the holonomy representations agree.
-/

open MulOpposite Set

noncomputable section

namespace Published2.Links.KZTransportHom

open _root_.KZ (pairForm distinctTuples pathPoints pathTransport transportHom IsPiecewiseSmooth)

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin n → Fin n → A}
  (hflat : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2) (distinctTuples n))

include hflat in
/-- The transport along a path followed by the reversed path is trivial. -/
theorem pathTransport_mul_symm {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    pathTransport T γ * pathTransport T γ.symm = 1 := by
  rw [← _root_.KZ.pathTransport_trans hflat, ← _root_.KZ.pathTransport_refl hflat x]
  exact (_root_.KZ.pathTransport_congr hflat ⟨Path.Homotopy.reflTransSymm γ⟩).symm

/-- The transport of a flat form as an official path transport. -/
def transport : PathTransport (TopCat.configurationSpace (Fin n) ℂ) (PowerSeries A)ˣ where
  toFun γ := ⟨pathTransport T γ, pathTransport T γ.symm, pathTransport_mul_symm hflat γ, by
    simpa using pathTransport_mul_symm hflat γ.symm⟩
  map_trans γ δ := Units.ext (_root_.KZ.pathTransport_trans hflat γ δ)
  map_homotopic h := Units.ext (_root_.KZ.pathTransport_congr hflat h)

/-- Along a piecewise smooth path the coefficients of the transport are those of the official formal
transport, which multiplies in the opposite order. -/
theorem coeff_transport (hsym : ∀ i j, T i j = T j i)
    (hcomm : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      T i j * T k l = T k l * T i j)
    (h4T : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j * (T i k + T j k) = (T i k + T j k) * T i j)
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : IsPiecewiseSmooth (pathPoints γ) 0 1) (k : ℕ) :
    PowerSeries.coeff k ((transport hflat).toFun γ : PowerSeries A) = (PowerSeries.coeff k
      (Published2.KZ.formalTransport (fun p => op (T p.1.1 p.1.2)) (pathPoints γ) 0 1)).unop :=
  Published2.Links.KZ.coeff_configTransport hsym hcomm h4T hγ
    (fun _ ht => _root_.KZ.mapsTo_pathPoints γ _ ht) k

/-- **The holonomy representations agree**, at every configuration `x` and for every class of
loops. -/
theorem holonomy_transport (x : TopCat.configurationSpace (Fin n) ℂ)
    (p : FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x) :
    (PathTransport.holonomy (transport hflat) x (op p) : PowerSeries A) =
      (transportHom hflat x p).unop := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

end Published2.Links.KZTransportHom
