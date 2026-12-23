/-
Positive twists of a page of an open book.
-/
import Canon.HeegaardFloer.Contact

/-!
# Positive twists of a page

A positively oriented annulus in a page of an open book has a positive twist.  The monodromy of
an open book is positive if it is a product of such twists.

## Main definitions

* `FurtherProofs.ContactClass.IsTwistAnnulus o L π A`: the annulus `A` in the page of angle `π`.
* `FurtherProofs.ContactClass.annulusTwist A`: the twist of the annulus `A`.
* `FurtherProofs.ContactClass.HasPositiveMonodromy o L π H`: the monodromy of the page turn `H`
  is a product of twists.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Module

noncomputable section

namespace FurtherProofs.ContactClass

/-- The positive twist of the annulus `1 ≤ ‖z‖ ≤ 2`: it turns arcs that cross it to the right. -/
def planeTwist (z : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Real.smoothTransition (‖z‖ - 1) : ℝ) * Complex.I) * z

/-- The twist of the annulus `A`, a map of the plane restricted to `1 ≤ ‖z‖ ≤ 2`. -/
def annulusTwist {M : Type*} (A : ℂ → M) (q : M) : M :=
  open scoped Classical in
  if h : ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ A z = q then A (planeTwist h.choose) else q

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- The map `A` embeds the annulus `1 / 2 < ‖z‖ < 3` smoothly and positively in the page of angle
`π`, oriented by the forward normal.  Its core cuts no piece off the page that stays away from the
binding. -/
structure IsTwistAnnulus (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ)
    (A : ℂ → M) : Prop where
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ A {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3}
  /-- The map is injective. -/
  injOn : InjOn A {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3}
  /-- The annulus lies in the page. -/
  mapsTo : MapsTo A {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3} ({q | π q = -1} \ L.carrier)
  /-- The differential is injective. -/
  injective_mfderiv : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 →
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z)
  /-- The annulus is positive. -/
  orientation_eq : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 →
    ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (A z)),
      b (finCongr finrank_euclideanSpace_fin.symm 0) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z (1 : ℂ) →
      b (finCongr finrank_euclideanSpace_fin.symm 1) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z Complex.I →
      0 < (conj (π (A z)) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (A z)
        (b (finCongr finrank_euclideanSpace_fin.symm 2)))).im →
      b.orientation = o.toFun (A z)
  /-- Each piece of the page less the core reaches the binding. -/
  nonempty_closure_inter : ∀ q ∈ ({q | π q = -1} \ L.carrier) \ A '' Metric.sphere 0 (3 / 2),
    (closure (connectedComponentIn (({q | π q = -1} \ L.carrier) \ A '' Metric.sphere 0 (3 / 2)) q) ∩
      L.carrier).Nonempty

/-- The monodromy of the page turn `H` on the page of angle `π` is a product of positive twists. -/
def HasPositiveMonodromy (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ)
    (H : ℝ → M ≃ₜ M) : Prop :=
  ∃ l : List (ℂ → M), (∀ A ∈ l, IsTwistAnnulus o L π A) ∧
    ∀ q ∉ L.carrier, π q = -1 → H Real.pi (H Real.pi q) = (l.map annulusTwist).foldr (· ∘ ·) id q

end FurtherProofs.ContactClass
