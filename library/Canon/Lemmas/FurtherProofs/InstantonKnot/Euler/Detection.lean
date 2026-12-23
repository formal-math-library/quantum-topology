/-
Ends of Riemannian four-manifolds which detect the closed forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateTime

/-!
# Ends which detect closed forms

Let a four-manifold have two cylindrical ends.  The sections of a bundle which decay at one end and
grow slowly at the other one are those which are square integrable for a weight, the exponential of
a small multiple of the difference of the times on the ends.  The operator `(d*, d⁺)` on the
one-forms of this kind has the index zero if a closed one-form is exact as soon as it is exact on the
one end, and a closed two-form as soon as it is exact on the other end.

## Main definitions

* `FurtherProofs.InstantonKnot.timeDifference τ Φ p q`: the difference of the times.
* `FurtherProofs.InstantonKnot.MetricFrame.End.DetectsOneForms`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.DetectsTwoForms`: the two conditions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4}

/-- The time on the end `Φ p` minus that on the end `Φ q`.  It is constant between the ends. -/
def timeDifference {κ : Type*} (τ : M → ℝ) (Φ : κ → T.End J) (p q : κ) (x : M) : ℝ :=
  lateTimeOn τ Φ {p} x - lateTimeOn τ Φ {q} x

/-- A closed one-form on the manifold is exact if it is exact on a slice of the end. -/
def MetricFrame.End.DetectsOneForms (e : T.End J) : Prop :=
  ∀ a, (trivial T ℝ).forms.IsSmooth a → (∀ i j x, (trivial T ℝ).extDeriv a i j x = 0) →
    (∃ t, 0 < e.sign * t ∧ ∃ g : e.Slice → ℝ, ContMDiff J 𝓘(ℝ) ∞ g ∧ ∀ y (i : Fin 3),
      a (e.map (t, y)) i.succ = (trivial e.frame ℝ).deriv i g y) →
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ a = (trivial T ℝ).gradient f

/-- A closed two-form on the manifold is exact if it is exact on a slice of the end.  A form is
closed if it is exact near each point. -/
def MetricFrame.End.DetectsTwoForms (e : T.End J) : Prop :=
  ∀ b : Fin 4 → Fin 4 → M → ℝ, (∀ x, ∃ a, (trivial T ℝ).forms.IsSmooth a ∧
      ∀ᶠ y in 𝓝 x, ∀ i j, b i j y = (trivial T ℝ).extDeriv a i j y) →
    (∃ t, 0 < e.sign * t ∧ ∃ g, (trivial e.frame ℝ).forms.IsSmooth g ∧ ∀ y (i j : Fin 3),
      b i.succ j.succ (e.map (t, y)) = (trivial e.frame ℝ).extDeriv g i j y) →
    ∃ a, (trivial T ℝ).forms.IsSmooth a ∧ b = (trivial T ℝ).extDeriv a

end FurtherProofs.InstantonKnot
