/-
The times at which gradient lines of different perturbations meet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.CylinderTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.MeetingTimes

/-!
# Meetings of gradient lines

Two paths of connections over a closed orbifold of dimension three run against the gradients of the
Chern-Simons function with multiples of a given perturbation.  The functions of slice terms tell
their velocities apart where the multiples differ.  So the classes of the two connections agree at
countably many pairs of times only.  Likewise a path meets a path of the same perturbation which
runs backwards at countably many times only.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.countable_meeting`: **different multiples**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.countable_meeting_neg`: **reversed paths**.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}

namespace SliceTerm

variable {P S : SliceTerm F} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The pairing of two gradients does not change under gauge transformations. -/
theorem inner_gradient_gaugeTransform {u : X → ℍ[ℝ]} (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (x : X) :
    ⟪P.toFun (F.gaugeTransform u A) x, S.gradient (F.gaugeTransform u A) x⟫ =
      ⟪P.toFun A x, S.gradient A x⟫ := by
  simp only [PiLp.inner_apply, S.gradient_gaugeTransform hA hu, P.toFun_gaugeTransform hA hu,
    PropertyP.inner_conj (hu.2 x)]

end SliceTerm

namespace QuaternionBundle.IsPart

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {A₀ : Form U} {S : SliceTerm F} {a c : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α γ : ℝ → ℝ}
  {s s' : Set ℝ}

/-- The functions of slice terms do not change under gauge transformations. -/
private theorem isMeetingRelation (h : F.IsPart e A₀) (ha : F.IsConnectionPath a)
    (h0 : ∀ t ∈ s, ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm (a t) f = 0 → f = 0) :
    S.IsMeetingRelation univ a c s s' fun t t' => F.IsGaugeEquivalent (a t) (c t') where
  exists_ne_zero ht hb hd hb0 := by
    obtain ⟨P, -, hP⟩ := h.exists_integral_inner_ne_zero (ha.isConnection _) (h0 _ ht) hb hd hb0
    exact ⟨P, mem_univ P, hP⟩
  function_eq {t t' P} _ _ h1 _ := by
    obtain ⟨u, hu, h2⟩ := h1
    rw [← h2, P.function_gaugeTransform (ha.isConnection t) hu]
  integral_eq {t t' P} q _ _ h1 _ := by
    obtain ⟨u, hu, h2⟩ := h1
    simp only [← h2, SliceTerm.inner_gradient_gaugeTransform (ha.isConnection t) hu]

/-- Two paths which run against different combinations of the gradients meet at countably many
times where the gradients are independent. -/
theorem countable_meeting (h : F.IsPart e A₀) (ha : F.IsConnectionPath a)
    (hc : F.IsConnectionPath c)
    (hva : ∀ t ∈ s, ∀ x, pathVelocity a t x = -(α t • S).gradient (a t) x)
    (hvc : ∀ t ∈ s', ∀ x, pathVelocity c t x = -(γ t • S).gradient (c t) x)
    (h0 : ∀ t ∈ s, ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm (a t) f = 0 → f = 0) :
    {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ s' ∧ α p.1 ≠ γ p.2 ∧
      LinearIndependent ℝ ![S.gradient (a p.1), S.toFun (a p.1)] ∧
      F.IsGaugeEquivalent (a p.1) (c p.2)}.Countable :=
  (isMeetingRelation h ha h0).countable ha hc hva hvc

/-- Two paths of which one runs against the gradient and the other along it meet at countably many
times. -/
theorem countable_meeting_neg (h : F.IsPart e A₀)
    (ha : F.IsConnectionPath a) (hc : F.IsConnectionPath c)
    (hva : ∀ t ∈ s, ∀ x, pathVelocity a t x = -(α t • S).gradient (a t) x)
    (hvc : ∀ t ∈ s', ∀ x, pathVelocity c t x = -(γ t • S).gradient (c t) x)
    (h0 : ∀ t ∈ s, ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm (a t) f = 0 → f = 0) :
    {t : ℝ | t ∈ s ∧ -t ∈ s' ∧ α t = γ (-t) ∧ pathVelocity a t ≠ 0 ∧
      F.IsGaugeEquivalent (a t) (c (-t))}.Countable := by
  simpa only [zero_sub] using (isMeetingRelation h ha h0).countable_sub ha hc hva hvc 0

end QuaternionBundle.IsPart

end FurtherProofs.Orbifold
