/-
The three-sphere with an orbifold metric along a link as an orbifold with a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prod
import Canon.Lemmas.FurtherProofs.SingularForms.Basic

/-!
# Singular connections on the three-sphere as connections over an orbifold

The three-sphere with a metric which has cone angle `π` along a link is an orbifold, and the bundle
of the singular connections is one of quaternion algebras over it.  So pairs of a function and a
one-form on the complement of the link and an arc are sections over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.IsSphere`: an orbifold with a bundle is the three-sphere.
* `FurtherProofs.Orbifold.toSection`, `FurtherProofs.Orbifold.toForm`: pairs and one-forms on
  the sphere as sections over the orbifold.
* `FurtherProofs.Orbifold.ofSection`, `FurtherProofs.Orbifold.ofForm`: the converse.
* `FurtherProofs.Orbifold.IsTermOf`: a slice term is the gradient of a function of singular
  connections.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (IsReading IsThin readForm readPair)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}

/-- The orbifold `X` is the three-sphere of unit quaternions.  Over the open part `V` the metric has
the Gram matrices `G`, and the bundle is the trivial one with the connection form `A₀`; the rest is
thin. -/
structure IsSphere [MeasurableSpace E] [BorelSpace E] (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form)
    (R : Gram) (F : QuaternionBundle T) (r : X → ℍ[ℝ]) : Prop where
  isReading : IsReading V G A₀ R F.onCover (r ∘ proj)
  injective : Function.Injective r
  subset_range : V ⊆ range r
  isThin : IsThin T.cover ((r ∘ proj) ⁻¹' V)ᶜ
  smoothOn (a : Fin 3) : SmoothOn (A₀ a) V
  re_eq_zero (a : Fin 3) {x : ℍ[ℝ]} : x ∈ V → (A₀ a x).re = 0

variable (V : Set ℍ[ℝ]) (R : Gram) (r : X → ℍ[ℝ])

open Classical in
/-- The section over the orbifold which is the pair `u` over `V`: the smooth one, if there is one. -/
def toSection (F : QuaternionBundle T) (u : Pair) :
    X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
  if h : ∃ f, (F.prod F.forms).IsSmooth f ∧ ∀ x, r x ∈ V → f x = readPair R r u x then h.choose
  else readPair R r u

/-- The one-form over the orbifold which is `b` over `V`. -/
def toForm (F : QuaternionBundle T) (b : Form) (x : X) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  (toSection V R r F (0, b) x).snd

/-- The one-form on the sphere which is `a` over `V`, and zero elsewhere. -/
def ofForm (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Form := fun i =>
  V.indicator (Function.extend r (fun x => ∑ j, (R (r x))⁻¹ i j • a x j) 0)

/-- The pair on the sphere which is the section `f` over `V`, and zero elsewhere. -/
def ofSection (f : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) : Pair :=
  (V.indicator (Function.extend r (fun x => (f x).fst) 0), ofForm V R r fun x => (f x).snd)

variable {V R r} {F : QuaternionBundle T}

/-- Over `V` the section has the values of the pair. -/
theorem toSection_apply (u : Pair) {x : X} (hx : r x ∈ V) :
    toSection V R r F u x = readPair R r u x := by
  unfold toSection
  split_ifs with h
  exacts [h.choose_spec.2 x hx, rfl]

theorem toForm_apply (b : Form) {x : X} (hx : r x ∈ V) : toForm V R r F b x = readForm R r b x :=
  congrArg WithLp.snd (toSection_apply (0, b) hx)

variable (V R r) in
/-- The slice term `S` is the gradient of the function `f` of the connections in the configuration
space of the model connection `A₀`, for the metric with the Gram matrices `G`. -/
def IsTermOf [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] (G : Gram)
    (A₀ : Form) (f : Form → ℝ) (S : SliceTerm F) : Prop :=
  ∀ B ∈ configurationSpace V G A₀, ∀ x, r x ∈ V →
    S.toFun (toForm V R r F (B - A₀)) x = readForm R r (starTwo G (variation V f B)) x

end FurtherProofs.Orbifold
