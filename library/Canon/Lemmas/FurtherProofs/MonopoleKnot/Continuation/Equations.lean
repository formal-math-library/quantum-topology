/-
Continuation maps of single equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Transfer

/-!
# Continuation maps of single equations

An equation on a four-manifold with one incoming and one outgoing end becomes regular after a change
by a small self-dual form.  The continuation maps for different forms are homotopic, and so are
those of equations on a path, as long as all its monopoles with an allowed limit at the incoming end
have one at the outgoing end.

## Main definitions

* `FurtherProofs.MonopoleKnot.Equation`: a metric and a perturbation.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsFormRange S K B`: convex sets of self-dual forms.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.Relates F Q' Q`: equations which correspond to
  each other.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.Keeps`: equations whose monopoles have
  allowed limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsMapOf`: the maps of an equation.
* `FurtherProofs.MonopoleKnot.CountedDatum.AreHomotopic`: homotopic maps.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The difference of the maps `f` and `g` is the boundary of a map all of whose entries lie in
`E`. -/
def CountedDatum.AreHomotopic {N N' : CountedDatum} (E : Set (N.CriticalClass × N'.CriticalClass))
    (f g : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) : Prop :=
  ∃ h : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
    g - f = h ∘ₗ N.differential + N'.differential ∘ₗ h ∧ ∀ a b, h (.single a 1) b ≠ 0 → (a, b) ∈ E

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- A metric and a perturbation of the Seiberg-Witten equations. -/
structure Equation (T : MetricFrame I M 4) where
  /-- The metric. -/
  metric : T.Stretch
  /-- The perturbation. -/
  term : (M → PairSpace) → M → PairSpace

/-- The equation with a further perturbation. -/
@[simps]
def Equation.add (Q : Equation T) (r : (M → PairSpace) → M → PairSpace) : Equation T where
  metric := Q.metric
  term v := Q.term v + r v

namespace SpincBundle

variable (S : SpincBundle T)

/-- The set `B` of self-dual forms with support in `K` is convex, and it contains all small
multiples of each such form. -/
structure IsFormRange (K : Set M) (B : Set (M → PairSpace)) : Prop where
  convex : Convex ℝ B
  isForm {η : M → PairSpace} : η ∈ B → S.IsForm η
  tsupport_subset {η : M → PairSpace} : η ∈ B → tsupport η ⊆ K
  eventually_smul_mem {η : M → PairSpace} : S.IsForm η → tsupport η ⊆ K →
    ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ B

/-- The problem of one equation. -/
@[simps]
def problem (Q : Equation T) : Problem S.theory Unit Unit where
  metric _ := Q.metric
  term _ := Q.term
  condition _ _ := ()

variable {S}

/-- The equation `Q'` on the first manifold corresponds to the equation `Q`. -/
structure Transport.Relates {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ V' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {T' : MetricFrame I' M' 4} {S' : SpincBundle T'} (F : S'.Transport S) (Q' : Equation T')
    (Q : Equation T) : Prop where
  metric_eq_one : Q'.metric = 1
  metric_eq : Q.metric = F.metric
  term_eq {u : M → PairSpace} (x : M') : S.pairs.IsSmooth u →
    Q'.term (F.carry u) x = F.value x (Q.term u (F.map x))

/-- The equation of a family for the parameter `l`. -/
@[simps]
def Family.equation {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ) (l : Λ) :
    Equation T where
  metric := P.metric l
  term := P.term l

/-- The equation with the metric `G` and the perturbations of the slices on the ends, from the time
two on. -/
@[simps]
def Ends.equation {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)
    (G : T.Stretch) : Equation T where
  metric := G
  term v := ∑ k, (W.endTerm k).term (W.endTerm k).weight v

namespace Continuation

variable {N N' : CountedDatum} (W : S.Continuation N N')

/-- Monopoles with an allowed limit at the incoming end have one at the outgoing end, and the limits
of those of dimension minus one lie in `E`. -/
structure Keeps (E : Set (N.CriticalClass × N'.CriticalClass)) (Q : Equation T) : Prop where
  mem_allowed {v : M → PairSpace} {x : ∀ k, MonopoleFloer.Field (slices N N' k).Slice} :
    (S.problem Q).IsSolution ((), v) → IsAsymptotic W.toEnd v x →
    (∀ k, IsStationary (slices N N' k).isLocalFrameOn (slices N N' k).field
      (slices N N' k).perturbation (x k)) →
    x (.inl ()) ∈ N.allowed → x (.inr ()) ∈ N'.allowed
  mem {v : M → PairSpace} {a : N.CriticalClass} {b : N'.CriticalClass} :
    v ∈ withLimits W.toEnd (limits a b) → (S.problem Q).IsSolution ((), v) →
    (S.problem Q).HasDimension ((), v) (-1) → (a, b) ∈ E

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The map `f` is the continuation map of the equation `Q`, made regular by a form in `B`. -/
def IsMapOf (Q : Equation T) (B : Set (M → PairSpace))
    (f : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)) : Prop :=
  ∃ (P : S.Family Unit) (h : P.IsRegularOver W (fun _ _ => ()) univ 2), P.IsOver W ∧
    (∃ η ∈ B, P.equation () = Q.add fun _ => η) ∧ W.map h.hasRegularEnds.toIsCylindrical = f

end Continuation

end SpincBundle

end FurtherProofs.MonopoleKnot
