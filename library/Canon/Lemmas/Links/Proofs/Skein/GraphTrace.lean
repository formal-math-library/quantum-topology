import Canon.Published.Skein.GraphTrace

/-!
# The trace homomorphism on the skein algebra of graphs

Let `X` be a path connected space with base point `x₀`. The homomorphism
`Published.Skein.universalSkeinTrace` takes a graph in `X` to its trace at the universal
representation of `π₁(X, x₀)` in `SL_n`; at a representation `ρ` its value is the trace at `ρ`,
which is given by `Published.Skein.skeinTrace`. The homomorphism `Skein.SLnWeb.graphHom` takes a
graph to the function of these values. It is built in three steps, on the polynomials in the graphs
in `X`, on the algebra of graphs and on the skein algebra of graphs, and for a choice `c` of
homotopy classes of paths from `x₀` to all points of `X`, which exists exactly for path connected
`X`. The two agree for every choice `c`, and the first two steps are the composites with the
quotient maps.

## Main results

* `Published.Links.GraphTrace.graphHom_apply`: the maps on the skein algebra.
* `Published.Links.GraphTrace.graphAlgebraHom_apply`: the maps on the algebra of graphs.
* `Published.Links.GraphTrace.valueHom_apply`: the maps on the polynomials in the graphs.
-/

universe u v

open scoped MatrixGroups

namespace Published.Links.GraphTrace

open Published.Skein _root_.Skein _root_.Skein.SLnWeb

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {K : Type v}
  [CommRing K] {n : ℕ} (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- For every choice `c` of classes of paths from the base point to the points of `X`, the map
`Skein.SLnWeb.graphHom c` on the skein algebra of graphs is `Published.Skein.skeinTrace`, for
representations over the ring of coefficients. -/
theorem graphHom_eq : graphHom (K := K) (n := n) c = skeinTrace K K n x₀ := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_range_graphSkeinAlgebra_of ?_
  rintro _ ⟨a, rfl⟩
  induction a using Quot.ind with
  | mk D =>
    funext ρ
    refine (congrFun (graphHom_of c _) ρ).trans (Eq.trans ?_
      ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (graphAlgebraTrace_of K ρ _)).symm)
    exact (webTrace_eq_evalMap c D (basePaths x₀ D) ρ).symm

/-- The map `Skein.SLnWeb.graphAlgebraHom c` on the algebra of graphs is the composite of the
quotient map to the skein algebra and `Published.Skein.skeinTrace`. -/
theorem graphAlgebraHom_eq : graphAlgebraHom (K := K) (n := n) c =
    (skeinTrace K K n x₀).comp (RingQuot.mkAlgHom K (skeinRel X K n)) := by
  rw [← graphHom_eq c]
  exact AlgHom.ext fun a => (RingQuot.liftAlgHom_mkAlgHom_apply K (graphAlgebraHom c) _ a).symm

/-- The map `Skein.SLnWeb.valueHom c` on the polynomials in the graphs in `X` is the composite of
the two quotient maps to the skein algebra and `Published.Skein.skeinTrace`. -/
theorem valueHom_eq : valueHom (K := K) (n := n) c =
    ((skeinTrace K K n x₀).comp (RingQuot.mkAlgHom K (skeinRel X K n))).comp
      (RingQuot.mkAlgHom K (unionRel X K n)) := by
  rw [← graphAlgebraHom_eq c]
  exact AlgHom.ext fun a => (RingQuot.liftAlgHom_mkAlgHom_apply K (valueHom c) _ a).symm

variable (ρ : FundamentalGroup.Concat X x₀ →* SL(n, K))

/-- **The trace homomorphisms agree.** For every choice `c` of classes of paths from the base point
to the points of `X`, the value of `Skein.SLnWeb.graphHom c` at a representation `ρ` is that of
`Published.Skein.universalSkeinTrace`: its image under the homomorphism from the universal ring that
belongs to `ρ`. -/
theorem graphHom_apply (a : GraphSkeinAlgebra X K n) :
    graphHom c a ρ = SLRepRing.lift ρ (universalSkeinTrace K n x₀ a : SLRepRing K n _) := by
  rw [graphHom_eq]
  exact (lift_skeinTrace_universalRep ρ a).symm

/-- The values of `Skein.SLnWeb.graphAlgebraHom c` on the algebra of graphs are those of
`Published.Skein.universalSkeinTrace` on the images in the skein algebra. -/
theorem graphAlgebraHom_apply (a : GraphAlgebra X K n) :
    graphAlgebraHom c a ρ = SLRepRing.lift ρ
      (universalSkeinTrace K n x₀ (RingQuot.mkAlgHom K (skeinRel X K n) a) : SLRepRing K n _) := by
  rw [graphAlgebraHom_eq]
  exact (lift_skeinTrace_universalRep ρ _).symm

/-- The values of `Skein.SLnWeb.valueHom c` on the polynomials in the graphs in `X` are those of
`Published.Skein.universalSkeinTrace` on the images in the skein algebra. -/
theorem valueHom_apply (p : MvPolynomial (GraphIn X n) K) :
    valueHom c p ρ = SLRepRing.lift ρ (universalSkeinTrace K n x₀ (RingQuot.mkAlgHom K
      (skeinRel X K n) (RingQuot.mkAlgHom K (unionRel X K n) p)) : SLRepRing K n _) := by
  rw [valueHom_eq]
  exact (lift_skeinTrace_universalRep ρ _).symm

end Published.Links.GraphTrace
