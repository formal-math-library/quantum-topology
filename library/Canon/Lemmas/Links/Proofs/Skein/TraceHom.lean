import Canon.Lemmas.Skein.SLnWeb.WebTrace
import Canon.Published.Skein.GraphTrace

/-!
# The trace homomorphism on the skein algebra of graphs

The class of a graph in a path connected space `X` has a trace at the universal representation of
the fundamental group in `SL_n`. This gives the homomorphism `Published.Skein.universalSkeinTrace`
on the skein algebra of graphs, for every ring of coefficients; its values at the representations
are given by `Published.Skein.skeinTrace`. Over an algebraically closed field of characteristic zero
`Skein.SLnWeb.traceHom` is the same homomorphism, with values in the ring of invariant regular
functions.

## Main results

* `Published.Links.SLnWeb.traceHom_apply`: the two homomorphisms agree at every representation.
-/

universe u v

open FundamentalGroup (Concat)
open Skein Skein.SLnWeb
open Published.Skein
open scoped MatrixGroups

namespace Published.Links.SLnWeb

variable {K : Type v} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} {X : Type u}
  [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} [Group.FG (Concat X x₀)]

/-- For every choice `c` of paths from the base point, `Skein.SLnWeb.traceHom K n c` is the
homomorphism `Published.Skein.skeinTrace K K n x₀`, when its values in the ring of invariant regular
functions are read as functions on the representations of the fundamental group in `SL_n(K)`. -/
theorem val_comp_traceHom (c : ∀ x : X, Path.Homotopic.Quotient x₀ x) :
    (SLnWeb.characterRing K n (Concat X x₀)).val.comp (traceHom K n c) = skeinTrace K K n x₀ := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_range_graphSkeinAlgebra_of ?_
  rintro _ ⟨⟨D⟩, rfl⟩
  funext ρ
  refine (traceHom_of c D (basePaths x₀ D) ρ).trans (Eq.symm ?_)
  exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (graphAlgebraTrace_of K ρ _)

/-- **`Skein.SLnWeb.traceHom` agrees with `Published.Skein.universalSkeinTrace`.** For every choice
`c` of paths from the base point, the function `Skein.SLnWeb.traceHom K n c a` has at every
representation `ρ` the value of `Published.Skein.universalSkeinTrace K n x₀ a`: its image under the
homomorphism from the universal ring that belongs to `ρ`. -/
theorem traceHom_apply (c : ∀ x : X, Path.Homotopic.Quotient x₀ x) (a : GraphSkeinAlgebra X K n)
    (ρ : Concat X x₀ →* SL(n, K)) :
    (traceHom K n c a).1 ρ =
      SLRepRing.lift ρ (universalSkeinTrace K n x₀ a : SLRepRing K n _) :=
  (congrFun (DFunLike.congr_fun (val_comp_traceHom c) a) ρ).trans
    (lift_skeinTrace_universalRep ρ a).symm

end Published.Links.SLnWeb
