/-
The equation of the curves over the A-polynomial of the figure-eight knot.
-/
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Curves over the A-polynomial of the figure-eight knot

The A-polynomial of the figure-eight knot has the factor `l - 1` of the abelian representations and
one other.  A compact connected Riemann surface over its zero set lies over one of the two.

## Main results

* `Knot.eventually_ne_one`: the value `1` of a meromorphic function.
* `Knot.eventually_figureEight_equation`: the equation when `l` is not the constant `1`.
-/

open Filter Set
open scoped Manifold Topology

namespace Knot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- A meromorphic function on a compact connected Riemann surface that is not the constant `1`
takes the value `1` only finitely often. -/
theorem eventually_ne_one {l : X → ℂ}
    (hl : ∀ p, MeromorphicNFAt (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) {c : X} (hc : l c ≠ 1) :
    ∀ᶠ p in cofinite, l p ≠ 1 := by
  have hm : RiemannSurface.MeromorphicOn (fun p => l p - 1) univ := fun p _ =>
    (hl p).meromorphicAt.sub (MeromorphicAt.const 1 _)
  have he : ∀ p, (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = l p := fun p => by simp
  have hne : RiemannSurface.order (fun p => l p - 1) c ≠ ⊤ := fun h => hc <| by
    have h1 : l ∘ (chartAt ℂ c).symm =ᶠ[𝓝[≠] chartAt ℂ c c] fun _ => 1 :=
      (meromorphicOrderAt_eq_top_iff.1 h).mono fun z hz => sub_eq_zero.1 hz
    exact (he c).symm.trans (((hl c).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      analyticAt_const.meromorphicNFAt).1 h1).self_of_nhds
  refine (StableMappingClass.Moduli.finite_order_ne_zero hm hne).subset
    fun p hp => ⟨?_, fun h => ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · replace hp : l p = 1 := not_not.1 hp
    have ha : AnalyticAt ℂ (fun z => (l ∘ (chartAt ℂ p).symm) z - 1) (chartAt ℂ p p) :=
      ((hl p).meromorphicOrderAt_nonneg_iff_analyticAt.1
        ((hl p).meromorphicOrderAt_eq_zero_iff.2 (by rw [he, hp]; exact one_ne_zero)).ge).sub
          analyticAt_const
    have h1 : meromorphicOrderAt (fun z => (l ∘ (chartAt ℂ p).symm) z - 1) (chartAt ℂ p p) = 0 := h
    exact ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.1 h1 (by rw [he, hp, sub_self])

/-- A curve that lies over the A-polynomial of the figure-eight knot, and not on the line `l = 1`,
satisfies the other factor. -/
theorem eventually_figureEight_equation {x l : X → ℂ}
    (hl : ∀ p, MeromorphicNFAt (l ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) {c : X} (hc : l c ≠ 1)
    {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial figureEight.toSphere A)
    (h : ∀ᶠ p in cofinite, ∀ m, m ^ 2 = x p → MvPolynomial.aeval ![l p, m] A = 0) :
    ∀ᶠ p in cofinite, x p ^ 2 + l p * (-1 + x p + 2 * x p ^ 2 + x p ^ 3 - x p ^ 4) +
      l p ^ 2 * x p ^ 2 = 0 := by
  filter_upwards [h, eventually_ne_one hl hc] with p h1 h2
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (x p) two_pos
  have h3 := h1 m hm
  have h4 : MvPolynomial.aeval ![l p, m] ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 ^ 4 *
      MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 1 ^ 6 -
        2 * MvPolynomial.X 1 ^ 4 - MvPolynomial.X 1 ^ 2 + 1) * MvPolynomial.X 0 +
          MvPolynomial.X 1 ^ 4) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rcases hA.eq_or_eq_neg isAPolynomial_figureEight_toSphere with h4 | h4
    · rw [h4, h3]
    · rw [h4, map_neg, h3, neg_zero]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X] at h4
  simp at h4
  have h5 := h4.resolve_left (sub_ne_zero.2 h2)
  rw [← hm]
  linear_combination h5

end Knot
