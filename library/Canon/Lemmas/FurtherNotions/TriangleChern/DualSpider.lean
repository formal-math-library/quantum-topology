/-
Crossing numbers of paths of tuples, left translates of curves and dual spider numbers.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Path

/-!
# Dual spiders

A dual spider of a Whitney triangle is a point inside the triangle with three paths, its legs, from
this point to the three edges.  The triangle carries each leg to a path of tuples of points of the
surface, and this path crosses the circles of the family of its edge, translated slightly to their
left, a number of times.  These numbers, weighted by the boundary of a domain, and the value of the
domain at the centre add up to the dual spider number.

## Main definitions

* `FurtherNotions.TriangleChern.HasCrossingNumber`: how often a path of tuples crosses a closed curve.
* `FurtherNotions.TriangleChern.IsLeftTranslation`: translations of a curve to its left.
* `FurtherNotions.TriangleChern.DualSpider`: a centre and three legs.
* `FurtherNotions.TriangleChern.IsDualSpiderNumber`: the dual spider number.
-/

noncomputable section

open Set Metric HeegaardFloer FloerAnalysis SymmetricProductSpace
open scoped Topology ComplexConjugate

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The times from `0` to `1` and the parameters at which the path `p` meets the curve `γ`. -/
def meetings (p : ℝ → S) (γ : Circle → S) : Set (ℝ × Circle) :=
  {m | m.1 ∈ Icc 0 1 ∧ p m.1 = γ m.2}

/-- The sign of a crossing of the path `p` with the curve `γ`: it is `1` when the path passes from
the right of the curve to its left, and `-1` when it passes from the left to the right. -/
def passSign (p : ℝ → S) (γ : Circle → S) (m : ℝ × Circle) : ℤ :=
  SignType.sign (conj (velocity γ m.2) * deriv (fun x => chartAt ℂ (γ m.2) (p x)) m.1).im

/-- The path of tuples `T` crosses the closed curve `γ`, from its right to its left, `n` times: with
fixed ends it deforms to a path of `d` moving points that cross the curve transversally, and not at
the ends, and `n` is the number of their crossings, counted with signs. -/
def HasCrossingNumber {A B : SymmetricProductSpace S d} (T : Path A B) (γ : Circle → S) (n : ℤ) :
    Prop :=
  ∃ (T' : Path A B) (p : Fin d → ℝ → S), T.Homotopic T' ∧ (∀ k, Continuous (p k)) ∧
    (∀ x : unitInterval, T' x = mk fun k => p k x) ∧
    (∀ k, ∀ m ∈ meetings (p k) γ, m.1 ∈ Ioo 0 1 ∧ passSign (p k) γ m ≠ 0) ∧
    n = ∑ k, ∑ᶠ m ∈ meetings (p k) γ, passSign (p k) γ m

/-- The closed curves `Γ s` are translates of the curve `γ` to its left: they depend continuously on
the time `s` and start at `γ`, from where every point moves to the left with a non-zero velocity. -/
structure IsLeftTranslation (γ : Circle → S) (Γ : ℝ → Circle → S) : Prop where
  /-- The curves are continuous, also in the time. -/
  continuous : Continuous fun z : ℝ × Circle => Γ z.1 z.2
  /-- They start at the given curve. -/
  apply_zero : Γ 0 = γ
  /-- The first velocity points to the left. -/
  exists_left : ∀ θ : ℝ, ∃ L : ℝ × ℝ →L[ℝ] ℂ,
    HasFDerivAt (fun z : ℝ × ℝ => chartAt ℂ (γ (Circle.exp θ)) (Γ z.1 (Circle.exp z.2))) L (0, θ) ∧
      0 < (conj (L (0, 1)) * L (1, 0)).im

/-- A *dual spider* of the triangle, the closed unit disk with the vertices `-i`, `-1` and `i`: a
point inside it and three paths in it from this point to the three edges. -/
structure DualSpider where
  /-- The central point. -/
  centre : closedBall (0 : ℂ) 1
  /-- It lies inside. -/
  norm_centre_lt : ‖(centre : ℂ)‖ < 1
  /-- The end of the first leg. -/
  footA : closedBall (0 : ℂ) 1
  /-- It lies on the first edge. -/
  footA_mem : ‖(footA : ℂ)‖ = 1 ∧ 0 ≤ (footA : ℂ).re
  /-- The first leg. -/
  legA : Path centre footA
  /-- The end of the second leg. -/
  footB : closedBall (0 : ℂ) 1
  /-- It lies on the second edge. -/
  footB_mem : ‖(footB : ℂ)‖ = 1 ∧ (footB : ℂ).re ≤ 0 ∧ (footB : ℂ).im ≤ 0
  /-- The second leg. -/
  legB : Path centre footB
  /-- The end of the third leg. -/
  footC : closedBall (0 : ℂ) 1
  /-- It lies on the third edge. -/
  footC_mem : ‖(footC : ℂ)‖ = 1 ∧ (footC : ℂ).re ≤ 0 ∧ 0 ≤ (footC : ℂ).im
  /-- The third leg. -/
  legC : Path centre footC

/-- The sum of the values of the function `P` at the points of a tuple. -/
def tupleSum (P : S → ℤ) (A : SymmetricProductSpace S d) : ℤ := ((points A).map P).sum

/-- The integer `σ` is the *dual spider number* of the triangle `u` and of the domain `P` with the
boundary `∑ ja i • a i + ∑ jb i • b i + ∑ jc i • c i`, read from the dual spider `D`: the centre is
carried off the circles, and for all circles slightly translated to their left `σ` is the value of
`P` at the centre and the numbers of times that the first leg crosses the translates of `a`, the
second those of `b` and the third those of `c`, with the coefficients of these circles. -/
def IsDualSpiderNumber (a b c : Fin d → Circle → S)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (D : DualSpider) (P : S → ℤ)
    (ja jb jc : Fin d → ℤ) (σ : ℤ) : Prop :=
  (∀ p ∈ points (u D.centre), p ∈ offTriple a b c) ∧
    ∃ a' b' c' : Fin d → ℝ → Circle → S, (∀ k, IsLeftTranslation (a k) (a' k)) ∧
      (∀ k, IsLeftTranslation (b k) (b' k)) ∧ (∀ k, IsLeftTranslation (c k) (c' k)) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ na nb nc : Fin d → ℤ,
        (∀ k, HasCrossingNumber (D.legA.map u.continuous) (a' k s) (na k)) ∧
        (∀ k, HasCrossingNumber (D.legB.map u.continuous) (b' k s) (nb k)) ∧
        (∀ k, HasCrossingNumber (D.legC.map u.continuous) (c' k s) (nc k)) ∧
        σ = tupleSum P (u D.centre) + ∑ k, ja k * na k + ∑ k, jb k * nb k + ∑ k, jc k * nc k

end FurtherNotions.TriangleChern

end
