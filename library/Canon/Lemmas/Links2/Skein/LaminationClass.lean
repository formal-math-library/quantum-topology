import Canon.Skein.Muller.QuantumBracelet

/-!
# Classes of weighted laminations in the skein algebra of Muller

An integer lamination of a marked surface gives elements of the skein algebra of Muller: ordered
products over its curves, normalised by a power of a square root `v` of the parameter.  An arc of
weight `a` enters by the `a`-th power of its class, and a loop of weight `a` by a value `F ⟨C⟩ a`,
where `F` is a rule that the user of this file chooses.  The bangles, bands and bracelets are the
cases in which `F` is the power and the two families of Chebyshev polynomials.

## Main definitions

* `Published2.MarkedSurface.IsWeightedProduct`: the ordered products with their exponents.
* `Published2.MarkedSurface.IsWeightedClass`: the normalised common value of these products.
-/

open Skein Skein.MullerSkein
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

open Classical in
/-- The element `y` of the skein algebra of the marked surface `(S, P)`, over `R` at `q`, is a
*product over the curves* of the weighted collection `μ`, *with the exponent* `n`: the curves of
`μ` are listed once each, as `C 0, …, C (k - 1)` in some order, each of them has a tangle `T i`
that is the vertical band over a parametrisation of `C i`, and `y` is the product in this order of

* `F ⟨C i⟩ (μ (C i))`, if `C i` contains no marked point (a loop),
* `⟨C i⟩ ^ μ (C i)`, if `C i` contains a marked point (an arc),

where `⟨C i⟩` is the class of `T i`, and `n` is the exponent of Muller of this order and of these
bands. -/
def IsWeightedProduct (R : Type*) [CommRing R] (q : Rˣ)
    (F : MullerSkein o P R q → ℕ → MullerSkein o P R q) (μ : Set S →₀ ℕ) (n : ℤ)
    (y : MullerSkein o P R q) : Prop :=
  ∃ (k : ℕ) (C : Fin k → Set S) (γ : Fin k → ℝ → S) (η : Fin k → ℝ → ℝ) (r : Fin k → ℝ)
    (T : Fin k → MarkedTangle I P),
    (List.ofFn C).Perm μ.support.toList ∧
    (∀ i, γ i '' Set.Icc 0 1 = C i ∧
      IsQuantumBracelet.IsBandOver (T i) (γ i) (η i) (r i)) ∧
    n = IsQuantumBracelet.exponent o P (fun i => (μ (C i) : ℤ)) γ η ∧
    y = (List.ofFn fun i =>
      if C i ∩ P = ∅ then F (mk o P R q (T i)) (μ (C i)) else mk o P R q (T i) ^ μ (C i)).prod

/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at the parameter
`q = v ^ 2`, is the *class of the integer lamination* `μ` in which a loop of weight `a` enters by
`F ⟨C⟩ a`: the set `P` of marked points is a finite set of boundary points of the surface `S`,
`μ` is an integer lamination of `(S, P)` whose curves have a product, and `x = v ^ n • y` for
every product `y` over the curves of `μ`, where `n` is the exponent of `y`. -/
def IsWeightedClass (R : Type*) [CommRing R] (v : Rˣ)
    (F : MullerSkein o P R (v ^ 2) → ℕ → MullerSkein o P R (v ^ 2)) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) : Prop :=
  (Module.finrank ℝ E = 2 ∧ P.Finite ∧ P ⊆ I.boundary S) ∧
    _root_.MarkedSurface.IsIntegerLamination P μ ∧
    (∃ (n : ℤ) (y : MullerSkein o P R (v ^ 2)), IsWeightedProduct o P R (v ^ 2) F μ n y) ∧
    ∀ (n : ℤ) (y : MullerSkein o P R (v ^ 2)),
      IsWeightedProduct o P R (v ^ 2) F μ n y → x = ((v ^ n : Rˣ) : R) • y

end Published2.MarkedSurface
