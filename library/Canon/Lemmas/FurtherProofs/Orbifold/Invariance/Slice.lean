/-
Slices for the classes of solutions of an equation of gauge theory, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Translates
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number

/-!
# Slices over orbifolds

The solutions of a problem form a space on which the gauge group acts by isometries.  Near a
solution `z` the classes of solutions are the small zeros of the equation with gauge fixing.  This
file collects what the invariance of numbers of solutions uses of an equation of gauge theory.

The equation may be differentiable only on variations which are smoother than those on which the
linearised problem is defined.  The gauge fixing, and with it the kernel of the linearised problem,
belongs to the metric of the solution.

## Main definitions

* `FurtherProofs.Orbifold.Theory.IsTranslate z x y`: the field `y` is the sum of the field
  `z` and of the variation `x`.
* `FurtherProofs.Orbifold.Theory.difference A B`: the difference of two fields.
* `FurtherProofs.Orbifold.SliceSpaces 𝒯 Λ X Y`: the function spaces `X` and `Y` of slices.
* `FurtherProofs.Orbifold.Problem.IsSlice P W G f z Ψ U`: the zeros of `Ψ` in `U` are a chart
  for the classes of solutions near `z`.
* `FurtherProofs.Orbifold.Problem.HasSlices P W K G f`: a space of solutions with slices.
* `FurtherProofs.Orbifold.Problem.IsSign P f sgn`: signs of isomorphisms near the linearised
  problems.
* `FurtherProofs.Orbifold.Problem.IsEquivariant P W f sgn g a b r`: the gauge transformation
  `g` carries the linearised problems and the signs along.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (relSign)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsPart IsTranslateChart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

namespace Theory

open FurtherProofs.InstantonKnot (IsPart IsTranslateChart)

variable (𝒯 : Theory T V D) {A B : M → V}

/-- The parameter and the field `y` are the sum of `z` and of the smooth variation `x`. -/
def IsTranslate (z : Λ × (M → V)) (x : Λ × 𝒯.bundle.jets) (y : Λ × (M → V)) : Prop :=
  ∃ w, 𝒯.bundle.IsJet x.2.1 w ∧ y = z + (x.1, fun p => 𝒯.inclusion (w p))

open Classical in
/-- The difference `B - A` of two fields, and zero if it is not square integrable. -/
def difference (A B : M → V) : Lp D 2 T.volume :=
  if h : ∃ w : Lp D 2 T.volume, (fun p => 𝒯.inclusion (w p)) =ᵐ[T.volume] B - A then h.choose
  else 0

end Theory

/-- **Function spaces for slices.**  On the variations in `X` the equation with gauge fixing is
differentiable, with values in `Y`. -/
structure SliceSpaces (𝒯 : Theory T V D) (Λ X Y : Type*) [TopologicalSpace Λ] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The elements of `X` as variations of class `L²_1`. -/
  variation : X →L[ℝ] 𝒯.bundle.jets
  /-- The elements of `Y` as square integrable values. -/
  value : Y →L[ℝ] Lp D 2 T.volume
  /-- The inner product of variations for the metric with the parameter `l` is that of their images
  under this map. -/
  embedding : Λ → Lp D 2 T.volume →L[ℝ] Lp D 2 T.volume
  continuous_embedding : Continuous embedding
  injective_embedding (l : Λ) : Function.Injective (embedding l)

namespace Problem

open FurtherProofs.InstantonKnot (IsPart IsTranslateChart)

variable {𝒯 : Theory T V D} (P : Problem 𝒯 Λ Φ) {X Y : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (W : SliceSpaces 𝒯 Λ X Y) {S : Type*}
  [PseudoEMetricSpace S]

/-- **The slice at the solution `z`.**  The points `y` of the space `S` are the solutions `f y`.
The map `Ψ` is the equation with gauge fixing near `z`, and its zeros in `U` are one solution from
each class near `z`. -/
structure IsSlice (G : Type*) [Group G] [MulAction G S] (f : S → Λ × (M → V)) (z : S)
    (Ψ : Λ × X → Y × Φ) (U : Set (Λ × X)) : Prop extends
    IsTranslateChart G (fun x y => 𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y)) z Ψ U where
  isLinearization : P.IsLinearization (f z) (P.linearization (f z))
  /-- The derivative is the linearised problem for the variations in `X`. -/
  isPart : IsPart ((ContinuousLinearMap.id ℝ Λ).prodMap W.variation)
    (W.value.prodMap (ContinuousLinearMap.id ℝ Φ)) (fderiv ℝ Ψ 0) (P.linearization (f z))
  /-- The linearised problems are continuous along the slice. -/
  eventually_linearization_mem : ∀ N ∈ 𝓝 (P.linearization (f z)), ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∀ y,
    𝒯.IsTranslate (f z) (x.1, W.variation x.2) (f y) → P.linearization (f y) ∈ N
  /-- To first order the inner product with the kernel is constant on orbits. -/
  eventually_inner_le (k : Λ × 𝒯.bundle.jets) : P.linearization (f z) k = 0 → ∀ c : ℝ≥0, 0 < c →
    ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪W.embedding (f z).1 (𝒯.bundle.jetValue k.2), W.embedding (f z).1
        (𝒯.difference (f z).2 (f p.1).2 - 𝒯.difference (f z).2 (f p.2).2)⟫| ≤
          c * (edist p.1 z + edist p.2 z)

/-- **A space of solutions with slices.**  The points of `S` are the solutions in `K`, and the
orbits of `G` are the classes of gauge equivalence. -/
structure HasSlices (K : Set (Λ × (M → V))) (G : Type*) [Group G] [MulAction G S]
    (f : S → Λ × (M → V)) : Prop where
  range_eq : range f = P.solutions K
  exists_smul_eq_iff {y y' : S} : (∃ g : G, g • y = y') ↔
    (f y).1 = (f y').1 ∧ 𝒯.IsGaugeEquivalent (f y).2 (f y').2
  exists_isSlice (z : S) : ∃ Ψ U, P.IsSlice W G f z Ψ U

/-- **Signs of the linearised problems.**  The function `sgn` gives signs to the isomorphisms which
have the same equation as the linearised problem, and perhaps other conditions. -/
structure IsSign (f : S → Λ × (M → V))
    (sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ) : Prop where
  eq_one_or {y : S} {L A : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P.IsLinearization (f y) L → A.IsInvertible → (∀ x, (A x).1 = (L x).1) →
      sgn (f y) A = 1 ∨ sgn (f y) A = -1
  eq_mul_relSign {y : S} {L A B : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P.IsLinearization (f y) L → A.IsInvertible → B.IsInvertible → (∀ x, (A x).1 = (L x).1) →
      (∀ x, (B x).1 = (L x).1) → sgn (f y) B = sgn (f y) A * relSign A B
  /-- The signs are locally constant: for solutions near `z`, with a small difference of
  class `L²_1`. -/
  eventually_eq {z : S} {L A : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P.IsLinearization (f z) L → A.IsInvertible → (∀ x, (A x).1 = (L x).1) →
      ∀ᶠ p : S × (Λ × 𝒯.bundle.jets) × (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) in
        𝓝 (z, 0, A), 𝒯.IsTranslate (f z) p.2.1 (f p.1) → ∀ L', P.IsLinearization (f p.1) L' →
          (∀ x, (p.2.2 x).1 = (L' x).1) → sgn (f p.1) p.2.2 = sgn (f z) A

/-- **The gauge transformation `g` carries the linearised problems and their signs along.**  It acts
on variations by `a`, on their values by `r` and on the values of the equation by `b`. -/
structure IsEquivariant {G : Type*} [Group G] [MulAction G S] (f : S → Λ × (M → V))
    (sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ) (g : G)
    (a : 𝒯.bundle.jets ≃L[ℝ] 𝒯.bundle.jets) (b r : Lp D 2 T.volume ≃ₗᵢ[ℝ] Lp D 2 T.volume) :
    Prop where
  jetValue_apply (J : 𝒯.bundle.jets) : 𝒯.bundle.jetValue (a J) = r (𝒯.bundle.jetValue J)
  embedding_apply (l : Λ) (w : Lp D 2 T.volume) : W.embedding l (r w) = r (W.embedding l w)
  difference_smul (y y' : S) : 𝒯.difference (f (g • y)).2 (f (g • y')).2 =
    r (𝒯.difference (f y).2 (f y').2)
  isLinearization {y : S} {L L' : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P.IsLinearization (f y) L → (∀ l J, L' (l, a J) = (b (L (l, J)).1, (L (l, J)).2)) →
      P.IsLinearization (f (g • y)) L'
  sgn_eq {y : S} {L A A' : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    P.IsLinearization (f y) L → A.IsInvertible → (∀ x, (A x).1 = (L x).1) →
      (∀ l J, A' (l, a J) = (b (A (l, J)).1, (A (l, J)).2)) → sgn (f (g • y)) A' = sgn (f y) A

end Problem

end FurtherProofs.Orbifold
