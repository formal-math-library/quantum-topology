/-
Manifolds which consist of two others whose ends are joined in necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime

/-!
# Joined ends

Let slices of an orbifold `M` cut it into the orbifolds `L` and `R`, which have metrics with an
infinite end on each side of the slices.  Then `M` has metrics with necks of every length, whose
halves are parts of `L` and `R`.  There may be several slices, so the second orbifold may be a
cylinder which joins two ends of the first one.

## Main definitions

* `FurtherProofs.Orbifold.AreOpposite Φ Φ' g`: ends with the same slices and opposite
  directions.
* `FurtherProofs.Orbifold.IsJoined I Φ Φ' g a a' c`: the orbifold which they make up.
* `FurtherProofs.Orbifold.IsStretched Φ Φ' g a a' c r j j' b`: parts of `L` and `R` which
  overlap in longer necks.
* `FurtherProofs.Orbifold.IsEndTime Φ s`: the time on ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function
open FurtherProofs.PropertyP (lateTime)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (IsLocalDiffeomorphAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*}

/-- The ends `Φ k` of one orbifold and `Φ' k` of another have the same slices and opposite
directions. -/
structure AreOpposite (Φ : K → T₁.End J) (Φ' : K → T₂.End J)
    (g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice) : Prop where
  disjoint_left : Pairwise (onFun Disjoint fun k => (Φ k).map.target)
  disjoint_right : Pairwise (onFun Disjoint fun k => (Φ' k).map.target)
  sign_eq (k : K) : (Φ' k).sign = -(Φ k).sign
  isIdentification (k : K) :
    (Φ k).frame.IsIdentification (Φ' k).frame (g k).toOpenPartialHomeomorph

/-- The orbifold `M` consists of the images of `L` and `R` and of slices between them: the ends
`Φ k` of `L` and `Φ' k` of `R` are the two sides of the neck `c k`. -/
structure IsJoined (Φ : K → T₁.End J) (Φ' : K → T₂.End J) (g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice)
    (a : L → M) (a' : R → M) (c : ∀ k, ℝ × (Φ k).Slice → M) : Prop extends AreOpposite Φ Φ' g where
  isLocalDiffeomorph_left (x : L) : IsLocalDiffeomorphAt I₁ I a x
  isLocalDiffeomorph_right (x : R) : IsLocalDiffeomorphAt I₂ I a' x
  injective_left : Injective a
  injective_right : Injective a'
  disjoint : Disjoint (range a) (range a')
  isLocalDiffeomorphAt_neck (k : K) (y : (Φ k).Slice) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I (c k) (0, y)
  injective_neck : Injective fun p : Σ k, (Φ k).Slice => c p.1 (0, p.2)
  /-- The slices in the middle of the necks are the rest of the orbifold. -/
  compl_eq : (range a ∪ range a')ᶜ = ⋃ k, range fun y => c k (0, y)
  neck_left (k : K) (t : ℝ) (y : (Φ k).Slice) : 0 < t → t < 1 →
    c k (-(Φ k).sign * t, y) = a ((Φ k).map ((Φ k).sign * (1 / t - 1), y))
  neck_right (k : K) (t : ℝ) (y : (Φ k).Slice) : 0 < t → t < 1 →
    c k ((Φ k).sign * t, y) = a' ((Φ' k).map (-(Φ k).sign * (1 / t - 1), g k y))

/-- The orbifold `M` with a neck of length `2 r + 6` in the place of each neck `c k`: the ends `Φ k`
and `Φ' k` overlap, and the place on the neck at the time `t` is `b t`. -/
structure IsStretched (Φ : K → T₁.End J) (Φ' : K → T₂.End J)
    (g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice) (a : L → M) (a' : R → M)
    (c : ∀ k, ℝ × (Φ k).Slice → M) (r : ℝ) (j : OpenPartialHomeomorph L M)
    (j' : OpenPartialHomeomorph R M) (b : ℝ → ℝ) : Prop where
  apply_left (x : L) : x ∉ ⋃ k, (Φ k).map.target → x ∈ j.source ∧ j x = a x
  apply_right (x : R) : x ∉ ⋃ k, (Φ' k).map.target → x ∈ j'.source ∧ j' x = a' x
  abs_lt_one (t : ℝ) : t ∈ Ioo 0 (2 * r + 6) → |b t| < 1
  apply_map_left (k : K) (t : ℝ) (y : (Φ k).Slice) : t ∈ Ioo 0 (2 * r + 3) →
    (Φ k).map ((Φ k).sign * t, y) ∈ j.source ∧
      j ((Φ k).map ((Φ k).sign * t, y)) = c k ((Φ k).sign * b t, y)
  apply_map_right (k : K) (t : ℝ) (y : (Φ k).Slice) : t ∈ Ioo 3 (2 * r + 6) →
    (Φ' k).map ((Φ k).sign * (t - (2 * r + 6)), g k y) ∈ j'.source ∧
      j' ((Φ' k).map ((Φ k).sign * (t - (2 * r + 6)), g k y)) = c k ((Φ k).sign * b t, y)
  exists_of_mem_source (x : L) : x ∈ (j.trans j'.symm).source →
    ∃ k, ∃ t ∈ Ioo 3 (2 * r + 3), ∃ y, x = (Φ k).map ((Φ k).sign * t, y)

/-- The function `s` is the time on the ends `Φ k`, which starts at `3`, and constant elsewhere. -/
structure IsEndTime (Φ : K → T₁.End J) (s : L → ℝ) : Prop extends T₁.IsNeckTime s where
  apply_map (k : K) (p : ℝ × (Φ k).Slice) : p ∈ (Φ k).map.source →
    s ((Φ k).map p) = lateTime ((Φ k).sign * p.1 - 1)
  eq_neg_one (x : L) : x ∉ ⋃ k, (Φ k).map.target → s x = -1

end FurtherProofs.Orbifold
