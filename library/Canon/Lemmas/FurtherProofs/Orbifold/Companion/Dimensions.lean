/-
Families of perturbations without solutions of small dimension on related bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Reglued
import Canon.Lemmas.FurtherProofs.Orbifold.Count.DimensionsFrom

/-!
# Dimensions of solutions on related bundles

Bubbles lower the dimension of solutions and may change the bundle in small holes.  If there are no
solutions of small dimension on any bundle which is the same near a closed set, no bubbles can form.

## Main definitions

* `FurtherProofs.Orbifold.Family.HasDimensionsBelow P W C K m`: on all bundles which are the same
  near `C` the solutions have at least the dimension `m`.
* `FurtherProofs.Orbifold.Family.HasRegluedDimensions P W C K m`: the same on the bundles which
  are changed in holes off `C`.

## Main results

* `FurtherProofs.Orbifold.Family.IsRegularBelow.hasDimensionsBelow`: no dimension is negative if
  the family is regular.
-/

open scoped Manifold

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Family F Λ} {W : F.Ends N ε} {C : Set M} {K : Set Λ}

variable (P W C K) in
/-- The terms of the family `P` lie in the closed set `C`, which contains the ends.  On all bundles
which are the same near `C` the solutions with parameters in `K` have at least the dimension `m`. -/
structure HasDimensionsBelow (m : ℤ) : Prop where
  isClosed : IsClosed C
  mem (x : M) : 0 < W.time x → x ∈ C
  isWithin : P.IsWithin C
  hasDimensionsFrom {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F C) :
    (h.carryFamily isClosed isWithin).HasDimensionsFrom (h.ends W mem) K m

variable (P W C K) in
/-- The terms of the family `P` lie in the closed set `C`, which contains the ends.  On all bundles
which are changed in a hole off `C` the solutions with parameters in `K` have at least the dimension
`m`. -/
structure HasRegluedDimensions (m : ℤ) : Prop where
  isClosed : IsClosed C
  mem (x : M) : 0 < W.time x → x ∈ C
  isWithin : P.IsWithin C
  hasDimensionsFrom {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} {N B : Set M}
    (h : F'.IsRelative F C) (hB : Disjoint B C) (h' : F'.IsReglued F N B) :
    (h.carryFamily isClosed isWithin).HasDimensionsFrom (h.ends W mem) K m

/-- The holes may be large. -/
theorem HasDimensionsBelow.hasRegluedDimensions {m : ℤ} (h : P.HasDimensionsBelow W C K m) :
    P.HasRegluedDimensions W C K m :=
  ⟨h.isClosed, h.mem, h.isWithin, fun h' _ _ => h.hasDimensionsFrom h'⟩

/-- **Regular families** have no solutions of negative dimension. -/
theorem IsRegularBelow.hasDimensionsBelow {k : ℤ} (h : P.IsRegularBelow W C K k) (hk : -1 ≤ k) :
    P.HasDimensionsBelow W C K 0 where
  isClosed := h.isClosed
  mem := h.mem
  isWithin := h.isWithin
  hasDimensionsFrom h' x d z hz hzK := by
    by_contra hd
    exact hd ((h.isRegularTo h' x).nonneg ⟨hz.1, hz.2.1, hzK⟩ hz.2.2 (by omega))

end FurtherProofs.Orbifold.Family
