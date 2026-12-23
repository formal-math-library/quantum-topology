/-
Walls which lie in a given part of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Apart
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CarryTo
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsReplicas

/-!
# Walls in a given part

A closed wall bounds a part of a four-orbifold.  If both lie in the set `A`, then the wall is apart
from all others which are far from `A`, and it is found wherever `A` is.

## Main definition

* `FurtherProofs.Orbifold.Wall.LiesIn w A`: the wall `w` and its inside lie in `A`.

## Main results

* `FurtherProofs.Orbifold.Wall.LiesIn.areApart`: other walls.
* `FurtherProofs.Orbifold.Wall.LiesIn.exists_isReplica`: the same wall in another orbifold.
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N N' : SliceDatum J} {r δ : ℝ} {A : Set M}

/-- The wall `w` and the part inside of it lie in the set `A`. -/
structure Wall.LiesIn (w : Wall F N r) (A : Set M) : Prop where
  core_subset : w.core ⊆ A
  mem {x : M} : w.place x < r + 4 → x ∈ A

namespace Wall.LiesIn

variable {w : Wall F N r}

theorem mono (h : w.LiesIn A) {B : Set M} (hAB : A ⊆ B) : w.LiesIn B :=
  ⟨h.core_subset.trans hAB, fun hx => hAB (h.mem hx)⟩

/-- It is enough to know the middle of the wall. -/
theorem of_place_nonpos (h : ∀ x, x ∈ w.core ∨ w.place x ≤ 0 → x ∈ A) :
    w.LiesIn A where
  core_subset x hx := h x (.inl hx)
  mem {x} hx := by
    rcases le_or_gt (w.place x) 0 with h1 | h1
    · exact h x (.inr h1)
    · exact h x (.inl (w.target_subset (w.mem_target_iff.2 (abs_lt.2 ⟨by linarith, hx⟩))))

/-- **Other walls** which are far from `A`. -/
theorem areApart (h : w.LiesIn A) {w' : Wall F N' r}
    (hA : ∀ x ∈ A, x ∉ w'.core ∧ δ * w'.place x ≤ -(r + 4)) : w.AreApart w' 1 δ where
  disjoint_core := disjoint_left.2 fun x hx => (hA x (h.core_subset hx)).1
  place_le {x} hx := (hA x (h.mem (by linarith))).2
  le_place {x} hx := by
    rw [one_mul]
    exact not_lt.1 fun h1 => by linarith [(hA x (h.mem h1)).2]
  place_le_of_mem_core hx := (hA _ (h.core_subset hx)).2
  le_place_of_mem_core {x} hx := by
    rw [one_mul]
    exact not_lt.1 fun h1 => (hA x (h.mem h1)).1 hx

/-- **The same wall in another orbifold**, where the set `A` is found. -/
theorem exists_isReplica {M' : Type*} [TopologicalSpace M'] [T2Space M'] [OrbifoldSpace I M']
    {T' : MetricFrame I M' 4} {F' : QuaternionBundle T'} (h : w.LiesIn A)
    {j : OpenPartialHomeomorph M M'}
    (hj : F.toMetricBundle.IsIdentification F'.toMetricBundle j) {K : Set M} (hK : IsCompact K)
    (hAK : A ⊆ K) (hKj : K ⊆ j.source) : ∃ w' : Wall F' N r, w'.core = j '' w.core ∧
      w'.LiesIn (j '' A) ∧ w.IsReplica w' j ∅ ∧
      ∀ x ∈ j.source, w'.metric.toFun (j x) = w.metric.toFun x := by
  obtain ⟨w', h1, h2, h3, h4, h5⟩ := w.exists_carry_of_isCompact hj hK hKj
    (h.core_subset.trans hAK) fun x hx => hAK (h.mem hx)
  refine ⟨w', h1, ⟨h1 ▸ image_mono h.core_subset, fun {y} hy => ?_⟩,
    isReplica_of_core_eq h1 (h.core_subset.trans (hAK.trans hKj)) (fun p _ => by rw [h4]; rfl)
      (fun x hx => ?_) (fun x hx => h5 x (hKj (hAK (h.core_subset hx)))) (empty_disjoint _), h5⟩
  · obtain ⟨x, hx, rfl⟩ := not_not.1 fun h6 => hy.ne (h3 y h6)
    rw [h2 x hx] at hy
    exact ⟨x, h.mem ((min_lt_iff.1 hy).resolve_right (lt_irrefl _)), rfl⟩
  · by_cases hxK : x ∈ K
    · rw [h2 x hxK, min_assoc, min_self]
    · rw [h3 _ fun ⟨y, hy, h6⟩ => hxK (j.injOn (hKj hy) hx h6 ▸ hy), min_self,
        min_eq_right (not_lt.1 fun h6 => hxK (hAK (h.mem h6)))]

end Wall.LiesIn

end FurtherProofs.Orbifold
