import Canon.Lemmas.FurtherNotions.SingularManifold.Basic

/-!
# The collars of the strata of a manifold with singularities

The maps from the cones of a manifold with singularities, read on its open strata: for a stratum `j`
and every deeper stratum the distance, cut off at a common width, the point of the deeper stratum
beneath, and the map that changes the distance.  This file lists their properties; from them the
cut-open form is built.

## Main definitions

* `ConeMaps.CollarSystem`: the collars of one width.
-/

open Bundle HigherBord Set

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ}

/-- The codimension `j ≤ i` as one of a stratum of the links of codimension `i + 1`. -/
abbrev linkIdx {i : Fin k} {j : Fin (k + 1)} (h : (j : ℕ) ≤ i) : Fin ((i : ℕ) + 1) :=
  ⟨j, Nat.lt_succ_of_le h⟩

namespace ConeMaps

variable {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

/-- For every stratum `j` and every deeper stratum, of codimension `i + 1 > j`, the distance
`height` from it, cut off at the common width `4 a`, the point `foot` of it beneath and the map
`slide` that puts the distance to a given value. -/
structure CollarSystem (S : ConeMaps X M) where
  /-- A quarter of the width. -/
  a : ℝ
  /-- The distance from a deeper stratum, cut off at the width. -/
  height : Fin k → ∀ j : Fin (k + 1), S.Stratum j → ℝ
  /-- The point of a deeper stratum beneath. -/
  foot : ∀ (i : Fin k) (j : Fin (k + 1)), Nonempty (S.Stratum i.succ) → S.Stratum j →
    S.Stratum i.succ
  /-- The map that puts the distance to a given value. -/
  slide : Fin k → ∀ j : Fin (k + 1), ℝ × S.Stratum j → S.Stratum j
  /-- The width is positive. -/
  pos : 0 < a
  /-- The cones are longer. -/
  lt_width : ∀ x, 4 * a < S.width x
  /-- The distances are positive. -/
  height_pos : ∀ i j y, 0 < height i j y
  /-- The distances are cut off. -/
  height_le : ∀ i j y, height i j y ≤ 4 * a
  /-- The distances are continuous. -/
  continuous_height : ∀ (i : Fin k) (j : Fin (k + 1)), (j : ℕ) ≤ i → Continuous (height i j)
  /-- The part of a stratum at a distance from all deeper strata is compact. -/
  isCompact_le : ∀ (j : Fin (k + 1)) (δ : ℝ), 0 < δ →
    IsCompact {y : S.Stratum j | ∀ i : Fin k, (j : ℕ) ≤ i → δ ≤ height i j y}
  /-- On the cones the maps are what they are called. -/
  apply_cone : ∀ (i : Fin k) (j : Fin (k + 1)) (h : (j : ℕ) ≤ i)
    (hne : Nonempty (S.Stratum i.succ)), ∀ x ∈ S.openLinkPoints i (linkIdx h), ∀ r, 0 < r →
      r < 4 * a → ∀ y : S.Stratum j, y.1 = S.cone i (r, .mk (linkIdx h) x) →
        height i j y = r ∧ foot i j hne y = x.1.2 ∧ ∀ r', 0 < r' → r' < 4 * a →
          (slide i j (r', y)).1 = S.cone i (r', .mk (linkIdx h) x)
  /-- The points nearer than the width are on the cones. -/
  exists_cone : ∀ (i : Fin k) (j : Fin (k + 1)) (h : (j : ℕ) ≤ i) (y : S.Stratum j),
    height i j y < 4 * a → ∃ x ∈ S.openLinkPoints i (linkIdx h),
      y.1 = S.cone i (height i j y, .mk (linkIdx h) x)
  /-- Where they are not cut off the distances are smooth. -/
  smooth_height : ∀ (i : Fin k) (j : Fin (k + 1)), (j : ℕ) ≤ i →
    ContMDiffOn (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞ (height i j) {y | height i j y < 4 * a}
  /-- The projections to the deeper strata are smooth. -/
  smooth_foot : ∀ (i : Fin k) (j : Fin (k + 1)) (hne : Nonempty (S.Stratum i.succ)), (j : ℕ) ≤ i →
    ContMDiffOn (𝓡 (n - (j : ℕ))) (𝓡 (n - (i.succ : ℕ))) ∞ (foot i j hne)
      {y | height i j y < 4 * a}
  /-- Changing a distance is smooth. -/
  smooth_slide : ∀ (i : Fin k) (j : Fin (k + 1)), (j : ℕ) ≤ i →
    ContMDiffOn (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) ∞ (slide i j)
      {q | (0 < q.1 ∧ q.1 < 4 * a) ∧ height i j q.2 < 4 * a}
  /-- A value of the link at `u`, `b` and the value of `v` is that of a vector with the radial
  component `b` over `v`. -/
  frame_cone : ∀ (i : Fin k) (j : Fin (k + 1)) (h : (j : ℕ) ≤ i)
    (hne : Nonempty (S.Stratum i.succ)), ∀ x ∈ S.openLinkPoints i (linkIdx h), ∀ r, 0 < r →
      r < 4 * a → ∀ y : S.Stratum j, y.1 = S.cone i (r, .mk (linkIdx h) x) →
        ∀ (u : ℕ → ℝ) (b : ℝ) (v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2)
          (z : (X.bundle j).Total),
          (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), z) ∈ X.link i (linkIdx h) →
          ∃ w : TangentSpace (𝓡 (n - (j : ℕ))) y, S.frame j ⟨y, w⟩ = z ∧
            mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (height i j) y w = b ∧
            tangentMap (𝓡 (n - (j : ℕ))) (𝓡 (n - (i.succ : ℕ))) (foot i j hne) ⟨y, w⟩ = ⟨x.1.2, v⟩
  /-- The structure is constant along the intervals. -/
  frame_slide : ∀ (i : Fin k) (j : Fin (k + 1)), (j : ℕ) ≤ i → ∀ y : S.Stratum j,
    height i j y < 4 * a → ∀ (w : TangentSpace (𝓡 (n - (j : ℕ))) y) (r : ℝ), 0 < r → r < 4 * a →
      S.frame j (tangentMap (𝓘(ℝ).prod (𝓡 (n - (j : ℕ)))) (𝓡 (n - (j : ℕ))) (slide i j)
        ⟨(r, y), (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (height i j) y w, w)⟩) = S.frame j ⟨y, w⟩
  /-- In the links at the labels of the strata a radial coordinate less than the width can be
  changed. -/
  link_update : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (s : S.Stratum i.succ) (e u : ℕ → ℝ) (b : ℝ)
    (v : TangentSpace (𝓡 (n - (i.succ : ℕ))) s) (z),
    (((e, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i j → ∀ i' : Fin (i : ℕ), (j : ℕ) ≤ i' →
      e (radialCoord i i') < 4 * a → ∀ t, 0 ≤ t → t < 4 * a →
        (((Function.update e (radialCoord i i') t, u), (b, S.frame i.succ ⟨s, v⟩)), z) ∈ X.link i j
  /-- On a cone the distance from a less deep stratum is the radial coordinate of the link.  The
  other two maps change this coordinate and forget it. -/
  height_link : ∀ (i i' : Fin k) (j : Fin (k + 1)) (h : (j : ℕ) ≤ i') (hi : i' < i),
    ∀ x ∈ S.openLinkPoints i (linkIdx (h.trans hi.le)), ∀ r, 0 < r → r < 4 * a →
      ∀ y : S.Stratum j, y.1 = S.cone i (r, .mk (linkIdx (h.trans hi.le)) x) →
        height i' j y = min (x.1.1 (radialCoord i i')) (4 * a) ∧
        (x.1.1 (radialCoord i i') < 4 * a →
          (∀ t, 0 < t → t < 4 * a → ∃ h', (slide i' j (t, y)).1 =
            S.cone i (r, .mk (linkIdx (h.trans hi.le))
              ⟨(Function.update x.1.1 (radialCoord i i') t, x.1.2), h'⟩)) ∧
          ∀ hne, ∃ h', (foot i' j hne y).1 = S.cone i (r, .mk (linkIdx (i := i) (j := i'.succ) hi)
            ⟨((stratumCoords i ((i' : ℕ) + 1)).indicator x.1.1, x.1.2), h'⟩))
  /-- The distance from a deeper stratum is that of the point beneath. -/
  height_foot : ∀ (i i' : Fin k) (j : Fin (k + 1)), (j : ℕ) ≤ i' → i' < i → ∀ (hne)
    (y : S.Stratum j), height i' j y < 4 * a →
      height i i'.succ (foot i' j hne y) = height i j y

end ConeMaps

end CobordismSingularities
