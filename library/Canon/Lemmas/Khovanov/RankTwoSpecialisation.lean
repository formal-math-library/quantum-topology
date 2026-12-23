/-
The cube of a rank two Frobenius system under ring homomorphisms, and its classical cases.
-/
import Canon.Khovanov.Lee

/-!
# Specialisations of the rank two cube

The signed sum of the edge maps of a diagram commutes with ring homomorphisms, and for structure
constants that are integers it is the image of the integer matrix `KhovanovB.cubeIncidence`.
The structure constants of `X² = h X + t`, `Δ 1 = 1 ⊗ X + X ⊗ 1 - h 1 ⊗ 1`, `Δ X = X ⊗ X + t 1 ⊗ 1`
are Khovanov's at `(h, t) = (0, 0)` and Lee's at `(0, 1)`.

## Main results

* `KhovanovB.RankTwo.map_edgeSum`: naturality in the ring.
* `KhovanovB.RankTwo.edgeSum_eq_intCast`: integer structure constants.
* `KhovanovB.RankTwo.table_zero_zero`, `KhovanovB.RankTwo.table_zero_one`: the two classical
  systems.
-/

namespace KhovanovB

namespace RankTwo

open Diagram

variable {K L : Type*} [CommRing K] [CommRing L] {D : PD}

/-- The signed sum of the edge maps commutes with ring homomorphisms. -/
theorem map_edgeSum (φ : K →+* L) (m Δ : Bool → Bool → Bool → K) (m' Δ' : Bool → Bool → Bool → L)
    (hm : ∀ u v w, φ (m u v w) = m' u v w) (hΔ : ∀ u v w, φ (Δ u v w) = Δ' u v w)
    (e : D.Crossing → EnhancedState D → EnhancedState D → K)
    (he : ∀ c x y, e c x y = if x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops,
          y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) then
      if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) then
        m (x.label (D.dartCircle x.state (c, 0))) (x.label (D.dartCircle x.state (c, 2)))
          (y.label (D.dartCircle y.state (c, 0)))
      else if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) then
        Δ (x.label (D.dartCircle x.state (c, 0))) (y.label (D.dartCircle y.state (c, 0)))
          (y.label (D.dartCircle y.state (c, 2)))
      else 0
    else 0)
    (e' : D.Crossing → EnhancedState D → EnhancedState D → L)
    (he' : ∀ c x y, e' c x y = if x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops,
          y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) then
      if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) then
        m' (x.label (D.dartCircle x.state (c, 0))) (x.label (D.dartCircle x.state (c, 2)))
          (y.label (D.dartCircle y.state (c, 0)))
      else if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) then
        Δ' (x.label (D.dartCircle x.state (c, 0))) (y.label (D.dartCircle y.state (c, 0)))
          (y.label (D.dartCircle y.state (c, 2)))
      else 0
    else 0)
    (sgn : D.State → D.Crossing → ℤ) (x y : EnhancedState D) :
    φ (∑ c, (sgn x.state c : K) * e c x y) = ∑ c, (sgn x.state c : L) * e' c x y := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_intCast, he, he']
  simp only [apply_ite φ, map_zero, hm, hΔ]

/-- For integer structure constants the signed sum of the edge maps is the image of the integer
incidence matrix of the diagram. -/
theorem edgeSum_eq_intCast (m Δ : Bool → Bool → Bool → ℤ) (m' Δ' : Bool → Bool → Bool → L)
    (hm : ∀ u v w, (m u v w : L) = m' u v w) (hΔ : ∀ u v w, (Δ u v w : L) = Δ' u v w)
    (e' : D.Crossing → EnhancedState D → EnhancedState D → L)
    (he' : ∀ c x y, e' c x y = if x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
          D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
          y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
        ∀ l : Fin D.loops,
          y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) then
      if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) then
        m' (x.label (D.dartCircle x.state (c, 0))) (x.label (D.dartCircle x.state (c, 2)))
          (y.label (D.dartCircle y.state (c, 0)))
      else if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) then
        Δ' (x.label (D.dartCircle x.state (c, 0))) (y.label (D.dartCircle y.state (c, 0)))
          (y.label (D.dartCircle y.state (c, 2)))
      else 0
    else 0)
    (x y : EnhancedState D) :
    ∑ c, (edgeSign x.state c : L) * e' c x y = (cubeIncidence m Δ D x y : L) := by
  unfold cubeIncidence
  rw [← eq_intCast (Int.castRingHom L), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, he', edgeIncidence]
  simp only [apply_ite (Int.castRingHom L), map_zero, eq_intCast, hm, hΔ]

/-- At `(h, t) = (0, 0)` the rank two system is Khovanov's. -/
theorem table_zero_zero (u v w : Bool) :
    (mulCoeff u v w : L) = (if u && v then (if w then 0 else 0)
        else if w = (u || v) then 1 else 0) ∧
      (comulCoeff u v w : L) = (if u then (if v && w then 1 else if !v && !w then 0 else 0)
        else if v != w then 1 else if !v && !w then -0 else 0) := by
  cases u <;> cases v <;> cases w <;> simp [mulCoeff, comulCoeff]

/-- At `(h, t) = (0, 1)` the rank two system is Lee's. -/
theorem table_zero_one (u v w : Bool) :
    (leeMulCoeff u v w : L) = (if u && v then (if w then 0 else 1)
        else if w = (u || v) then 1 else 0) ∧
      (leeComulCoeff u v w : L) = (if u then (if v && w then 1 else if !v && !w then 1 else 0)
        else if v != w then 1 else if !v && !w then -0 else 0) := by
  cases u <;> cases v <;> cases w <;> simp [leeMulCoeff, leeComulCoeff]

end RankTwo

end KhovanovB
