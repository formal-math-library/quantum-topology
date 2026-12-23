/-
Changing the sign assignment of a cube gives an equivalent complex.
-/
import Canon.Khovanov.SignAssignment
import Canon.Lemmas.Homology.GradedMatrixHomotopy
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.RankTwoPlanar
import Mathlib.Tactic.LinearCombination

/-!
# Independence of the sign assignment

A cube with edge maps `E c` and signs `sgn` has the matrix `∑ c, sgn s c * E c`.  Any two families
of signs that make all squares anticommute differ by a sign at every state, so the two matrices
are conjugate by signs of degree zero.

## Main results

* `KhovanovB.RankTwo.exists_gauge_between`: two anticommuting sign families differ by a gauge.
* `KhovanovB.RankTwo.exists_sign_conjugation`: the two matrices are conjugate by signs.
* `KhovanovB.RankTwo.exists_gauge_edgeSum`: on a diagram, conjugation to the standard signs.
* `KhovanovB.RankTwo.sum_signedEdgeSum_mul_eq_zero`: the square is zero for any sign assignment.
-/

universe u w

namespace KhovanovB

namespace RankTwo

open Function

variable {n : ℕ}

/-- Two families of signs whose products around every square are opposite differ by signs of the
states at the two ends of every edge. -/
theorem exists_gauge_between (σ τ : (Fin n → Bool) → Fin n → ℤ) (hσ1 : ∀ s c, σ s c * σ s c = 1)
    (hτ1 : ∀ s c, τ s c * τ s c = 1)
    (hσ : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      σ s c * σ (update s c true) c' = -(σ s c' * σ (update s c' true) c))
    (hτ : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      τ s c * τ (update s c true) c' = -(τ s c' * τ (update s c' true) c)) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s c, s c = false → σ s c = η s * τ s c * η (update s c true) := by
  obtain ⟨η, hη, h⟩ := CubeGauge.exists_potential (fun s c => σ s c * τ s c)
    (fun s c => by linear_combination (τ s c * τ s c) * hσ1 s c + hτ1 s c)
    (fun s c c' hne hc hc' => by
      linear_combination (τ s c * τ (update s c true) c') * hσ s c c' hne hc hc' -
        (σ s c' * σ (update s c' true) c) * hτ s c c' hne hc hc')
  refine ⟨η, hη, fun s c hs => ?_⟩
  linear_combination τ s c * h s c hs - σ s c * hτ1 s c

/-- A sign assignment of a diagram consists of signs. -/
theorem sign_mul_self_of_isSignAssignment {D : Diagram.PD} {σ : D.State → D.Crossing → ℤ}
    (h : IsSignAssignment D σ) (s : D.State) (c : D.Crossing) : σ s c * σ s c = 1 := by
  rcases h.1 s c with h1 | h1 <;> rw [h1] <;> rfl

variable {K : Type u} [CommRing K] {G : Type*}

/-- The matrices of one cube for two families of signs are conjugate by signs of the
generators, given by the state `st x` of a generator `x`. -/
theorem exists_sign_conjugation (st : G → Fin n → Bool) (E : Fin n → G → G → K)
    (hE : ∀ c x y, E c x y ≠ 0 → st x c = false ∧ st y = update (st x) c true)
    (σ τ : (Fin n → Bool) → Fin n → ℤ) (hσ1 : ∀ s c, σ s c * σ s c = 1)
    (hτ1 : ∀ s c, τ s c * τ s c = 1)
    (hσ : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      σ s c * σ (update s c true) c' = -(σ s c' * σ (update s c' true) c))
    (hτ : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      τ s c * τ (update s c true) c' = -(τ s c' * τ (update s c' true) c)) :
    ∃ η : G → ℤ, (∀ x, η x * η x = 1) ∧ ∀ x y,
      (∑ c, (σ (st x) c : K) * E c x y) * (η y : K) =
        (η x : K) * ∑ c, (τ (st x) c : K) * E c x y := by
  obtain ⟨η, hη, hg⟩ := exists_gauge_between σ τ hσ1 hτ1 hσ hτ
  refine ⟨fun x => η (st x), fun x => hη (st x), fun x y => ?_⟩
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : E c x y = 0
  · simp [h0]
  · obtain ⟨hc, hy⟩ := hE c x y h0
    have h1 : (η (st y) : K) * (η (st y) : K) = 1 := by rw [← Int.cast_mul, hη, Int.cast_one]
    rw [hg (st x) c hc, ← hy, Int.cast_mul, Int.cast_mul]
    linear_combination ((η (st x) : K) * (τ (st x) c : K) * E c x y) * h1

variable {σS : Type w} [SetLike σS K] [AddSubgroupClass σS K] {𝒜 : ℤ → σS} [GradedRing 𝒜]

end RankTwo

namespace RankTwo

open Diagram

variable {K : Type*} [CommRing K] {D : PD}

/-- The signed sum of edge maps for a sign assignment is conjugate, by signs of the states, to
the one for the standard signs. -/
theorem exists_gauge_edgeSum {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) :
    ∃ η : D.State → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ (e : D.Crossing → EnhancedState D → EnhancedState D → K),
        (∀ c x y, e c x y ≠ 0 →
          x.state c = false ∧ y.state = Function.update x.state c true) →
        ∀ x y, ∑ c, (σ x.state c : K) * e c x y =
          (η x.state : K) * (∑ c, (edgeSign x.state c : K) * e c x y) * (η y.state : K) := by
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge σ
    (fun s c => by rcases hσ.1 s c with h | h <;> rw [h] <;> norm_num) hσ.2
  refine ⟨η, hη, fun e he x y => ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : e c x y = 0
  · simp [h0]
  · obtain ⟨hc, hy⟩ := he c x y h0
    rw [hg x.state c hc, hy, show CubeCommutes.edgeSign x.state c = edgeSign x.state c from rfl]
    push_cast
    ring

/-- **The rank two complex is a complex for every sign assignment.** -/
theorem sum_signedEdgeSum_mul_eq_zero (h : D.IsPlanar) {σ : D.State → D.Crossing → ℤ}
    (hσ : IsSignAssignment D σ) (a b : K) (m Δ : Bool → Bool → Bool → K)
    (hm : ∀ u v w, m u v w = if u && v then (if w then a else b)
      else if w = (u || v) then 1 else 0)
    (hΔ : ∀ u v w, Δ u v w = if u then (if v && w then 1 else if !v && !w then b else 0)
      else if v != w then 1 else if !v && !w then -a else 0)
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
    (x z : EnhancedState D) :
    ∑ y, (∑ c, (σ x.state c : K) * e c x y) * (∑ c, (σ y.state c : K) * e c y z) = 0 := by
  obtain ⟨η, hη, hg⟩ := exists_gauge_edgeSum (K := K) hσ
  have hsupp : ∀ c x y, e c x y ≠ 0 →
      x.state c = false ∧ y.state = Function.update x.state c true := fun c x y hne => by
    rw [he] at hne
    by_contra hno
    exact hne (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩)
  have h2 : ∀ y : EnhancedState D,
      (∑ c, (σ x.state c : K) * e c x y) * (∑ c, (σ y.state c : K) * e c y z) =
        (η x.state : K) * (η z.state : K) *
          ((∑ c, (edgeSign x.state c : K) * e c x y) *
            (∑ c, (edgeSign y.state c : K) * e c y z)) := fun y => by
    have hu : (η y.state : K) * (η y.state : K) = 1 := by
      rw [← Int.cast_mul, hη, Int.cast_one]
    rw [hg e hsupp x y, hg e hsupp y z]
    linear_combination ((η x.state : K) * (∑ c, (edgeSign x.state c : K) * e c x y) *
      (∑ c, (edgeSign y.state c : K) * e c y z) * (η z.state : K)) * hu
  rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.mul_sum,
    sum_edgeSum_mul_eq_zero h a b m Δ hm hΔ e he, mul_zero]

end RankTwo

end KhovanovB
