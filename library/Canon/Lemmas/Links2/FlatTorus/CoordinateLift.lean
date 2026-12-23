/-
Real functions that represent a coordinate along a singular simplex of a torus.
-/
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Manifold.FlatTorus

/-!
# Lifts of the coordinates of a singular simplex of a torus

Along a singular simplex of the torus `ℝᵈ / ℤᵈ` every coordinate is the class modulo one of a
continuous real function, which is unique up to a constant.

## Main results

* `Published2.FlatTorus.exists_coordinate_lift`: such a function exists.
* `Published2.FlatTorus.lift_sub_eq`: its increments do not depend on the choice.
-/

namespace Published2.FlatTorus

variable {d n : ℕ}

/-- Along a singular simplex of the torus the `i`-th coordinate is the class modulo one of a
continuous real function. -/
theorem exists_coordinate_lift (i : Fin d)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), Manifold.FlatTorus d)) :
    ∃ x : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ s, (x s : UnitAddCircle) = σ s i := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (σ (stdSimplex.vertex 0) i)
  obtain ⟨x, -, hx⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_lift_simplex
    ⟨fun s => σ s i, (continuous_apply i).comp σ.continuous⟩ (stdSimplex.vertex 0) ha
  exact ⟨x, hx⟩

/-- Two continuous real functions on a simplex with the same classes modulo one have the same
increments. -/
theorem lift_sub_eq {x y : C(stdSimplex ℝ (Fin (n + 1)), ℝ)}
    (h : ∀ s, (x s : UnitAddCircle) = y s) (s t : stdSimplex ℝ (Fin (n + 1))) :
    x s - x t = y s - y t := by
  have hc : ∀ s, ∃ k : ℤ, x s - y s = k := fun s => by
    have h0 : ((x s - y s : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h s, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  choose k hk using hc
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, s.2⟩
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have e : ((↑) : ℤ → ℝ) ∘ k = fun s => x s - y s := funext fun s => (hk s).symm
    rw [e]
    exact x.continuous.sub y.continuous
  have h1 := hk s
  rw [PreconnectedSpace.constant inferInstance hkc (y := t), ← hk t] at h1
  linarith

end Published2.FlatTorus
