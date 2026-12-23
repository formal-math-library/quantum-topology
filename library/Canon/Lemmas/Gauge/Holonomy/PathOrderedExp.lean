/-
Uniqueness of path ordered exponentials, and loops run backwards.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Manifold.ConnectionHolonomy

/-!
# Path ordered exponentials

The holonomy along a path is the value of a solution of `k' = k A`.  In a normed algebra two
solutions of `k' = k c` with the same initial value agree when `c` is bounded.  A holonomy
representation takes the class of a smooth loop to the inverse of the holonomy along the loop.

## Main statements

* `Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right`: uniqueness for `k' = k c`.
* `Gauge.Connection.HasHolonomyAlong.unique`: the holonomy along a path is unique.
* `Gauge.contMDiffOn_symm_extend`: a smooth path run backwards is smooth.
* `Gauge.Connection.HasHolonomy.coe_mul`: `ρ C` is inverse to the holonomy along `C`.
-/

open scoped Manifold ContDiff

open Set

namespace Manifold

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- In a normed algebra, two solutions of `h' = h * c` on `[a, b]` with the same value at `a`
agree on `[a, b]`, when the coefficient `c` is bounded on `[a, b]`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_mul_right {c g h : ℝ → A} {a b K : ℝ}
    (hc : ∀ t ∈ Icc a b, ‖c t‖ ≤ K)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g t * c t) (Icc a b) t)
    (hh : ∀ t ∈ Icc a b, HasDerivWithinAt h (h t * c t) (Icc a b) t) (hgh : g a = h a) :
    EqOn g h (Icc a b) := by
  have key : ∀ t ∈ Icc a b, (g - h) t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (f' := fun t => (g t - h t) * c t) ?_ ?_ ?_ ?_
    · exact fun t ht => ((hg t ht).sub (hh t ht)).continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
      exact (((hg t ht').sub (hh t ht')).congr_deriv (sub_mul _ _ _).symm).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)
    · simp [hgh]
    · intro t ht
      rw [mul_comm K]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hc t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
  exact fun t ht => sub_eq_zero.1 (key t ht)

end Manifold

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {A : Connection I M G}

/-- The holonomy along a path is determined by the connection and the path. -/
theorem Connection.HasHolonomyAlong.unique {Γ : ℝ → M} {g g' : 𝔸}
    (h : A.HasHolonomyAlong Γ g) (h' : A.HasHolonomyAlong Γ g') : g = g' := by
  obtain ⟨-, k, hk0, hkd, -, rfl⟩ := h
  obtain ⟨-, k', -, -, hku', rfl⟩ := h'
  exact hku' k hk0 hkd (right_mem_Icc.2 zero_le_one)

omit [IsManifold I ∞ M] in
/-- A smooth path run backwards is smooth. -/
theorem contMDiffOn_symm_extend {x y : M} {γ : Path x y}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.symm.extend (Icc 0 1) := by
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  refine (hγ.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hm).congr fun t ht => ?_
  simp [γ.extend_symm]

/-- The value of a holonomy representation on the class of a smooth loop is the two-sided inverse
of the holonomy along the loop. -/
theorem Connection.HasHolonomy.coe_mul {x₀ : M} {ρ : FundamentalGroup M x₀ →* G}
    (h : A.HasHolonomy x₀ ρ) {γ : Path x₀ x₀}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) {g : 𝔸}
    (hg : A.HasHolonomyAlong γ.extend g) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : 𝔸) * g = 1 ∧
      g * (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : 𝔸) = 1 := by
  have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := rfl
  rw [hg.unique (h γ hγ), e]
  constructor
  · rw [← Submonoid.coe_mul, ← map_mul, mul_inv_cancel, map_one, Submonoid.coe_one]
  · rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, Submonoid.coe_one]

end Gauge
