/-
The stable and unstable manifolds of linear vector fields.
-/
import Canon.Lemmas.Links2.Morse.EuclideanCurve
import Canon.Published2.Morse.StableManifold
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Stable manifolds of linear fields

A zero of a vector field lies in its stable and in its unstable manifold, and changing the sign of
the field exchanges the two. For a linear field on Euclidean space that has a non-zero rate in the
direction of each coordinate, they are the subspaces of the contracting and of the expanding
directions.
-/

open Filter Set
open scoped Manifold Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : ∀ x : M, TangentSpace I x}

/-- A zero lies in its stable manifold. -/
theorem self_mem_stableManifold {p : M} (hp : X p = 0) : p ∈ stableManifold X p :=
  ⟨fun _ => p, rfl, (isMIntegralCurve_const hp).isMIntegralCurveOn _, tendsto_const_nhds⟩

/-- A zero lies in its unstable manifold. -/
theorem self_mem_unstableManifold {p : M} (hp : X p = 0) : p ∈ unstableManifold X p :=
  ⟨fun _ => p, rfl, (isMIntegralCurve_const hp).isMIntegralCurveOn _, tendsto_const_nhds⟩

/-- Changing the sign of the field turns the unstable manifold into the stable one. -/
theorem stableManifold_neg (p : M) : stableManifold (-X) p = unstableManifold X p := by
  ext x
  constructor
  · rintro ⟨γ, h0, hγ, hp⟩
    refine ⟨γ ∘ (· * (-1)), by simpa using h0, ?_, hp.comp ?_⟩
    · have h := hγ.comp_mul (-1)
      rw [neg_smul, one_smul, neg_neg] at h
      exact h.mono fun t ht => by simpa using ht
    · simpa using tendsto_neg_atBot_atTop
  · rintro ⟨γ, h0, hγ, hp⟩
    refine ⟨γ ∘ (· * (-1)), by simpa using h0, ?_, hp.comp ?_⟩
    · have h := hγ.comp_mul (-1)
      rw [neg_smul, one_smul] at h
      exact h.mono fun t ht => by simpa using ht
    · simpa using tendsto_neg_atTop_atBot

/-- For a linear field with the non-zero rate `ε i` in the direction of the `i`-th coordinate, the
stable manifold of the origin is the subspace of the contracting directions. -/
theorem stableManifold_linear {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    stableManifold (I := 𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 fun i => ε i * v i : EuclideanSpace ℝ (Fin n))) 0 =
      {v | ∀ i, 0 < ε i → v i = 0} := by
  ext v
  constructor
  · rintro ⟨γ, rfl, hγ, h⟩ i hi
    have h₁ : ∀ t ∈ Ici (0 : ℝ), γ t i = Real.exp (ε i * t) * γ 0 i := fun t ht =>
      eq_exp_mul_of_hasDerivWithinAt
        (fun s hs => isMIntegralCurveOn_euclidean_iff.1 hγ s hs i) ht
    have h₂ : Tendsto (fun t => γ t i) atTop (𝓝 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto 0).comp h
    have h₃ : Tendsto (fun t => Real.exp (-(ε i * t)) * γ t i) atTop (𝓝 (0 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hi)).mul h₂
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ((zero_mul (0 : ℝ)) ▸ h₃)
    exact (eventually_ge_atTop 0).mono fun t ht => by
      beta_reduce
      rw [h₁ t ht, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro hv
    refine ⟨fun t => WithLp.toLp 2 fun i => Real.exp (ε i * t) * v i, ?_, ?_, ?_⟩
    · ext i
      simp
    · refine isMIntegralCurveOn_euclidean_iff.2 fun t _ i => ?_
      have h₁ := ((hasDerivAt_id t).const_mul (ε i)).exp.hasDerivWithinAt (s := Ici 0)
      refine (h₁.mul_const (v i)).congr_deriv ?_
      simp only [id, mul_one]
      ring
    · refine ((PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).tendsto 0).comp
        (tendsto_pi_nhds.2 fun i => ?_)
      rcases (hε i).lt_or_gt with hi | hi
      · have := (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg hi)).mul_const (v i)
        rwa [zero_mul] at this
      · simp [hv i hi]

/-- For a linear field with the non-zero rate `ε i` in the direction of the `i`-th coordinate, the
unstable manifold of the origin is the subspace of the expanding directions. -/
theorem unstableManifold_linear {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    unstableManifold (I := 𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 fun i => ε i * v i : EuclideanSpace ℝ (Fin n))) 0 =
      {v | ∀ i, ε i < 0 → v i = 0} := by
  have h := stableManifold_linear fun i => neg_ne_zero.2 (hε i)
  refine (stableManifold_neg _).symm.trans ((congrArg (stableManifold (I := 𝓡 n) · 0)
    (funext fun v => ?_)).trans (h.trans (by simp only [Left.neg_pos_iff])))
  exact PiLp.ext fun i => (neg_mul _ _).symm

end Published2.Morse
