/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Bundles of matrix algebras: the special unitary group and roots of unity

For a twisting with a Hilbert space of finite dimension `n`, a bundle of algebras of `n × n`
matrices, the unitary operators of determinant one already permute each fibre of the bundle of
frames transitively, and those among them that fix a frame are the `n`-th roots of unity: the
group of the bundle of frames is the special unitary group modulo the roots of unity, by the
comparison of the extension of the projective group by the scalars with its extension by the
roots of unity.  Over a fixed point of the base, the group then moves a frame through unitary
operators of determinant one that multiply up to `n`-th roots of unity.
-/

namespace KTheory

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

omit [Nontrivial H] in
/-- The determinant of a unitary operator of a Hilbert space of finite dimension has absolute
value one. -/
theorem norm_det_unitary [FiniteDimensional ℂ H] (u : unitary (H →L[ℂ] H)) :
    ‖LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H)‖ = 1 := by
  rw [← LinearMap.normDet_eq_norm_det]
  exact (Unitary.linearIsometryEquiv u).toLinearIsometry.normDet_eq_one

/-- For a Hilbert space of finite dimension, two frames over the same point differ by a unitary
operator of determinant one. -/
theorem exists_det_eq_one_act_eq [FiniteDimensional ℂ H] (p q : P)
    (h : τ.proj p = τ.proj q) :
    ∃ u : unitary (H →L[ℂ] H),
      LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 ∧ τ.act p u = q := by
  obtain ⟨u, hu⟩ := τ.exists_act_eq p q h
  have hn : 0 < Module.finrank ℂ H := Module.finrank_pos
  have hd : ‖LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H)‖ = 1 := norm_det_unitary u
  have hd0 : LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H))⁻¹ hn
  have hz1 : ‖z‖ = 1 := by
    have h2 : ‖z‖ ^ Module.finrank ℂ H = 1 := by
      rw [← norm_pow, hz, norm_inv, hd, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').1 h2
  have hzz : star z * z = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hz1]
    norm_num
  have hmem : z • (1 : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, one_mul,
      hzz, mul_comm z, hzz, one_smul]
    exact ⟨rfl, rfl⟩
  have hfix : τ.act q ⟨z • (1 : H →L[ℂ] H), hmem⟩ = q := (τ.act_eq_self_iff q _).2 ⟨z, rfl⟩
  refine ⟨u * ⟨z • (1 : H →L[ℂ] H), hmem⟩, ?_, ?_⟩
  · have hc : (((u * ⟨z • (1 : H →L[ℂ] H), hmem⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) :
        H →ₗ[ℂ] H) = z • ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      ext x
      change (u : H →L[ℂ] H) (z • x) = z • (u : H →L[ℂ] H) x
      exact map_smul _ z x
    rw [hc, LinearMap.det_smul, hz, inv_mul_cancel₀ hd0]
  · rw [← τ.act_mul, hu, hfix]

/-- For a Hilbert space of finite dimension `n`, the unitary operators of determinant one that
fix a frame are the `n`-th roots of unity. -/
theorem act_eq_self_and_det_eq_one_iff [FiniteDimensional ℂ H] (p : P)
    (u : unitary (H →L[ℂ] H)) :
    (τ.act p u = p ∧ LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1) ↔
      ∃ z : ℂ, z ^ Module.finrank ℂ H = 1 ∧ (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  have hdet : ∀ z : ℂ, (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) →
      LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = z ^ Module.finrank ℂ H := fun z hz => by
    have hc : ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = z • (LinearMap.id : H →ₗ[ℂ] H) := by
      rw [hz]
      rfl
    rw [hc, LinearMap.det_smul, LinearMap.det_id, mul_one]
  constructor
  · rintro ⟨h, hd⟩
    obtain ⟨z, hz⟩ := (τ.act_eq_self_iff p u).1 h
    exact ⟨z, by rw [← hdet z hz, hd], hz⟩
  · rintro ⟨z, hz, hu⟩
    exact ⟨(τ.act_eq_self_iff p u).2 ⟨z, hu⟩, by rw [hdet z hu, hz]⟩

/-- For a Hilbert space of finite dimension `n` and a frame `p` over a fixed point of the base,
the group moves `p` through unitary operators `s g` of determinant one, and these multiply up
to `n`-th roots of unity: `s (g h) = ζ (s g) (s h)` with `ζ^n = 1`. -/
theorem exists_det_eq_one_smul_eq_act [FiniteDimensional ℂ H] (p : P)
    (hp : ∀ g : G, g • τ.proj p = τ.proj p) :
    ∃ s : G → unitary (H →L[ℂ] H),
      (∀ g, LinearMap.det ((s g : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 ∧ g • p = τ.act p (s g)) ∧
      ∀ g h, ∃ ζ : ℂ, ζ ^ Module.finrank ℂ H = 1 ∧
        (s (g * h) : H →L[ℂ] H) = ζ • ((s g : H →L[ℂ] H) * (s h : H →L[ℂ] H)) := by
  have hex : ∀ g : G, ∃ u : unitary (H →L[ℂ] H),
      LinearMap.det ((u : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 ∧ τ.act p u = g • p := fun g =>
    τ.exists_det_eq_one_act_eq p (g • p) (by rw [τ.proj_smul, hp])
  choose s hs using hex
  refine ⟨s, fun g => ⟨(hs g).1, (hs g).2.symm⟩, fun g h => ?_⟩
  have h1 : τ.act p (s (g * h)) = τ.act p (s g * s h) := by
    rw [(hs (g * h)).2, mul_smul, ← (hs h).2, τ.smul_act, ← (hs g).2, τ.act_mul]
  obtain ⟨ζ, hζ⟩ := (τ.act_eq_act_iff p _ _).1 h1
  refine ⟨ζ, ?_, by rw [hζ, Submonoid.coe_mul]⟩
  have hc : (((s (g * h) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      ζ • (((s g : H →L[ℂ] H) : H →ₗ[ℂ] H) * ((s h : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    rw [hζ, Submonoid.coe_mul]
    rfl
  have hd := (hs (g * h)).1
  rw [hc, LinearMap.det_smul, map_mul, (hs g).1, (hs h).1, mul_one, mul_one] at hd
  exact hd

/-- A bundle of algebras with fibres isomorphic to `ℂ` is the product bundle: for a Hilbert
space of dimension one, the projection of the bundle of frames is a bijection onto the base. -/
theorem bijective_proj_of_finrank_eq_one (h : Module.finrank ℂ H = 1) :
    Function.Bijective τ.proj := by
  refine ⟨fun p q hpq => ?_, τ.surjective_proj⟩
  obtain ⟨u, rfl⟩ := τ.exists_act_eq p q hpq
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hv ((u : H →L[ℂ] H) v)
  refine ((τ.act_eq_self_iff p u).2 ⟨c, ContinuousLinearMap.ext fun w => ?_⟩).symm
  obtain ⟨d, rfl⟩ := hv w
  change (u : H →L[ℂ] H) (d • v) = c • d • v
  rw [map_smul, ← hc, smul_comm]

end CompactOperatorBundle

end KTheory
