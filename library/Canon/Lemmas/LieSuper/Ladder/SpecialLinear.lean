import Canon.Lemmas.LieSuper.Ladder.SpecialLinearForm
import Canon.Lemmas.LieSuper.Ladder.SpecialLinearKilling

/-!
# The Vogel parameters of the special linear Lie superalgebras

A simple Lie superalgebra `sl(m|n)` with `m ≠ n`, or `psl(n|n)`, metrized by a form `B`, has the
Vogel parameters `(-2 s, 2 s, (m - n) s)` for a scalar `s`: its Killing form is `2 (m - n) s B`
and its rung operator `H` satisfies `(H - 2 s) (H + 2 s) (H + (m - n) s) = 0` on the symmetric
tensors up to the Casimir tensor. Here `s` is the ratio of the supertrace form `str (x y)` of the
matrices to the form `B`.

## Main results

* `LieSuperalgebraB.hasVogelParameters_of_kerStr`: the parameters of a quotient of the matrices
  of supertrace zero.
* `LieSuperalgebraB.IsSl.exists_hasVogelParameters`: the parameters of `sl(m|n)`.
* `LieSuperalgebraB.IsPsl.exists_hasVogelParameters`: the parameters of `psl(n|n)`.
-/

noncomputable section

open LieSuper Matrix TensorProduct LieSuper.GlTensor

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- A metrized quotient `g` of the matrices of supertrace zero, by a map `φ` that preserves the
degree and the bracket, pulls `s B` back to the supertrace form and kills `1 - δ θ` for an even
matrix `θ` of supertrace one, has the Vogel parameters `-2 s`, `2 s` and `δ s`, where `δ` is the
superdimension. -/
theorem hasVogelParameters_of_kerStr {I : Type*} [Fintype I] [DecidableEq I] {p : I → ZMod 2}
    {φ : kerStr K p →ₗ[K] L} {θ : Matrix I I K} {hθ : Matrix.supertrace p θ = 1} {s : K}
    (h : g.IsMetrized B) (hφ : Function.Surjective φ)
    (hpart : ∀ (i : ZMod 2) (x : kerStr K p), (x : Matrix I I K) ∈ parityPart p i → φ x ∈ g.part i)
    (hbr : ∀ x y z : kerStr K p, (z : Matrix I I K) =
      superCommutator (parityPart p) (x : Matrix I I K) (y : Matrix I I K) →
      φ z = g.bracket (φ x) (φ y))
    (hθ0 : θ ∈ parityPart p 0) (hζ : φ (toKer p θ hθ 1) = 0)
    (hB : ∀ x y : kerStr K p,
      Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K)) = s * B (φ x) (φ y)) :
    g.HasVogelParameters B (-2 * s) (2 * s) (Matrix.supertrace p (1 : Matrix I I K) * s) := by
  have : FiniteDimensional K L := Module.Finite.of_surjective φ hφ
  obtain ⟨n, ⟨w⟩⟩ := nonempty_homogeneousBasis g
  refine HasVogelParameters.of_hasRungCubic h (fun X Y => ?_) w
    (hasRungCubic_of_kerStr h w hφ hpart hbr hθ0 hζ hB)
  rw [supertrace_bracket_comp_bracket_of_kerStr h hφ hpart hbr hθ0 hζ hB]
  ring

/-- The superdimension of the super vector space with `m` even and `n` odd basis vectors. -/
theorem supertrace_blockParity_one_eq (m n : ℕ) :
    Matrix.supertrace (R := K) (blockParity (Fin m) (Fin n)) 1 = (m : K) - n := by
  rw [Matrix.supertrace_apply, Fintype.sum_sum_type]
  simp [blockParity, ZMod.val_one, sub_eq_add_neg]

/-- A simple Lie superalgebra `sl(m|n)` with `m ≠ n`, metrized by a form `B`, has the Vogel
parameters `(-2 s, 2 s, (m - n) s)` for a scalar `s`. -/
theorem IsSl.exists_hasVogelParameters [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    {m n : ℕ} (hg : g.IsSl m n) (hmn : m ≠ n) (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ s : K, g.HasVogelParameters B (-2 * s) (2 * s) (((m : K) - n) * s) := by
  obtain ⟨-, -, φ, hφ, hker, hpart, hbr⟩ := hg
  have hδ := supertrace_blockParity_one_eq (K := K) m n
  have hδ0 : (m : K) - n ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
  obtain ⟨s, hB⟩ := exists_supertrace_mul_eq_mul_form (φ := φ) hφ (fun x hx y => by
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot K).1 ((hker x).1 hx))
    rw [hx0, Submodule.coe_zero, zero_mul, map_zero]) hpart hbr hs h
  have hθ : Matrix.supertrace (blockParity (Fin m) (Fin n))
      (((m : K) - n)⁻¹ • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K)) = 1 := by
    rw [map_smul, hδ, smul_eq_mul, inv_mul_cancel₀ hδ0]
  have hζ : φ (toKer _ _ hθ 1) = 0 := by
    have h0 : toKer (blockParity (Fin m) (Fin n)) _ hθ 1 = 0 := Subtype.ext (by
      rw [coe_toKer, hδ, smul_smul, mul_inv_cancel₀ hδ0, one_smul, sub_self]
      rfl)
    rw [h0, map_zero]
  refine ⟨s, ?_⟩
  have hv := hasVogelParameters_of_kerStr h hφ hpart hbr
    (Submodule.smul_mem _ _ (one_mem_parityPart _)) hζ hB
  rwa [hδ] at hv

/-- A simple Lie superalgebra `psl(n|n)`, metrized by a form `B`, has the Vogel parameters
`(-2 s, 2 s, 0)` for a scalar `s`. -/
theorem IsPsl.exists_hasVogelParameters [IsAlgClosed K] [CharZero K] [FiniteDimensional K L]
    {n : ℕ} (hg : g.IsPsl n) (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ s : K, g.HasVogelParameters B (-2 * s) (2 * s) 0 := by
  obtain ⟨-, -, φ, hφ, hker, hpart, hbr⟩ := hg
  have hδ : Matrix.supertrace (R := K) (blockParity (Fin n) (Fin n)) 1 = 0 := by
    rw [supertrace_blockParity_one_eq, sub_self]
  have hn : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    subst hn'
    obtain ⟨⟨x, y, hxy⟩, -⟩ := hs
    obtain ⟨x', rfl⟩ := hφ x
    have hx' : x' = 0 := Subtype.ext (Subsingleton.elim _ _)
    exact hxy (by rw [hx', map_zero, map_zero, LinearMap.zero_apply])
  obtain ⟨s, hB⟩ := exists_supertrace_mul_eq_mul_form (φ := φ) hφ (fun x hx y => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hker x).1 hx)
    rw [← hc, Matrix.smul_mul, Matrix.one_mul, map_smul, LinearMap.mem_ker.1 y.2, smul_zero])
    hpart hbr hs h
  have hθ : Matrix.supertrace (blockParity (Fin n) (Fin n))
      (single (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩) (1 : K)) = 1 := by
    rw [supertrace_single, if_pos rfl]
    simp [blockParity]
  have hθ0 : single (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩) (1 : K) ∈
      parityPart (blockParity (Fin n) (Fin n)) 0 := by
    intro i j hij
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hij (by simp [blockParity])
  have hζ : φ (toKer _ _ hθ 1) = 0 := by
    refine (hker _).2 ?_
    rw [coe_toKer, hδ, zero_smul, sub_zero]
    exact Submodule.mem_span_singleton_self _
  refine ⟨s, ?_⟩
  have hv := hasVogelParameters_of_kerStr h hφ hpart hbr hθ0 hζ hB
  rwa [hδ, zero_mul] at hv

end LieSuperalgebraB
