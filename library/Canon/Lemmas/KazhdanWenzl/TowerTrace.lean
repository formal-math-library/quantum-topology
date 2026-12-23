import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.KazhdanWenzl.TowerHecke
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# The trace of a tower and the kernels of its Hecke homomorphisms

Let `T` be a tower of algebras `A 0 → A 1 → ⋯` in the sense of `KazhdanWenzl.Tower`, with its
partial traces `T.E k : A (k + 1) → A k`, and `q` a scalar with `τ (1 + q) ^ 2 = q`.

* `KazhdanWenzl.Tower.trace`: the iterated partial trace `A m → A 0`.
* `KazhdanWenzl.Tower.heckeTrace`: for a linear form `ε` on `A 0`, the linear form
  `x ↦ d⁻ᵐ ε (trace (φ x))` on the Hecke algebra on `m` strands, `φ` the Hecke homomorphism of
  the tower. It takes the value `1` at `1`, is compatible with the inclusions of the Hecke
  algebras and satisfies the Markov property with the scalar `q - (1 + q) η / d`
  (`heckeTrace_one`, `heckeTrace_incl`, `heckeTrace_mid`).
* `KazhdanWenzl.Tower.heckeTrace_eq`: two towers with the same ratio `η / d` have the same such
  linear forms, by the uniqueness of the Ocneanu trace.
* `KazhdanWenzl.Tower.exists_trace_ne_zero`: if no partial trace `T.E k` kills a nonzero right
  ideal, neither does the iterated partial trace.
* `KazhdanWenzl.Tower.heckeHom_surjective_and_eq_zero_iff`: let `T`, `T'` be two towers with the
  same ratio `η / d`, whose levels `m` have the same finite dimension. If the Hecke
  homomorphism of `T'` is onto the level `m` and the trace of `T'` kills no nonzero right ideal
  of that level, then the Hecke homomorphism of `T` is onto as well and the two homomorphisms
  have the same kernel.
-/

namespace KazhdanWenzl

universe u v v'

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]

/-- The iterated partial trace of a tower, from the level `m` to the level `0`. -/
noncomputable def Tower.trace (T : Tower F A) : ∀ m, A m →ₗ[F] A 0
  | 0 => LinearMap.id
  | m + 1 => (T.trace m).comp (T.E m)

namespace Tower

/-- The iterated partial trace of the level `0` is the identity. -/
@[simp]
theorem trace_zero (T : Tower F A) (x : A 0) : T.trace 0 x = x :=
  rfl

/-- The iterated partial trace of the level `m + 1` is that of the level `m` after the partial
trace. -/
theorem trace_succ (T : Tower F A) (m : ℕ) (x : A (m + 1)) :
    T.trace (m + 1) x = T.trace m (T.E m x) :=
  rfl

/-- The iterated partial trace of an element of the lower level is `d` times its iterated
partial trace. -/
theorem trace_ι (T : Tower F A) (m : ℕ) (x : A m) :
    T.trace (m + 1) (T.ι m x) = T.d • T.trace m x := by
  rw [trace_succ, T.E_ι, map_smul]

/-- The iterated partial trace of `1` in the level `m` is `d ^ m`. -/
theorem trace_one (T : Tower F A) (m : ℕ) : T.trace m 1 = T.d ^ m • (1 : A 0) := by
  induction m with
  | zero => rw [trace_zero, pow_zero, one_smul]
  | succ m ih =>
    rw [← map_one (T.ι m), trace_ι, ih, smul_smul, pow_succ']

/-- The iterated partial trace of `x e y`, for `x`, `y` from the level below the idempotent
`e`, is `η` times the iterated partial trace of `x y`. -/
theorem trace_mid (T : Tower F A) (m : ℕ) (x y : A (m + 1)) :
    T.trace (m + 1 + 1) (T.ι (m + 1) x * T.e m * T.ι (m + 1) y) =
      T.η • T.trace (m + 1) (x * y) := by
  rw [trace_succ, T.E_mul, T.E_e, mul_smul_comm, mul_one, smul_mul_assoc, map_smul]

/-- If no partial trace of a tower kills a nonzero right ideal, and a linear form on the level
`0` kills no nonzero right ideal, then the linear form after the iterated partial trace kills
no nonzero right ideal of any level. -/
theorem exists_trace_ne_zero (T : Tower F A) (ε : A 0 →ₗ[F] F)
    (hε : ∀ a : A 0, a ≠ 0 → ∃ w : A 0, ε (a * w) ≠ 0)
    (hE : ∀ (m : ℕ) (a : A (m + 1)), a ≠ 0 → ∃ w : A (m + 1), T.E m (a * w) ≠ 0) :
    ∀ (m : ℕ) (a : A m), a ≠ 0 → ∃ w : A m, ε (T.trace m (a * w)) ≠ 0 := by
  intro m
  induction m with
  | zero => exact hε
  | succ m ih =>
    intro a ha
    obtain ⟨w, hw⟩ := hE m a ha
    obtain ⟨w', hw'⟩ := ih _ hw
    refine ⟨w * T.ι m w', ?_⟩
    have h := T.E_mul m 1 w' (a * w)
    rw [map_one, one_mul, one_mul] at h
    rwa [trace_succ, ← mul_assoc, h]

/-- The normalised trace of the Hecke algebras given by a tower and a linear form `ε` on its
level `0`: an element `x` of the Hecke algebra on `m` strands goes to `d⁻ᵐ ε (trace (φ x))`,
where `φ` is the Hecke homomorphism of the tower. -/
noncomputable def heckeTrace (T : Tower F A) (ε : A 0 →ₗ[F] F) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) : HeckeAlgebraB F (q - 1) q m →ₗ[F] F :=
  (T.d⁻¹ ^ m) • ε.comp ((T.trace m).comp (T.heckeHom q hq m).toLinearMap)

/-- The normalised trace, written out. -/
theorem heckeTrace_apply (T : Tower F A) (ε : A 0 →ₗ[F] F) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) (x : HeckeAlgebraB F (q - 1) q m) :
    T.heckeTrace ε q hq m x = T.d⁻¹ ^ m * ε (T.trace m (T.heckeHom q hq m x)) :=
  rfl

/-- The normalised trace of `1` is `1`. -/
theorem heckeTrace_one (T : Tower F A) (ε : A 0 →ₗ[F] F) (hε : ε 1 = 1) (hd : T.d ≠ 0) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) : T.heckeTrace ε q hq m 1 = 1 := by
  rw [heckeTrace_apply, map_one, trace_one, map_smul, hε, smul_eq_mul, mul_one, ← mul_pow,
    inv_mul_cancel₀ hd, one_pow]

/-- The normalised traces are compatible with the inclusions of the Hecke algebras. -/
theorem heckeTrace_incl (T : Tower F A) (ε : A 0 →ₗ[F] F) (hd : T.d ≠ 0) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) (x : HeckeAlgebraB F (q - 1) q m) :
    T.heckeTrace ε q hq (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x) =
      T.heckeTrace ε q hq m x := by
  rw [heckeTrace_apply, heckeTrace_apply, heckeHom_incl, trace_ι, map_smul, smul_eq_mul,
    pow_succ, mul_assoc, inv_mul_cancel_left₀ hd]

/-- The Markov property of the normalised traces: inserting the last generator between two
elements of the previous Hecke algebra multiplies the trace by `q - (1 + q) η / d`. -/
theorem heckeTrace_mid (T : Tower F A) (ε : A 0 →ₗ[F] F) (hd : T.d ≠ 0) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) (x y : HeckeAlgebraB F (q - 1) q (m + 1)) :
    T.heckeTrace ε q hq (m + 2)
        (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ (m + 1)) x *
          HeckeAlgebraB.T (q - 1) q (n := m + 2) (Fin.last m) *
          HeckeAlgebraB.incl (q - 1) q (Nat.le_succ (m + 1)) y) =
      (q - (1 + q) * (T.η / T.d)) * T.heckeTrace ε q hq (m + 1) (x * y) := by
  have hT : T.heckeHom q hq (m + 2) (HeckeAlgebraB.T (q - 1) q (n := m + 2) (Fin.last m)) =
      q • (1 : A (m + 1 + 1)) - (1 + q) • T.e m := by
    rw [heckeHom_T]
    congr 2
    exact T.ePos_last m
  have e1 : T.heckeHom q hq (m + 2)
      (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ (m + 1)) x *
        HeckeAlgebraB.T (q - 1) q (n := m + 2) (Fin.last m) *
        HeckeAlgebraB.incl (q - 1) q (Nat.le_succ (m + 1)) y) =
      q • T.ι (m + 1) (T.heckeHom q hq (m + 1) (x * y)) -
        (1 + q) • (T.ι (m + 1) (T.heckeHom q hq (m + 1) x) * T.e m *
          T.ι (m + 1) (T.heckeHom q hq (m + 1) y)) := by
    rw [map_mul, map_mul, heckeHom_incl, heckeHom_incl, hT, map_mul (T.heckeHom q hq (m + 1)),
      map_mul (T.ι (m + 1)), mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc]
  have e2 : T.trace (m + 2) (T.heckeHom q hq (m + 2)
      (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ (m + 1)) x *
        HeckeAlgebraB.T (q - 1) q (n := m + 2) (Fin.last m) *
        HeckeAlgebraB.incl (q - 1) q (Nat.le_succ (m + 1)) y)) =
      (q * T.d - (1 + q) * T.η) • T.trace (m + 1) (T.heckeHom q hq (m + 1) (x * y)) := by
    rw [e1, map_sub, map_smul, map_smul, trace_ι, trace_mid,
      ← map_mul (T.heckeHom q hq (m + 1)), smul_smul, smul_smul, ← sub_smul]
  rw [heckeTrace_apply, heckeTrace_apply, e2, map_smul, smul_eq_mul, pow_succ]
  field_simp

/-- **Two towers with the same ratio `η / d` have the same normalised traces** on the Hecke
algebras, by the uniqueness of the Ocneanu trace. -/
theorem heckeTrace_eq {A' : ℕ → Type v'} [∀ k, Ring (A' k)] [∀ k, Algebra F (A' k)]
    (T : Tower F A) (T' : Tower F A') (ε : A 0 →ₗ[F] F) (ε' : A' 0 →ₗ[F] F) (hε : ε 1 = 1)
    (hε' : ε' 1 = 1) (hd : T.d ≠ 0) (hd' : T'.d ≠ 0) (hη : T.η * T'.d = T'.η * T.d) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) (hq' : T'.τ * (1 + q) ^ 2 = q) :
    T.heckeTrace ε q hq = T'.heckeTrace ε' q hq' := by
  have hz : T.η / T.d = T'.η / T'.d := by
    rw [div_eq_div_iff hd hd', hη]
  refine HeckeAlgebraB.ocneanu_family_unique (q - 1) q (q - (1 + q) * (T.η / T.d)) _ _
    (T.heckeTrace_one ε hε hd q hq) (T'.heckeTrace_one ε' hε' hd' q hq')
    (T.heckeTrace_incl ε hd q hq) (T'.heckeTrace_incl ε' hd' q hq')
    (T.heckeTrace_mid ε hd q hq) fun m x y => ?_
  rw [hz]
  exact T'.heckeTrace_mid ε' hd' q hq' m x y

/-- **Comparison of the Hecke homomorphisms of two towers.** Let `T` and `T'` be towers with
the same ratio `η / d` and `q` a scalar with `τ (1 + q) ^ 2 = q` for both. Suppose that the
level `m` of `T` has at most the finite dimension of the level `m` of `T'`, that the Hecke
homomorphism of `T'` is onto its level `m`, and that the trace of `T'` kills no nonzero right
ideal of that level. Then the Hecke homomorphism of `T` is onto its level `m`, and the two
Hecke homomorphisms have the same kernel. -/
theorem heckeHom_surjective_and_eq_zero_iff {A' : ℕ → Type v'} [∀ k, Ring (A' k)]
    [∀ k, Algebra F (A' k)] (T : Tower F A) (T' : Tower F A') (ε : A 0 →ₗ[F] F)
    (ε' : A' 0 →ₗ[F] F) (hε : ε 1 = 1) (hε' : ε' 1 = 1) (hd : T.d ≠ 0) (hd' : T'.d ≠ 0)
    (hη : T.η * T'.d = T'.η * T.d) (q : F) (hq : T.τ * (1 + q) ^ 2 = q)
    (hq' : T'.τ * (1 + q) ^ 2 = q) (m : ℕ) [Module.Finite F (A m)] [Module.Finite F (A' m)]
    (hrank : Module.finrank F (A m) ≤ Module.finrank F (A' m))
    (hnd : ∀ a : A' m, a ≠ 0 → ∃ w : A' m, ε' (T'.trace m (a * w)) ≠ 0)
    (hsurj : Function.Surjective (T'.heckeHom q hq' m)) :
    Function.Surjective (T.heckeHom q hq m) ∧
      ∀ x, T.heckeHom q hq m x = 0 ↔ T'.heckeHom q hq' m x = 0 := by
  have := HeckeAlgebraB.finite F (q - 1) q m
  set φ := (T.heckeHom q hq m).toLinearMap with hφ
  set φ' := (T'.heckeHom q hq' m).toLinearMap with hφ'
  have htr := T.heckeTrace_eq T' ε ε' hε hε' hd hd' hη q hq hq'
  -- the kernel of the first homomorphism lies in the kernel of the second
  have hle : LinearMap.ker φ ≤ LinearMap.ker φ' := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    by_contra hne
    obtain ⟨w, hw⟩ := hnd _ hne
    obtain ⟨y, rfl⟩ := hsurj w
    apply hw
    have h1 : T.heckeTrace ε q hq m (x * y) = 0 := by
      have hx' : T.heckeHom q hq m x = 0 := hx
      rw [heckeTrace_apply, map_mul, hx', zero_mul, map_zero, map_zero, mul_zero]
    rw [htr, heckeTrace_apply, map_mul] at h1
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact absurd h0 (pow_ne_zero _ (inv_ne_zero hd'))
    · exact h0
  -- the dimensions of the images
  have hr := φ.finrank_range_add_finrank_ker
  have hr' := φ'.finrank_range_add_finrank_ker
  have hk := Submodule.finrank_mono hle
  have hrange' : LinearMap.range φ' = ⊤ := LinearMap.range_eq_top.2 hsurj
  have htop' : Module.finrank F (LinearMap.range φ') = Module.finrank F (A' m) := by
    rw [hrange', finrank_top]
  have hrange_le := Submodule.finrank_le (LinearMap.range φ)
  have hrange : LinearMap.range φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  have hker : LinearMap.ker φ = LinearMap.ker φ' :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨LinearMap.range_eq_top.1 hrange, fun x => ?_⟩
  have h := congrArg (fun S : Submodule F (HeckeAlgebraB F (q - 1) q m) => x ∈ S) hker
  simp only [LinearMap.mem_ker, eq_iff_iff] at h
  exact h

end Tower

end KazhdanWenzl
