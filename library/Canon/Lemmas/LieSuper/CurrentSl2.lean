/-
The exterior current algebra of sl(2) acts as soon as a lowest weight element squares to zero.
-/
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Odd elements of weight `±2` beside an `sl₂` in a finite-dimensional algebra

Let `e, f, h` satisfy the relations of `sl₂` in a finite-dimensional associative algebra over a
field of characteristic zero.

* `CurrentSl2.eq_zero_of_weight_two`: an element of weight `2` that commutes with `f` vanishes.
* `CurrentSl2.commute_raising`: a linear map between finite-dimensional representations that
  commutes with `h` and `f` commutes with `e`.
* `CurrentSl2.lie_raising_three`: if `v` has weight `-2` and commutes with `f`, then the third
  bracket of `e` with `v` vanishes.
* `CurrentSl2.relations`: if moreover `v * v = 0` and `v` anticommutes with the element `v₂` of
  weight `2` obtained from it, then `v`, `v₀ = [e, v]` and `v₂` obey all the relations of the odd
  part of the exterior current algebra of `sl₂`.
* `CurrentSl2.intertwine_odd`: a linear map that commutes with `h`, `f` and `v` commutes with
  `e`, `v₀` and `v₂`.
-/

namespace CurrentSl2

open LieModule

variable {K : Type*} [Field K] [CharZero K]

section Algebra

attribute [local instance] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A] {e f h v v₀ v₂ : A}

omit [CharZero K] [FiniteDimensional K A] in
/-- The relations of `sl₂` with a nonzero Cartan element give a triple in the Lie ring of the
algebra. -/
theorem isSl2Triple (hh : h ≠ 0) (hef : e * f - f * e = h)
    (hhe : h * e - e * h = (2 : K) • e) (hhf : h * f - f * h = -((2 : K) • f)) :
    IsSl2Triple h e f where
  h_ne_zero := hh
  lie_e_f := by rw [Ring.lie_def, hef]
  lie_h_e_nsmul := by rw [Ring.lie_def, hhe, two_smul, two_nsmul]
  lie_h_f_nsmul := by rw [Ring.lie_def, hhf, two_smul, two_nsmul]

/-- An element of weight `2` that commutes with `f` vanishes. -/
theorem eq_zero_of_weight_two (hef : e * f - f * e = h)
    (hhe : h * e - e * h = (2 : K) • e) (hhf : h * f - f * h = -((2 : K) • f))
    {x : A} (hx : h * x - x * h = (2 : K) • x) (hfx : f * x = x * f) : x = 0 := by
  by_contra hne
  have hh : h ≠ 0 := by
    rintro rfl
    simp only [zero_mul, mul_zero, sub_zero] at hx
    exact hne ((smul_eq_zero.1 hx.symm).resolve_left two_ne_zero)
  have t := (isSl2Triple hh hef hhe hhf).symm
  have P : t.HasPrimitiveVectorWith x (-2 : K) :=
    { ne_zero := hne
      lie_h := by rw [neg_lie, Ring.lie_def, hx, neg_smul]
      lie_e := by rw [Ring.lie_def, hfx, sub_self] }
  obtain ⟨n, hn⟩ := P.exists_nat
  have hn' : ((n + 2 : ℕ) : K) = 0 := by rw [Nat.cast_add, ← hn]; norm_num
  exact absurd (Nat.cast_eq_zero.1 hn') (by omega)

/-- If `v` has weight `-2` and commutes with `f`, its third bracket with `e` vanishes. -/
theorem lie_raising_three (hef : e * f - f * e = h)
    (hhe : h * e - e * h = (2 : K) • e) (hhf : h * f - f * h = -((2 : K) • f))
    (hv : h * v - v * h = -((2 : K) • v)) (hfv : f * v = v * f) : ⁅e, ⁅e, ⁅e, v⁆⁆⁆ = 0 := by
  by_cases hne : v = 0
  · simp [hne]
  have hh : h ≠ 0 := by
    rintro rfl
    simp only [zero_mul, mul_zero, sub_zero] at hv
    exact hne ((smul_eq_zero.1 (neg_eq_zero.1 hv.symm)).resolve_left two_ne_zero)
  have t := (isSl2Triple hh hef hhe hhf).symm
  have P : t.HasPrimitiveVectorWith v (2 : K) :=
    { ne_zero := hne
      lie_h := by rw [neg_lie, Ring.lie_def, hv, neg_neg]
      lie_e := by rw [Ring.lie_def, hfv, sub_self] }
  have := P.pow_toEnd_f_eq_zero_of_eq_nat (n := 2) (by norm_num)
  simpa [pow_succ, toEnd_apply_apply] using this

omit [FiniteDimensional K A] in
/-- The bracket of a product of two elements. -/
theorem lie_mul (a x y : A) : ⁅a, x * y⁆ = ⁅a, x⁆ * y + x * ⁅a, y⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

/-- **The odd relations from the lowest weight.**  Let `v` have weight `-2`, commute with `f` and
square to zero, put `v₀ = [e, v]` and `[e, v₀] = -2 v₂`, and suppose that `v` anticommutes with
`v₂`.  Then `v₀` and `v₂` have the weights `0` and `2`, the brackets with `e` and `f` are those of
the adjoint representation, and the three elements anticommute and square to zero. -/
theorem relations (hef : e * f - f * e = h)
    (hhe : h * e - e * h = (2 : K) • e) (hhf : h * f - f * h = -((2 : K) • f))
    (hv : h * v - v * h = -((2 : K) • v)) (hfv : f * v = v * f)
    (h₀ : e * v - v * e = v₀) (h₂ : e * v₀ - v₀ * e = -((2 : K) • v₂)) (hvv : v * v = 0)
    (hx : v₂ * v + v * v₂ = 0) :
    h * v₀ - v₀ * h = 0 ∧ h * v₂ - v₂ * h = (2 : K) • v₂ ∧ f * v₀ - v₀ * f = (2 : K) • v ∧
      f * v₂ - v₂ * f = -v₀ ∧ e * v₂ - v₂ * e = 0 ∧ v₀ * v + v * v₀ = 0 ∧ v₀ * v₀ = 0 ∧ v₂ * v₀ + v₀ * v₂ = 0 ∧ v₂ * v₂ = 0 := by
  rw [← Ring.lie_def] at h₀ h₂
  simp only [← Ring.lie_def]
  have two : (2 : K) ≠ 0 := two_ne_zero
  have bhe : ⁅h, e⁆ = (2 : K) • e := by rw [Ring.lie_def, hhe]
  have bfe : ⁅f, e⁆ = -h := by rw [Ring.lie_def, ← hef, neg_sub]
  have bhv : ⁅h, v⁆ = -((2 : K) • v) := by rw [Ring.lie_def, hv]
  have bfv : ⁅f, v⁆ = 0 := by rw [Ring.lie_def, hfv, sub_self]
  have smul_inj : ∀ {x y : A}, (2 : K) • x = (2 : K) • y → x = y := fun {x y} hxy =>
    smul_right_injective A two hxy
  have h3 : ⁅e, v₂⁆ = 0 := by
    have h := lie_raising_three hef hhe hhf hv hfv
    rw [h₀, h₂, lie_neg, lie_smul, neg_eq_zero, smul_eq_zero] at h
    exact h.resolve_left two
  have hh0 : ⁅h, v₀⁆ = 0 := by
    rw [← h₀, leibniz_lie h e v, bhe, bhv, smul_lie, lie_neg, lie_smul, add_neg_cancel]
  have hf0 : ⁅f, v₀⁆ = (2 : K) • v := by
    rw [← h₀, leibniz_lie f e v, bfe, bfv, lie_zero, add_zero, neg_lie, bhv, neg_neg]
  have hh2 : ⁅h, v₂⁆ = (2 : K) • v₂ := by
    refine smul_inj (neg_injective ?_)
    rw [← lie_smul, ← lie_neg, ← h₂, leibniz_lie h e v₀, bhe, hh0, smul_lie, lie_zero, add_zero,
      h₂, smul_neg]
  have hf2 : ⁅f, v₂⁆ = -v₀ := by
    refine smul_inj (neg_injective ?_)
    rw [← lie_smul, ← lie_neg, ← h₂, leibniz_lie f e v₀, bfe, hf0, neg_lie, hh0, neg_zero, zero_add,
      lie_smul, h₀, smul_neg, neg_neg]
  -- the anticommutators, by bracketing with `e`
  have a1 : v₀ * v + v * v₀ = 0 := by
    have h := lie_mul e v v
    rw [hvv, lie_zero, h₀] at h
    exact h.symm
  have a2 : v₀ * v₀ = 0 := by
    have h := congrArg (fun z : A => ⁅e, z⁆) a1
    simp only [lie_zero, lie_add, lie_mul, h₀, h₂, neg_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm] at h
    have h' : (2 : K) • (v₀ * v₀) = (2 : K) • (v₂ * v + v * v₂) := by
      rw [two_smul K (v₀ * v₀), smul_add, ← sub_eq_zero, ← h]
      abel
    rw [hx] at h'
    exact smul_inj h'
  have a3 : v₂ * v₀ + v₀ * v₂ = 0 := by
    have h := congrArg (fun z : A => ⁅e, z⁆) a2
    simp only [lie_zero, lie_mul, h₂, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      ← neg_add, ← smul_add, neg_eq_zero, smul_eq_zero] at h
    exact h.resolve_left two
  have a4 : v₂ * v₂ = 0 := by
    have h := congrArg (fun z : A => ⁅e, z⁆) a3
    simp only [lie_zero, lie_add, lie_mul, h₂, h3, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      zero_mul, mul_zero, zero_add, add_zero] at h
    refine smul_inj (smul_inj ?_)
    rw [smul_zero, smul_zero, two_smul K ((2 : K) • (v₂ * v₂)), ← neg_eq_zero, neg_add]
    exact h
  exact ⟨hh0, hh2, hf0, hf2, h3, a1, a2, a3, a4⟩

end Algebra

section Intertwiner

variable {M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N]
  [Module K N] [FiniteDimensional K N]

/-- A linear map between finite-dimensional representations of `sl₂` that commutes with `h` and
`f` commutes with `e`. -/
theorem commute_raising {e f h : Module.End K M} {e' f' h' : Module.End K N}
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : K) • e)
    (hhf : h * f - f * h = -((2 : K) • f)) (hef' : e' * f' - f' * e' = h')
    (hhe' : h' * e' - e' * h' = (2 : K) • e') (hhf' : h' * f' - f' * h' = -((2 : K) • f'))
    (φ : M →ₗ[K] N) (hφh : φ ∘ₗ h = h' ∘ₗ φ) (hφf : φ ∘ₗ f = f' ∘ₗ φ) :
    φ ∘ₗ e = e' ∘ₗ φ := by
  set x : Module.End K (M × N) :=
    LinearMap.inr K M N ∘ₗ (φ ∘ₗ e - e' ∘ₗ φ) ∘ₗ LinearMap.fst K M N with hx
  have eφh : ∀ m, φ (h m) = h' (φ m) := fun m => LinearMap.congr_fun hφh m
  have eφf : ∀ m, φ (f m) = f' (φ m) := fun m => LinearMap.congr_fun hφf m
  have ehe : ∀ m, h (e m) = e (h m) + (2 : K) • e m := fun m => by
    have := LinearMap.congr_fun hhe m
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      sub_eq_iff_eq_add'] at this
    exact this
  have ehe' : ∀ m, h' (e' m) = e' (h' m) + (2 : K) • e' m := fun m => by
    have := LinearMap.congr_fun hhe' m
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      sub_eq_iff_eq_add'] at this
    exact this
  have eef : ∀ m, f (e m) = e (f m) - h m := fun m => by
    have := LinearMap.congr_fun hef m
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    rw [← this]; abel
  have eef' : ∀ m, f' (e' m) = e' (f' m) - h' m := fun m => by
    have := LinearMap.congr_fun hef' m
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    rw [← this]; abel
  have hzero : x = 0 := by
    refine eq_zero_of_weight_two (K := K) (A := Module.End K (M × N)) (e := e.prodMap e')
      (f := f.prodMap f') (h := h.prodMap h') ?_ ?_ ?_ ?_ ?_
    · rw [← hef, ← hef']; rfl
    · refine LinearMap.ext fun p => Prod.ext ?_ ?_
      · exact LinearMap.congr_fun hhe p.1
      · exact LinearMap.congr_fun hhe' p.2
    · refine LinearMap.ext fun p => Prod.ext ?_ ?_
      · exact LinearMap.congr_fun hhf p.1
      · exact LinearMap.congr_fun hhf' p.2
    · refine LinearMap.ext fun p => Prod.ext ?_ ?_
      · simp [hx]
      · simp only [hx, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.prodMap_apply, LinearMap.inr_apply,
          Prod.snd_sub, Prod.smul_snd, map_sub, ← eφh, ehe, ehe', map_add, map_smul, smul_sub]
        abel
    · refine LinearMap.ext fun p => Prod.ext ?_ ?_
      · simp [hx]
      · simp only [hx, Module.End.mul_apply, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.prodMap_apply, LinearMap.inr_apply,
          map_sub, Prod.mk_sub_mk, ← eφf, eef, eef', eφh]
        abel
  refine LinearMap.ext fun m => sub_eq_zero.1 ?_
  exact congrArg Prod.snd (LinearMap.congr_fun hzero (m, 0))

/-- A linear map between finite-dimensional representations that commutes with `h`, `f` and the
lowest weight element `v` commutes with `e`, with `[e, v]` and with half the bracket
`-[e, [e, v]]`. -/
theorem intertwine_odd {e f h v v₀ v₂ : Module.End K M} {e' f' h' v' v₀' v₂' : Module.End K N}
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : K) • e)
    (hhf : h * f - f * h = -((2 : K) • f)) (hef' : e' * f' - f' * e' = h')
    (hhe' : h' * e' - e' * h' = (2 : K) • e') (hhf' : h' * f' - f' * h' = -((2 : K) • f'))
    (h₀ : e * v - v * e = v₀) (h₂ : e * v₀ - v₀ * e = -((2 : K) • v₂))
    (h₀' : e' * v' - v' * e' = v₀') (h₂' : e' * v₀' - v₀' * e' = -((2 : K) • v₂'))
    (φ : M →ₗ[K] N) (hφh : φ ∘ₗ h = h' ∘ₗ φ) (hφf : φ ∘ₗ f = f' ∘ₗ φ)
    (hφv : φ ∘ₗ v = v' ∘ₗ φ) :
    φ ∘ₗ e = e' ∘ₗ φ ∧ φ ∘ₗ v₀ = v₀' ∘ₗ φ ∧ φ ∘ₗ v₂ = v₂' ∘ₗ φ := by
  have he := commute_raising hef hhe hhf hef' hhe' hhf' φ hφh hφf
  have hb : ∀ {a : Module.End K M} {a' : Module.End K N}, φ ∘ₗ a = a' ∘ₗ φ →
      φ ∘ₗ (e * a - a * e) = (e' * a' - a' * e') ∘ₗ φ := by
    intro a a' ha
    refine LinearMap.ext fun m => ?_
    have k1 := LinearMap.congr_fun he
    have k2 := LinearMap.congr_fun ha
    simp only [LinearMap.comp_apply] at k1 k2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sub, k1, k2]
  have hv0 : φ ∘ₗ v₀ = v₀' ∘ₗ φ := by rw [← h₀, ← h₀']; exact hb hφv
  refine ⟨he, hv0, ?_⟩
  have h := hb hv0
  rw [h₂, h₂'] at h
  refine LinearMap.ext fun m => ?_
  have hm := LinearMap.congr_fun h m
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg, map_smul,
    neg_inj] at hm
  exact smul_right_injective N (two_ne_zero (α := K)) hm

end Intertwiner

end CurrentSl2
