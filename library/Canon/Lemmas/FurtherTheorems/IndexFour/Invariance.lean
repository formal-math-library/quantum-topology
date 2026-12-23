/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.Twist
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The obstruction of an automorphism is an invariant of its diagonal inclusion

Let `θ` be an automorphism of outer period `n` with obstruction `γ`.  Composing `θ` with an inner
automorphism, or carrying it to another algebra, does not change `γ`.  The inclusion of the matrices
with the diagonal entries `x`, `θ x` in the algebra of all matrices determines `θ` or its inverse up
to these changes, and so it determines `γ`.

## Main results

* `FurtherTheorems.IndexFour.obstruction_eq_of_conj`: the obstruction under outer conjugacy.
* `FurtherTheorems.IndexFour.IsTwist.eq_of_matrix`: the obstruction is an invariant of the inclusion.
-/

open Matrix

namespace FurtherTheorems.IndexFour

variable {A A₁ : Type*} [Ring A] [Algebra ℂ A] [Ring A₁] [Algebra ℂ A₁]

section OuterConjugacy

variable {θ : A → A} {θ₁ : A₁ →ₐ[ℂ] A₁} {α : A →ₐ[ℂ] A₁} {v v' : A₁}

/-- The powers of two endomorphisms that differ by an inner automorphism. -/
theorem exists_iterate_conj (hvv' : v * v' = 1) (hv'v : v' * v = 1)
    (hv : ∀ x, θ₁ (α x) = v * α (θ x) * v') (k : ℕ) :
    ∃ V V' : A₁, V * V' = 1 ∧ V' * V = 1 ∧ (∀ x, θ₁^[k] (α x) = V * α (θ^[k] x) * V') ∧
      θ₁ V * v = θ₁^[k] v * V := by
  induction k with
  | zero => exact ⟨1, 1, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨V, V', h, h', hx, hV⟩ := ih
    refine ⟨θ₁ V * v, v' * θ₁ V', ?_, ?_, fun x => ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc v, hvv', one_mul, ← map_mul, h, map_one]
    · rw [mul_assoc, ← mul_assoc (θ₁ V'), ← map_mul, h', map_one, one_mul, hv'v]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx, map_mul, map_mul, hv]
      simp only [mul_assoc]
    · rw [Function.iterate_succ_apply', ← mul_assoc, ← map_mul, ← hV]

/-- **The obstruction is an invariant of outer conjugacy.**  The endomorphism `θ₁` is `θ`, carried
over by `α`, followed by an inner automorphism; their powers are implemented by `u₁` and `u`. -/
theorem obstruction_eq_of_conj [Nontrivial A₁] (hA₁ : HasTrivialCentre A₁)
    (hα : Function.Surjective α) (hvv' : v * v' = 1) (hv'v : v' * v = 1)
    (hv : ∀ x, θ₁ (α x) = v * α (θ x) * v') {n : ℕ} {u u' : A} {u₁ u₁' : A₁} {γ γ₁ : ℂ}
    (huu' : u * u' = 1) (hu'u : u' * u = 1) (h : ∀ x, θ^[n] x = u * x * u') (hγ : θ u = γ • u)
    (hu₁ : u₁ * u₁' = 1) (hu₁' : u₁' * u₁ = 1) (h₁ : ∀ x, θ₁^[n] x = u₁ * x * u₁')
    (hγ₁ : θ₁ u₁ = γ₁ • u₁) : γ = γ₁ := by
  obtain ⟨V, V', hVV', hV'V, hx, hV⟩ := exists_iterate_conj hvv' hv'v hv n
  have hu : α u * α u' = 1 := by rw [← map_mul, huu', map_one]
  have hu' : α u' * α u = 1 := by rw [← map_mul, hu'u, map_one]
  -- the two elements that implement the power differ by a scalar
  obtain ⟨c, hc⟩ := hA₁ (u₁' * (V * α u)) fun y => by
    obtain ⟨x, rfl⟩ := hα y
    have e := hx x
    rw [h₁, h, map_mul, map_mul] at e
    calc u₁' * (V * α u) * α x = u₁' * (V * (α u * α x * α u') * V') * (V * α u) := by
          simp only [mul_assoc]
          rw [← mul_assoc V' V, hV'V, one_mul, hu', mul_one]
      _ = α x * (u₁' * (V * α u)) := by
          rw [← e]
          simp only [← mul_assoc, hu₁', one_mul]
  have hW : V * α u = c • u₁ := by
    rw [← one_mul (V * α u), ← hu₁, mul_assoc, hc, mul_smul_comm, mul_one]
  have h₂ : θ₁ (V * α u) = γ • (V * α u) := by
    rw [map_mul, hv, hγ, map_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      ← mul_assoc, hV, h₁, mul_assoc (u₁ * v * u₁'), hW]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc u₁' u₁, hu₁', one_mul, hvv', mul_one]
  have h₃ : (γ - γ₁) • (V * α u) = 0 := by
    rw [sub_smul, ← h₂, hW, map_smul, hγ₁, smul_comm, sub_self]
  have h₄ : V * α u * (α u' * V') = 1 := by rw [mul_assoc, ← mul_assoc (α u), hu, one_mul, hVV']
  have h₅ : (γ - γ₁) • (1 : A₁) = 0 := by rw [← h₄, ← smul_mul_assoc, h₃, zero_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h₅).resolve_right one_ne_zero)

end OuterConjugacy

variable [StarRing A] [StarRing A₁] {θ : A ≃⋆ₐ[ℂ] A} {θ₁ : A₁ ≃⋆ₐ[ℂ] A₁} {n : ℕ} {u : A} {u₁ : A₁}
  {γ γ₁ : ℂ}

/-- Outer conjugate automorphisms have the same obstruction. -/
theorem IsTwist.eq_of_conj [Nontrivial A₁] (hA₁ : HasTrivialCentre A₁) (h : IsTwist θ n u γ)
    (h₁ : IsTwist θ₁ n u₁ γ₁) {α : A →ₐ[ℂ] A₁} (hα : Function.Surjective α) {v v' : A₁}
    (hvv' : v * v' = 1) (hv'v : v' * v = 1) (hv : ∀ x, θ₁ (α x) = v * α (θ x) * v') : γ = γ₁ :=
  obstruction_eq_of_conj (θ₁ := (θ₁.toAlgEquiv : A₁ →ₐ[ℂ] A₁)) hA₁ hα hvv' hv'v hv h.mul_star_self
    h.star_mul_self (fun x => by rw [← StarAlgEquiv.coe_pow, h.pow_apply]) h.apply_self
    h₁.mul_star_self h₁.star_mul_self
    (fun x => (congrFun (StarAlgEquiv.coe_pow θ₁ n) x).symm.trans (h₁.pow_apply x)) h₁.apply_self

/-- The inverse of an outer automorphism is outer. -/
theorem IsFree.inv (h : IsFree θ) : IsFree θ⁻¹ := fun a ha => star_eq_zero.1 <| h _ fun x => by
  have e := congrArg star (ha (θ (star x)))
  rw [StarAlgEquiv.aut_inv, StarAlgEquiv.symm_apply_apply, star_mul, star_mul, ← map_star,
    star_star] at e
  exact e.symm

/-- The inverse of an automorphism has the same obstruction. -/
theorem IsTwist.inv (h : IsTwist θ n u γ) : IsTwist θ⁻¹ n (star u) γ where
  pos := h.pos
  star_mul_self := by rw [star_star, h.mul_star_self]
  mul_star_self := by rw [star_star, h.star_mul_self]
  pow_apply x := by
    rw [inv_pow, StarAlgEquiv.aut_inv, StarAlgEquiv.symm_apply_eq, h.pow_apply, star_star]
    simp only [← mul_assoc, h.mul_star_self, one_mul]
    rw [mul_assoc, h.mul_star_self, mul_one]
  isFree k hk hkn := inv_pow θ k ▸ (h.isFree k hk hkn).inv
  apply_self := by
    rw [StarAlgEquiv.aut_inv, StarAlgEquiv.symm_apply_eq, map_smul]
    have e : θ (star u) * θ u = 1 := by rw [← map_mul, h.star_mul_self, map_one]
    rw [h.apply_self, mul_smul_comm, ← smul_mul_assoc] at e
    rw [← mul_one (γ • θ (star u)), ← h.mul_star_self, ← mul_assoc, e, one_mul]

/-- An inner automorphism has the trivial obstruction. -/
theorem IsTwist.eq_one [Nontrivial A] (h : IsTwist θ 1 u γ) : γ = 1 := by
  have e := h.pow_apply u
  rw [pow_one, h.apply_self, mul_assoc, h.mul_star_self, mul_one] at e
  have e' : (γ - 1) • (1 : A) = 0 := by
    rw [← h.mul_star_self, ← smul_mul_assoc, sub_smul, e, one_smul, sub_self, zero_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_right one_ne_zero)

/-- **The corners of an isomorphism of matrix algebras.**  An isomorphism that carries the first
diagonal matrix unit to a diagonal one is the same isomorphism in both corners, up to an inner
automorphism. -/
theorem exists_corner (Ψ : Matrix (Fin 2) (Fin 2) A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A₁) {i j : Fin 2}
    (hij : i ≠ j) (h : Ψ (single 0 0 1) = single i i 1) :
    ∃ (α : A →ₐ[ℂ] A₁) (v v' : A₁), Function.Surjective α ∧ v * v' = 1 ∧ v' * v = 1 ∧
      ∀ x y, Ψ (diagonal ![x, y]) i i = α x ∧ Ψ (diagonal ![x, y]) j j = v * α y * v' := by
  have hd : ∀ x y : A, (diagonal ![x, y] : Matrix (Fin 2) (Fin 2) A) =
      single 0 0 x + single 1 1 y := fun x y => by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have h' : Ψ (single 1 1 1) = single j j 1 := by
    have e : (single 1 1 1 : Matrix (Fin 2) (Fin 2) A) = 1 - single 0 0 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    rw [e, map_sub, map_one, h]
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp at hij ⊢
  -- the entries of the images of the matrix units
  let φ : Fin 2 → Fin 2 := ![i, j]
  have hφ : ∀ a, Ψ (single a a 1) = single (φ a) (φ a) 1 := fun a => by
    fin_cases a
    exacts [h, h']
  let P : Fin 2 → Fin 2 → A → A₁ := fun a b x => Ψ (single a b x) (φ a) (φ b)
  have hP : ∀ a b x, Ψ (single a b x) = single (φ a) (φ b) (P a b x) := fun a b x => by
    have e : (single a b x : Matrix (Fin 2) (Fin 2) A) =
        single a a 1 * single a b x * single b b 1 := by simp
    conv_lhs => rw [e, map_mul, map_mul, hφ, hφ, single_mul_mul_single, one_mul, mul_one]
  have hmul : ∀ a b c x y, P a c (x * y) = P a b x * P b c y := fun a b c x y => by
    have e := congrFun (congrFun (congrArg Ψ (single_mul_single_same x a b c y)) (φ a)) (φ c)
    rw [map_mul, hP, hP, single_mul_single_same, single_apply_same] at e
    exact e.symm
  have hone : ∀ a, P a a 1 = 1 := fun a => by
    change Ψ (single a a 1) (φ a) (φ a) = 1
    rw [hφ, single_apply_same]
  refine ⟨AlgHom.ofLinearMap
    { toFun := P 0 0
      map_add' := fun x y => by simp only [P, single_add, map_add, Matrix.add_apply]
      map_smul' := fun c x => by simp only [P, ← smul_single, map_smul, Matrix.smul_apply,
        RingHom.id_apply] }
    (hone 0) (hmul 0 0 0), P 1 0 1, P 0 1 1, fun y => ?_, ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
  · refine ⟨Ψ.symm (single i i y) 0 0, ?_⟩
    change Ψ (single 0 0 _) i i = y
    have e := single_mul_mul_single (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) (1 : A)
      (Ψ.symm (single i i y)) 1
    rw [one_mul, mul_one] at e
    rw [← e, map_mul, map_mul, h, StarAlgEquiv.apply_symm_apply]
    simp
  · rw [← hmul, mul_one, hone]
  · rw [← hmul, mul_one, hone]
  · have e : Ψ (single 1 1 y) i i = 0 :=
      (congrFun (congrFun (hP 1 1 y) i) i).trans (single_apply_of_row_ne hij.symm _ _ _)
    rw [hd, map_add, Matrix.add_apply, e, add_zero]
    rfl
  · have e : Ψ (single 0 0 x) j j = 0 :=
      (congrFun (congrFun (hP 0 0 x) j) j).trans (single_apply_of_row_ne hij _ _ _)
    rw [hd, map_add, Matrix.add_apply, e, zero_add]
    change P 1 1 y = P 1 0 1 * P 0 0 y * P 0 1 1
    rw [← hmul, ← hmul, one_mul, mul_one]

/-- **The obstruction is an invariant of the diagonal inclusion.**  If an isomorphism of the matrix
algebras carries the matrices with the diagonal entries `x`, `θ x` onto those with the diagonal
entries `y`, `θ₁ y`, the two automorphisms have the same obstruction. -/
theorem IsTwist.eq_of_matrix [Nontrivial A] [Nontrivial A₁] (hA₁ : HasTrivialCentre A₁)
    (h : IsTwist θ n u γ) (h₁ : IsTwist θ₁ n u₁ γ₁)
    (Ψ : Matrix (Fin 2) (Fin 2) A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A₁)
    (hΨ : (Ψ '' Set.range fun x => diagonal ![x, θ x]) = Set.range fun y => diagonal ![y, θ₁ y]) :
    γ = γ₁ := by
  rcases eq_or_ne n 1 with rfl | hn
  · rw [h.eq_one, h₁.eq_one]
  have hfree : IsFree θ₁ := by
    have := h₁.isFree 1 one_pos (lt_of_le_of_ne h.pos hn.symm)
    rwa [pow_one] at this
  have himg : ∀ x, ∃ y, Ψ (diagonal ![x, θ x]) = diagonal ![y, θ₁ y] := fun x => by
    obtain ⟨y, hy⟩ : Ψ (diagonal ![x, θ x]) ∈ Set.range fun y => diagonal ![y, θ₁ y] :=
      hΨ ▸ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨y, hy.symm⟩
  -- the image of the first diagonal unit commutes with the image of the subalgebra
  obtain ⟨e, he⟩ : ∃ e, Ψ (single 0 0 1) = e := ⟨_, rfl⟩
  have hcomm : ∀ y, e * diagonal ![y, θ₁ y] = diagonal ![y, θ₁ y] * e := fun y => by
    obtain ⟨-, ⟨x, rfl⟩, hx⟩ := hΨ.symm ▸ Set.mem_range_self (f := fun y => diagonal ![y, θ₁ y]) y
    rw [← he, ← hx, ← map_mul, ← map_mul]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hentry := fun y a b => congrFun (congrFun (hcomm y) a) b
  have h01 : e 0 1 = 0 := hfree _ fun y => by simpa using (hentry y 0 1).symm
  have h10 : e 1 0 = 0 := star_eq_zero.1 <| hfree _ fun y => by
    have := congrArg star (hentry (star y) 1 0)
    simpa [map_star] using this
  obtain ⟨a, ha⟩ := hA₁ (e 0 0) fun y => by simpa using hentry y 0 0
  obtain ⟨b, hb⟩ := hA₁ (e 1 1) fun y => by simpa using hentry (θ₁.symm y) 1 1
  have hee : e * e = e := by rw [← he, ← map_mul, single_mul_single_same, one_mul]
  have hidem : ∀ {c : ℂ}, (c • 1 * c • 1 : A₁) = c • 1 → c = 0 ∨ c = 1 := fun {c} hc => by
    rw [smul_mul_smul_comm, one_mul, ← sub_eq_zero, ← sub_smul] at hc
    have := (smul_eq_zero.1 hc).resolve_right one_ne_zero
    rw [← mul_sub_one, mul_eq_zero, sub_eq_zero] at this
    exact this
  have ha' := hidem (c := a) (by simpa [mul_apply, ha, h01] using congrFun (congrFun hee 0) 0)
  have hb' := hidem (c := b) (by simpa [mul_apply, hb, h10] using congrFun (congrFun hee 1) 1)
  have he' : e = diagonal ![a • 1, b • 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, h01, h10]
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · -- `e = 0`
    have : (single 0 0 1 : Matrix (Fin 2) (Fin 2) A) = 0 := by
      refine Ψ.injective (he.trans (he'.trans ?_))
      rw [map_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simpa using congrFun (congrFun this 0) 0
  · -- the corners are exchanged
    obtain ⟨α, v, v', hα, hvv', hv'v, hαv⟩ := exists_corner Ψ (i := 1) (j := 0) (by decide) (by
      rw [he, he']
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    refine h.eq_of_conj hA₁ h₁.inv hα hvv' hv'v fun x => ?_
    obtain ⟨y, hy⟩ := himg x
    have e1 := (hαv x (θ x)).1
    have e2 := (hαv x (θ x)).2
    rw [hy] at e1 e2
    rw [← e1, ← e2]
    simp [StarAlgEquiv.aut_inv]
  · -- the corners are kept
    obtain ⟨α, v, v', hα, hvv', hv'v, hαv⟩ := exists_corner Ψ (i := 0) (j := 1) (by decide) (by
      rw [he, he']
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    refine h.eq_of_conj hA₁ h₁ hα hvv' hv'v fun x => ?_
    obtain ⟨y, hy⟩ := himg x
    have e1 := (hαv x (θ x)).1
    have e2 := (hαv x (θ x)).2
    rw [hy] at e1 e2
    rw [← e1, ← e2]
    simp
  · -- `e = 1`
    have : (single 0 0 1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
      refine Ψ.injective (he.trans (he'.trans ?_))
      rw [map_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simpa using congrFun (congrFun this 1) 1

end FurtherTheorems.IndexFour
