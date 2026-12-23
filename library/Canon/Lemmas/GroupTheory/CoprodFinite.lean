/-
Free products of two non-trivial groups are infinite.
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fintype

/-!
# A finite free product has a trivial factor

For `a ≠ 1` in `G` and `b ≠ 1` in `H` there are actions of both groups on `ℤ × (G × H)` under
which the product `a * b` moves the point `(0, a, 1)` one level up in `ℤ` at every step: `G` acts
by left multiplication and `H` by left multiplication conjugated by a shift of one line.  So
`a * b` has infinite order in the free product.

## Main results

* `Monoid.Coprod.pow_inl_mul_inr_injective`: the powers of `a * b` are pairwise different.
* `Monoid.Coprod.subsingleton_left_or_right`: a finite free product has a trivial factor.
-/

open Function

namespace Monoid.Coprod

variable {G H : Type*} [Group G] [Group H]

/-- In a free product the powers of `inl a * inr b`, with `a` and `b` non-trivial, are pairwise
different. -/
theorem pow_inl_mul_inr_injective {a : G} {b : H} (ha : a ≠ 1) (hb : b ≠ 1) :
    Injective fun n : ℕ => (inl a * inr b : Coprod G H) ^ n := by
  classical
  let τ : Equiv.Perm (G × H) := Equiv.swap (1, b) (1, 1) * Equiv.swap (1, 1) (a, 1)
  let shift : Equiv.Perm (ℤ × (G × H)) :=
    { toFun := fun z => (if z.2 = (1, 1) then z.1 + 1 else z.1, z.2)
      invFun := fun z => (if z.2 = (1, 1) then z.1 - 1 else z.1, z.2)
      left_inv := fun z => by by_cases h : z.2 = (1, 1) <;> simp [h, Prod.ext_iff]
      right_inv := fun z => by by_cases h : z.2 = (1, 1) <;> simp [h, Prod.ext_iff] }
  let σ : Equiv.Perm (ℤ × (G × H)) := shift * (Equiv.refl ℤ).prodCongr τ
  let φ : G →* Equiv.Perm (ℤ × (G × H)) :=
    { toFun := fun g => (Equiv.refl ℤ).prodCongr ((Equiv.mulLeft g).prodCongr (Equiv.refl H))
      map_one' := by ext z <;> simp
      map_mul' := fun g g' => by ext z <;> simp [mul_assoc] }
  let ψ : H →* Equiv.Perm (ℤ × (G × H)) :=
    { toFun := fun h => (Equiv.refl ℤ).prodCongr ((Equiv.refl G).prodCongr (Equiv.mulLeft h))
      map_one' := by ext z <;> simp
      map_mul' := fun h h' => by ext z <;> simp [mul_assoc] }
  let Φ : Coprod G H →* Equiv.Perm (ℤ × (G × H)) :=
    lift φ ((MulAut.conj σ).toMonoidHom.comp ψ)
  have hσa : ∀ n : ℤ, σ (n, (1, 1)) = (n, (a, 1)) := by
    intro n
    simp [σ, τ, shift, Equiv.swap_apply_of_ne_of_ne, ha, Prod.ext_iff]
  have hσb : ∀ n : ℤ, σ (n, (1, b)) = (n + 1, (1, 1)) := by
    intro n
    simp [σ, τ, shift, Equiv.swap_apply_of_ne_of_ne, hb, Prod.ext_iff]
  have hstep : ∀ n : ℤ, Φ (inl a * inr b) (n, (a, 1)) = (n + 1, (a, 1)) := by
    intro n
    have h0 : σ⁻¹ (n, (a, 1)) = (n, (1, 1)) := by rw [← hσa n]; simp
    rw [map_mul]
    simp [Φ, φ, ψ, ← Equiv.Perm.inv_def, h0, hσb]
  have hpow : ∀ k : ℕ, Φ ((inl a * inr b) ^ k) (0, (a, 1)) = ((k : ℤ), (a, 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hstep]
      push_cast
      rfl
  intro m n hmn
  have h : Φ ((inl a * inr b) ^ m) (0, (a, 1)) = Φ ((inl a * inr b) ^ n) (0, (a, 1)) :=
    congrArg (fun g => Φ g (0, (a, 1))) hmn
  rw [hpow, hpow, Prod.ext_iff] at h
  exact Int.natCast_inj.1 h.1

/-- If the free product of two groups is finite, then one of them is trivial. -/
theorem subsingleton_left_or_right [Finite (Coprod G H)] : Subsingleton G ∨ Subsingleton H := by
  by_contra h
  simp only [not_or, not_subsingleton_iff_nontrivial] at h
  obtain ⟨hG, hH⟩ := h
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨b, hb⟩ := exists_ne (1 : H)
  exact not_injective_infinite_finite _ (pow_inl_mul_inr_injective ha hb)

end Monoid.Coprod
