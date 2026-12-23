import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Filtration

/-!
# Elements of finitely generated abelian groups that are multiples of each other

Let `G` and `H` be finitely generated abelian groups, with isomorphisms in both directions. If the
first takes `x` to a multiple of `y` and the second takes `y` to a multiple of `x`, some isomorphism
`G ≃+ H` takes `x` to `y` or `-y` and agrees with the first one modulo two. So a class that moves of
diagrams preserve up to multiples, both ways, is preserved up to sign by an isomorphism with the same
reduction modulo two.

## Main results

* `exists_zsmul_eq_self`: an element that an automorphism multiplies by `c` is a multiple of itself
  by some `c * t`.
* `exists_addEquiv_apply_eq_or_eq_neg`: the isomorphism.
-/

open Submodule

namespace FurtherProofs.ContactClass

variable {H : Type*} [AddCommGroup H] [Module.Finite ℤ H]

/-- An element that an automorphism multiplies by `c` is fixed by a multiple of `c`. -/
theorem exists_zsmul_eq_self (e : H ≃+ H) {x : H} {c : ℤ} (h : e x = c • x) :
    ∃ t : ℤ, (c * t) • x = x := by
  have h1 : ∀ j : ℕ, x = c ^ j • (e.symm^[j] x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : x = c • e.symm x := by
        rw [← map_zsmul, ← h, e.symm_apply_apply]
      rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← map_zsmul e.symm, ← ih, ← h2]
  have h3 : x ∈ (⨅ i : ℕ, Ideal.span {c} ^ i • ⊤ : Submodule ℤ H) := by
    rw [Submodule.mem_iInf]
    intro j
    rw [h1 j, Ideal.span_singleton_pow]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨⟨r, hr⟩, hrx⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ x).1 h3
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hr
  exact ⟨t, hrx⟩

variable (H) in
/-- The torsion part is a direct summand. -/
theorem exists_torsion_projection :
    ∃ (π : H →ₗ[ℤ] H) (N : ℕ), 0 < N ∧ (∀ x, N • π x = 0) ∧ ∀ x ∈ torsion ℤ H, π x = x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (torsion ℤ H).mkQ LinearMap.id
    (torsion ℤ H).mkQ_surjective
  have : Finite (torsion ℤ H) := Module.finite_of_fg_torsion _ torsion_isTorsion
  refine ⟨LinearMap.id - s ∘ₗ (torsion ℤ H).mkQ, Nat.card (torsion ℤ H), Nat.card_pos,
    fun x => ?_, fun x hx => ?_⟩
  · have h1 : x - s ((torsion ℤ H).mkQ x) ∈ torsion ℤ H := by
      refine (Submodule.Quotient.eq _).1 ?_
      exact (LinearMap.congr_fun hs ((torsion ℤ H).mkQ x)).symm
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, h1⟩ : torsion ℤ H)))
  · have h1 : (torsion ℤ H).mkQ x = 0 := by rwa [← LinearMap.mem_ker, ker_mkQ]
    simp [h1]

/-- An integral multiple of an element that has the element as a multiple goes to it, up to sign,
under an automorphism that is the identity modulo two. -/
theorem exists_addEquiv_zsmul {x : H} {k t : ℤ} (h : (k * t) • x = x) :
    ∃ a : H ≃+ H, (a (k • x) = x ∨ a (k • x) = -x) ∧ ∀ y, ∃ z, a y = y + (2 : ℤ) • z := by
  rcases Nat.eq_zero_or_pos (addOrderOf x) with h0 | h0
  · have h1 : k * t = 1 := by
      have h2 : (k * t - 1) • x = 0 := by rw [sub_smul, h, one_smul, sub_self]
      have h3 := addOrderOf_dvd_iff_zsmul_eq_zero.2 h2
      rw [h0] at h3
      exact sub_eq_zero.1 (by simpa using h3)
    refine ⟨.refl H, ?_, fun y => ⟨0, by simp⟩⟩
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
    · simp
    · simp
  · obtain ⟨π, N, hN, hπ, hπx⟩ := exists_torsion_projection H
    have hx : x ∈ torsion ℤ H := (mem_torsion_iff x).2
      ⟨⟨addOrderOf x, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast h0.ne')⟩, by
        simp [Submonoid.smul_def]⟩
    have hππ : ∀ y, π (π y) = π y := fun y => hπx _ <| (mem_torsion_iff _).2
      ⟨⟨N, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN.ne')⟩, by
        simpa [Submonoid.smul_def] using hπ y⟩
    have hmN : addOrderOf x ∣ 2 * N := addOrderOf_dvd_of_nsmul_eq_zero <| by
      have h1 := hπ x
      rw [hπx x hx] at h1
      rw [mul_smul, h1, smul_zero]
    have : NeZero (2 * N) := ⟨by omega⟩
    have hdvd : ∀ {j : ℤ}, (j : ZMod (addOrderOf x)) = 1 → j • x = x := fun {j} hj => by
      have h1 := addOrderOf_dvd_iff_zsmul_eq_zero.1 <| (ZMod.intCast_zmod_eq_zero_iff_dvd (j - 1) _).1
        (by push_cast; rw [hj, sub_self])
      rwa [sub_smul, one_smul, sub_eq_zero] at h1
    have hk : (k : ZMod (addOrderOf x)) * (t : ZMod (addOrderOf x)) = 1 := by
      have h2 : (k * t - 1) • x = 0 := by rw [sub_smul, h, one_smul, sub_self]
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (addOrderOf_dvd_iff_zsmul_eq_zero.2 h2)
      push_cast at h3
      exact sub_eq_zero.1 h3
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hmN ⟨t, k, (mul_comm _ _).trans hk, hk⟩
    -- the automorphism is a multiple on the torsion part
    let l : ℤ := ((u : ZMod (2 * N)).val : ℕ)
    let l' : ℤ := (((u⁻¹ : (ZMod (2 * N))ˣ) : ZMod (2 * N)).val : ℕ)
    have hlu : (l : ZMod (2 * N)) = u := by simp [l]
    have hlu' : (l' : ZMod (2 * N)) = ((u⁻¹ : (ZMod (2 * N))ˣ) : ZMod (2 * N)) := by simp [l']
    have hll : (2 * N : ℤ) ∣ l * l' - 1 := by
      have h1 : ((l * l' - 1 : ℤ) : ZMod (2 * N)) = 0 := by
        push_cast
        rw [hlu, hlu', Units.mul_inv, sub_self]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
    have hmul : ∀ y, (l * l') • π y = π y := fun y => by
      obtain ⟨j, hj⟩ := hll
      have h1 : (l * l' - 1) • π y = 0 := by
        rw [hj, mul_right_comm, mul_smul, natCast_zsmul, hπ, smul_zero]
      rwa [sub_smul, one_smul, sub_eq_zero] at h1
    have hinv : ∀ {p q : ℤ}, (∀ y, (p * q) • π y = π y) → ∀ y,
        (y + (p - 1) • π y) + (q - 1) • π (y + (p - 1) • π y) = y := fun {p q} hpq y => by
      rw [map_add, map_zsmul, hππ]
      have h1 := hpq y
      have h2 : (p - 1) • π y + (q - 1) • (π y + (p - 1) • π y) = (p * q) • π y - π y := by module
      rw [add_assoc, h2, h1, sub_self, add_zero]
    let a : H ≃+ H :=
      { toFun := fun y => y + (l - 1) • π y
        invFun := fun y => y + (l' - 1) • π y
        left_inv := hinv hmul
        right_inv := hinv fun y => by rw [mul_comm, hmul]
        map_add' := fun y z => by rw [map_add, smul_add, add_add_add_comm] }
    have ha : ∀ y, a y = y + (l - 1) • π y := fun _ => rfl
    refine ⟨a, .inl ?_, fun y => ?_⟩
    · have h1 : ((l * k : ℤ) : ZMod (addOrderOf x)) = 1 := by
        have h2 := congrArg Units.val hu
        rw [ZMod.unitsMap_val] at h2
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_val, h2, mul_comm, hk]
      rw [ha, map_zsmul, hπx x hx, smul_smul, ← add_smul, show k + (l - 1) * k = l * k by ring]
      exact hdvd h1
    · obtain ⟨j, hj⟩ : (2 : ℤ) ∣ l - 1 := by
        rcases Int.even_or_odd' l with ⟨i, hi | hi⟩
        · obtain ⟨j, hj⟩ := hll
          rw [hi, mul_assoc, mul_assoc] at hj
          omega
        · exact ⟨i, by omega⟩
      exact ⟨j • π y, by rw [ha, hj, mul_smul]⟩

/-- **Elements that are multiples of each other** under isomorphisms there and back correspond up to
sign under an isomorphism that agrees modulo two with the first one. -/
theorem exists_addEquiv_apply_eq_or_eq_neg {G : Type*} [AddCommGroup G] (e₁ : G ≃+ H) (e₂ : H ≃+ G)
    {x : G} {y : H} {k k' : ℤ} (h₁ : e₁ x = k • y) (h₂ : e₂ y = k' • x) :
    ∃ e : G ≃+ H, (e x = y ∨ e x = -y) ∧ ∀ z, ∃ z', e z = e₁ z + (2 : ℤ) • z' := by
  obtain ⟨t, ht⟩ := exists_zsmul_eq_self (e₂.trans e₁) (x := y) (c := k * k') <| by
    rw [AddEquiv.trans_apply, h₂, map_zsmul, h₁, smul_smul, mul_comm]
  obtain ⟨a, ha, ha'⟩ := exists_addEquiv_zsmul (mul_assoc k k' t ▸ ht)
  exact ⟨e₁.trans a, by rwa [AddEquiv.trans_apply, h₁], fun z => ha' (e₁ z)⟩

end FurtherProofs.ContactClass
