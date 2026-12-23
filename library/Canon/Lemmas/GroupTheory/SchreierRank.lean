/-
The rank of a normal subgroup of finite index of a free group.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# The Schreier index formula for kernels

The kernel of a surjection of a free group of rank `N` onto a finite group of order `n` has free
abelianisation of rank `r` with `r + n = n N + 1`.  The lifts of the surjection to the wreath
product with the group of order two are counted twice: they are given freely on the generators,
and they are given by a homomorphism on the kernel and by values at the other cosets.

* `exists_addEquiv_abelianization_ker_freeGroup`: the formula.
-/

/-- **Schreier's index formula**, for the kernel of a surjection onto a finite group. -/
theorem exists_addEquiv_abelianization_ker_freeGroup {N : ℕ} {Q : Type} [Group Q] [Finite Q]
    (β : FreeGroup (Fin N) →* Q) (hβ : Function.Surjective β) :
    ∃ r : ℕ, r + Nat.card Q = Nat.card Q * N + 1 ∧
      Nonempty (Additive (Abelianization β.ker) ≃+ (Fin r → ℤ)) := by
  classical
  let C := Multiplicative (ZMod 2)
  let s : Q → FreeGroup (Fin N) := fun x => if x = 1 then 1 else Function.surjInv hβ x
  have hs : ∀ x, β (s x) = x := fun x => by
    simp only [s]
    split_ifs with h
    · rw [map_one, h]
    · exact Function.surjInv_eq hβ x
  have hs1 : s 1 = 1 := if_pos rfl
  let k : FreeGroup (Fin N) → Q → β.ker := fun g x =>
    ⟨(s x)⁻¹ * g * s ((β g)⁻¹ * x), by simp [MonoidHom.mem_ker, hs]⟩
  have hk : ∀ g h x, k (g * h) x = k g x * k h ((β g)⁻¹ * x) := fun g h x =>
    Subtype.ext (by simp [k, mul_assoc])
  let ext' : ({x : Q // x ≠ 1} → C) → Q → C := fun f x => if h : x = 1 then 1 else f ⟨x, h⟩
  have hext : ∀ f, ext' f 1 = 1 := fun f => dif_pos rfl
  let L := {Ψ : FreeGroup (Fin N) →* C ≀ᵣ Q // RegularWreathProduct.rightHom.comp Ψ = β}
  have hright : ∀ (Ψ : L) g, (Ψ.1 g).right = β g := fun Ψ g => DFunLike.congr_fun Ψ.2 g
  have hmul : ∀ (Ψ : L) g h x,
      (Ψ.1 (g * h)).left x = (Ψ.1 g).left x * (Ψ.1 h).left ((β g)⁻¹ * x) := fun Ψ g h x => by
    rw [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, hright]
  -- lifts given on the generators
  let e₁ : L ≃ (Fin N → Q → C) :=
    { toFun := fun Ψ i => (Ψ.1 (FreeGroup.of i)).left
      invFun := fun v => ⟨FreeGroup.lift fun i => ⟨v i, β (FreeGroup.of i)⟩,
        FreeGroup.ext_hom _ _ fun i => by simp⟩
      left_inv := fun Ψ => Subtype.ext (FreeGroup.ext_hom _ _ fun i => by
        rw [FreeGroup.lift_apply_of]
        exact RegularWreathProduct.ext rfl (hright Ψ _).symm)
      right_inv := fun v => funext fun i => by simp }
  -- lifts given on the kernel and at the cosets
  let e₂ : L ≃ (β.ker →* C) × ({x : Q // x ≠ 1} → C) :=
    { toFun := fun Ψ =>
        (MonoidHom.mk' (fun g : β.ker => (Ψ.1 g).left 1) fun a b => by
          rw [Subgroup.coe_mul, hmul, show β a = 1 from a.2, inv_one, one_mul],
        fun x => (Ψ.1 (s x)).left x)
      invFun := fun p => ⟨MonoidHom.mk' (fun g => ⟨fun x => ext' p.2 x * p.1 (k g x) *
          (ext' p.2 ((β g)⁻¹ * x))⁻¹, β g⟩) fun a b => by
            refine RegularWreathProduct.ext (funext fun x => ?_) (map_mul β a b)
            simp only [RegularWreathProduct.mul_left, Pi.mul_apply, hk, map_mul, mul_inv_rev,
              mul_assoc, inv_mul_cancel_left],
        MonoidHom.ext fun g => rfl⟩
      left_inv := fun Ψ => by
        refine Subtype.ext (MonoidHom.ext fun g => RegularWreathProduct.ext (funext fun x => ?_)
          (hright Ψ g).symm)
        have hf : ∀ y, ext' (fun z => (Ψ.1 (s z)).left z) y = (Ψ.1 (s y)).left y := fun y => by
          simp only [ext']
          split_ifs with h
          · simp [h, hs1]
          · rfl
        simp only [MonoidHom.mk'_apply, hf]
        rw [mul_inv_eq_iff_eq_mul, ← hmul]
        have h := hmul Ψ (s x) (k g x) x
        rw [hs, inv_mul_cancel] at h
        rw [← h]
        simp [k, mul_assoc]
      right_inv := fun p => Prod.ext (MonoidHom.ext fun g => by
          have hg : β g = 1 := g.2
          have hkg : k g 1 = g := Subtype.ext (by simp [k, hg, hs1])
          simp [hg, hext, hkg])
        (funext fun x => by
          have hkx : k (s x) x = 1 := Subtype.ext (by simp [k, hs, hs1])
          have hx : ext' p.2 x = p.2 x := dif_neg x.2
          simp [hkx, hx, hs, hext]) }
  have hfree : IsFreeGroup β.ker := subgroupIsFreeOfIsFree _
  let X := IsFreeGroup.Generators β.ker
  let e₃ : (β.ker →* C) ≃ (X → C) := IsFreeGroup.lift.symm
  have hC : Nat.card C = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcompl : Nat.card {x : Q // x ≠ 1} + 1 = Nat.card Q := by
    rw [← Nat.card_congr (Equiv.optionSubtypeNe (1 : Q)), Finite.card_option]
  have hcount : 2 ^ (Nat.card Q * N) =
      Nat.card (X → C) * 2 ^ Nat.card {x : Q // x ≠ 1} := by
    have h := Nat.card_congr (e₁.symm.trans (e₂.trans (e₃.prodCongr (Equiv.refl _))))
    rw [Nat.card_fun, Nat.card_fun, Nat.card_prod, Nat.card_fun (α := {x : Q // x ≠ 1}), hC,
      Nat.card_fin, ← pow_mul] at h
    exact h
  have hX : Finite X := by
    by_contra hX
    rw [not_finite_iff_infinite] at hX
    have : Infinite (X → C) := Pi.infinite_of_left
    simp at hcount
  refine ⟨Nat.card X, ?_, ?_⟩
  · rw [Nat.card_fun, hC, ← pow_add] at hcount
    have := Nat.pow_right_injective le_rfl hcount
    omega
  · let e : β.ker ≃* FreeGroup X := IsFreeGroup.toFreeGroup _
    let a : Additive (Abelianization β.ker) ≃+ FreeAbelianGroup X :=
      MulEquiv.toAdditive e.abelianizationCongr
    let b : (X →₀ ℤ) ≃+ (Fin (Nat.card X) → ℤ) :=
      (Finsupp.domCongr (Finite.equivFin X)).trans
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (Nat.card X))).toAddEquiv
    exact ⟨(a.trans (FreeAbelianGroup.equivFinsupp X)).trans b⟩
