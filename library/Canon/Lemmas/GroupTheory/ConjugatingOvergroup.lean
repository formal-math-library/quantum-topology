/-
Overgroups in which copies of one group are conjugate.
-/
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Overgroups in which isomorphic subgroups are conjugate

A group `Γ` embeds into the permutations of `Γ × Κ`, for `Κ` infinite and at least as large as
`Γ`, by left multiplication of the first factor.  A group injected into `Γ` then acts freely with
as many orbits as there are elements of `Κ`, whatever the injection, so two injections of one
group are conjugate there.

## Main result

* `exists_monoidHom_conjugating`: the statement above.
-/

open Function Cardinal

universe u

/-- A group injected into `Γ` acts on `Γ × Κ` as on the product of itself with `Κ`. -/
theorem exists_equiv_prod_equivariant {Γ E Κ : Type u} [Group Γ] [Group E] [Infinite Κ]
    (hΓ : Cardinal.mk Γ ≤ Cardinal.mk Κ) (a : E →* Γ) (ha : Injective a) :
    ∃ Φ : E × Κ ≃ Γ × Κ, ∀ e e' k, Φ (e * e', k) = (a e * (Φ (e', k)).1, (Φ (e', k)).2) := by
  let Q := Quotient (QuotientGroup.rightRel a.range)
  have hbij : Bijective fun x : E × Q => a x.1 * x.2.out := by
    refine ⟨fun x y h => ?_, fun g => ?_⟩
    · have hq : x.2 = y.2 := by
        rw [← Quotient.out_eq x.2, ← Quotient.out_eq y.2]
        refine Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨y.1⁻¹ * x.1, ?_⟩)
        have h' : y.2.out = (a y.1)⁻¹ * (a x.1 * x.2.out) := eq_inv_mul_of_mul_eq h.symm
        rw [h', map_mul, map_inv]
        simp [mul_assoc]
      refine Prod.ext (ha ?_) hq
      simpa [hq] using h
    · obtain ⟨e, he⟩ := QuotientGroup.rightRel_apply.1
        (Quotient.mk_out (s := QuotientGroup.rightRel a.range) g)
      exact ⟨(e, Quotient.mk _ g), by simp [he]⟩
  obtain ⟨eQ⟩ : Nonempty (Q × Κ ≃ Κ) := Cardinal.eq.1 (by
    rw [mk_prod, lift_id, lift_id]
    have : Nonempty Q := ⟨Quotient.mk _ 1⟩
    exact Cardinal.mul_eq_right (aleph0_le_mk Κ) (mk_quotient_le.trans hΓ) (mk_ne_zero Q))
  refine ⟨((Equiv.prodCongr (Equiv.refl E) eQ.symm).trans (Equiv.prodAssoc E Q Κ).symm).trans
    (Equiv.prodCongr (Equiv.ofBijective _ hbij) (Equiv.refl Κ)), fun e e' k => ?_⟩
  simp [mul_assoc]

/-- **Overgroups in which copies of one group are conjugate.** Every group embeds into one in
which any two injections of a group into it are conjugate. -/
theorem exists_monoidHom_conjugating (Γ : Type u) [Group Γ] :
    ∃ (G : Type u) (_ : Group G) (L : Γ →* G), Injective L ∧
      ∀ {E : Type u} [Group E] (a b : E →* Γ), Injective a → Injective b →
        ∃ η : G, ∀ e, η * L (a e) = L (b e) * η := by
  let L : Γ →* Equiv.Perm (Γ × Γ × ULift.{u} ℕ) :=
    { toFun := fun g => (Equiv.mulLeft g).prodCongr (Equiv.refl _)
      map_one' := by ext x <;> simp
      map_mul' := fun g g' => by ext x <;> simp [mul_assoc] }
  refine ⟨_, inferInstance, L, fun g g' h => ?_, fun {E} _ a b ha hb => ?_⟩
  · simpa [L] using congrArg Prod.fst (Equiv.congr_fun h (1, 1, ⟨0⟩))
  have : Infinite (Γ × ULift.{u} ℕ) := Prod.infinite_of_right
  have hle : Cardinal.mk Γ ≤ Cardinal.mk (Γ × ULift.{u} ℕ) :=
    mk_le_of_injective (f := fun g => (g, ULift.up 0)) fun g g' h => congrArg Prod.fst h
  obtain ⟨Φ, hΦ⟩ := exists_equiv_prod_equivariant hle a ha
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_prod_equivariant hle b hb
  refine ⟨Φ.symm.trans Ψ, fun e => Equiv.ext fun x => ?_⟩
  obtain ⟨⟨e', k⟩, rfl⟩ := Φ.surjective x
  show Ψ (Φ.symm (a e * (Φ (e', k)).1, (Φ (e', k)).2)) =
    (b e * (Ψ (Φ.symm (Φ (e', k)))).1, (Ψ (Φ.symm (Φ (e', k)))).2)
  rw [← hΦ, Φ.symm_apply_apply, Φ.symm_apply_apply, hΨ]
