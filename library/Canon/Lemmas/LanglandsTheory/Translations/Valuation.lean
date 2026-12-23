import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint

/-!
# Values of cocharacters at a coordinate

If a unit is the image of a non-unit under an injective map of algebras, the value of a cocharacter
at it comes from the source only for the zero cocharacter: this separates translation chains.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.eq_zero_of_cocharacterPoint_eq_comp`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement ClassicalLanglands

namespace LanglandsTheory.Translations

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

/-- A negative power of a unit from a non-unit is not from the source. -/
theorem nonneg_of_zpow_eq_map {A B : Type*} [CommRing A] [CommRing B] (i : A →+* B)
    (hi : Function.Injective i) {ϖ r : A} (hϖ : ¬ IsUnit ϖ) (w : Bˣ) (hw : w.val = i ϖ) {n : ℤ}
    (hr : ((w ^ n : Bˣ) : B) = i r) : 0 ≤ n := by
  by_contra hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
  refine hϖ (IsUnit.of_mul_eq_one (ϖ ^ m * r) (hi ?_))
  rw [map_mul, map_mul, map_pow, map_one, ← hr, ← hw, ← mul_assoc, ← pow_succ',
    ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, zpow_neg, zpow_natCast, mul_inv_cancel, Units.val_one]

/-- **A value at a coordinate that comes from the disc is that of the zero cocharacter.** -/
theorem eq_zero_of_cocharacterPoint_eq_comp {A B : CommAlgCat.{u} k} (i : A ⟶ B)
    (hi : Function.Injective i.hom) {ϖ : A} (hϖ : ¬ IsUnit ϖ) (w : (B : Type u)ˣ)
    (hw : w.val = i.hom ϖ) {L : Λ →+ ℤ} (a : testScheme A ⟶ hopfGroup k H)
    (h : testHom i ≫ a = GrassmannianPoint.cocharacterPoint P L w) : L = 0 := by
  obtain ⟨a', rfl⟩ : ∃ a', algHomEquivSpec a' = a := ⟨_, algHomEquivSpec.apply_symm_apply a⟩
  rw [cocharacterPoint_eq, testHom_eq_algHomEquivSpec] at h
  have h' := algHomEquivSpec.injective ((algHomEquivSpec_comp i.hom a').trans h)
  have key : ∀ x : Λ, 0 ≤ L x := fun x => by
    obtain ⟨f, hf⟩ := P.torus_surjective (AddMonoidAlgebra.single x 1)
    refine nonneg_of_zpow_eq_map i.hom.toRingHom hi hϖ w hw (r := a' f) ?_
    refine ((DFunLike.congr_fun h' f).trans ?_).symm
    refine (congrArg (cocharacterValue L w) hf).trans ?_
    exact cocharacterValue_single L w x
  refine AddMonoidHom.ext fun x => ?_
  have h₁ := key x
  have h₂ := key (-x)
  rw [map_neg] at h₂
  rw [AddMonoidHom.zero_apply]
  omega

end LanglandsTheory.Translations

end
