import Canon.Lemmas.LanglandsSatake.Fibre.UnitNormalisation

/-!
# Normalisation from one raise of the top window

If raising the top window of the pairs with the unit on the left by one multiplies their classes
by one class, possibly after a restriction that loses nothing, then on the bottom windows the
pairing with the unit on the left is the product with its lift: for the unit itself this
determines the raise of the lift, and then every step keeps the products.

## Main results

* `LanglandsSatake.PairClasses.isLeftNormalised_of_raise`
-/

noncomputable section

universe u w v v'

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake.PairClasses

variable {k : Type u} [CommRing k] {C : Type v'} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k} (S : PairClasses.{u, w} F)

/-- The class of the unit on the left of the unit is the product of the lift and the unit. -/
theorem isLeftProduct_unit : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    S.IsLeftProduct (𝟙_ C) b c S.unit S.unit := by
  obtain ⟨n, h⟩ := S.lift_spec (𝟙_ C)
  refine ⟨n, fun b c hb hc => ?_⟩
  rw [IsLeftProduct, unitors_inv_equal]
  exact h b c hb hc S.unit

/-- **Normalisation from one raise of the top window**: two maps out of the classes at the raised
window and at the one below, which agree on the classes with the unit on the left and carry
products to products by `q` and by `v`; for the unit itself the products separate the first
factor. -/
theorem isLeftNormalised_of_raise
    {N : ℕ → ℕ → Type*} [∀ b c, AddCommGroup (N b c)] [∀ b c, Module k (N b c)]
    {M : C → ℕ → ℕ → Type*} [∀ A b c, AddCommGroup (M A b c)] [∀ A b c, Module k (M A b c)]
    (q : ∀ b c, S.cl (𝟙_ C) b (c + 1) →ₗ[k] N b c) (v : ∀ b c, S.cl (𝟙_ C) b c →ₗ[k] N b c)
    (prodN : ∀ A b c, N b c →ₗ[k] S.cl A 0 b →ₗ[k] M A b c)
    (R : ∀ A b c, S.cl₂ (𝟙_ C) A 0 b c →ₗ[k] M A b c)
    (hR : ∀ A b c x z, R A b c (S.box (𝟙_ C) A 0 b c x z) = prodN A b c (v b c x) z)
    (hraise : ∀ A : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ L : S.cl₂ (𝟙_ C) A 0 b (c + 1) →ₗ[k] M A b c,
        (∀ x z, L (S.box (𝟙_ C) A 0 b (c + 1) x z) = prodN A b c (q b c x) z) ∧
        ∀ x, L (S.pair (𝟙_ C) A 0 b (c + 1)
            (S.bottom (𝟙_ C ⊗ A) (c + 1) ((F.map (λ_ A).inv).hom x))) =
          R A b c (S.pair (𝟙_ C) A 0 b c
            (S.bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x))))
    (hinj : ∀ A : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (R A b c))
    (hcancel : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective fun t =>
      prodN (𝟙_ C) b c t (S.bottom (𝟙_ C) b S.unit)) :
    S.IsLeftNormalised := by
  refine S.isLeftNormalised_of_step fun A => ?_
  obtain ⟨n₁, h₁⟩ := S.isLeftProduct_unit
  obtain ⟨n₂, h₂⟩ := hraise (𝟙_ C)
  obtain ⟨n₃, h₃⟩ := hcancel
  obtain ⟨n₄, h₄⟩ := hraise A
  obtain ⟨n₅, h₅⟩ := hinj A
  obtain ⟨n₆, h₆⟩ := S.decomposition (𝟙_ C) A
  obtain ⟨n₇, h₇⟩ := S.exists_isLeftProduct A
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇, fun b c hb hc x y hxy => ?_⟩
  let l := fun d => S.lift (𝟙_ C) b d S.unit
  have hl : q b c (l (c + 1)) = v b c (l c) := by
    obtain ⟨L, hbox, hpair⟩ := h₂ b c (by omega) (by omega)
    refine h₃ b c (by omega) (by omega) ?_
    change prodN _ _ _ _ _ = prodN _ _ _ _ _
    rw [← hbox, ← show _ = _ from h₁ b (c + 1) (by omega) (by omega), hpair,
      show _ = _ from h₁ b c (by omega) (by omega), hR]
  obtain ⟨L, hbox, hpair⟩ := h₄ b c (by omega) (by omega)
  have key : ∀ y, L (S.box (𝟙_ C) A 0 b (c + 1) (l (c + 1)) (S.bottom A b y)) =
      R A b c (S.box (𝟙_ C) A 0 b c (l c) (S.bottom A b y)) :=
    fun y => by rw [hbox, hl, hR]
  refine S.isLeftProduct_of_moves L _ hpair key (fun y y' h => ?_)
    (fun z => (h₇ b (c + 1) (by omega) (by omega)).1 z) x y hxy
  refine (S.unitTmulEquiv (F.obj A)).injective ((h₆ b c (by omega) (by omega)).2.1 ?_)
  simpa [unitTmulEquiv_apply, l] using h₅ b c (by omega) (by omega)
    ((key y).symm.trans (h.trans (key y')))

end LanglandsSatake.PairClasses

end
