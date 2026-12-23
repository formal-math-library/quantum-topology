/-
The summands of the square of the marked object of a braided categorification.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.FurtherTheorems.SymplecticFusionRules.Parameters

/-!
# The square of the vector object

In a braided category with the fusion rules of `Sp(2N)` the square of the vector object `X` is the
direct sum of the unit object and two simple objects. The eigenvalues of the braiding tell these
two apart.

* `FurtherTheorems.SymplecticFusionRules.exists_isMarked`: objects of the marked elements.
* `FurtherTheorems.SymplecticFusionRules.hasEigenvalues_of_square`: eigenvalues on the summands of any
  decomposition are eigenvalues on the marked objects.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TubaWenzl

namespace FurtherTheorems.SymplecticFusionRules

universe w v u

section General

variable {A : Type w} [Ring A] {B : Set A} (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)

/-- The class of a direct sum of two objects of a categorification. -/
theorem mk_biprod (Y Z : 𝒞.C) : (GrothendieckRing.mk (Y ⊞ Z) : GrothendieckRing 𝒞.C) =
    GrothendieckRing.mk Y + GrothendieckRing.mk Z :=
  AdditiveOnShortExact.map_biprod _ (fun _ hS => GrothendieckRing.mk_shortExact hS) Y Z

/-- Where one categorification is labelled with three marked elements, each has simple objects of
these elements. -/
theorem exists_marked {𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B} {S : Set YoungDiagram}
    {X₀ : YoungDiagram → 𝒞₀.C} (h₀ : IsBoxRuleLabelling S X₀) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    {x : A × A × A} (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol)) :
    ∃ X Y Z : 𝒞.C, (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z) ∧ Simple Y ∧ Simple Z := by
  obtain ⟨W, hW, hval⟩ := 𝒞₀.exists_labelling 𝒞 h₀
  have key : ∀ {μ a}, μ ∈ S → 𝒞₀.iso.1 a = GrothendieckRing.mk (X₀ μ) →
      𝒞.iso.1 a = GrothendieckRing.mk (W μ) := fun hμ ha => by
    rw [← hval _ hμ, ← ha, RingEquiv.symm_apply_apply]
  exact ⟨W oneBox, W twoRow, W twoCol, ⟨key h₀.2.1 hx₀.1, key h₂ hx₀.2.1, key h₁₁ hx₀.2.2⟩,
    hW.2.2.2.1 _ h₂, hW.2.2.2.1 _ h₁₁⟩

/-- If the elements satisfy the rule, the square of the first object is the sum of the unit object
and the two others. -/
theorem nonempty_square_iso {x : A × A × A} (hx : x.1 * x.1 = 1 + (x.2.1 + x.2.2)) {X Y Z : 𝒞.C}
    (h : 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z) : Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)) := by
  refine GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_
  rw [GrothendieckRing.mk_tensor, mk_biprod, mk_biprod, GrothendieckRing.mk_unit, ← h.1, ← h.2.1,
    ← h.2.2, ← map_mul, hx, map_add, map_add, map_one]

/-- Two decompositions of an object into the unit object and two simple objects agree up to the
order. -/
theorem iso_or_swap {W Y Z Y' Z' : 𝒞.C} [Simple Y] [Simple Z] [Simple Y'] [Simple Z']
    (i : W ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)) (i' : W ≅ 𝟙_ 𝒞.C ⊞ (Y' ⊞ Z')) :
    Nonempty (Y' ≅ Y) ∧ Nonempty (Z' ≅ Z) ∨ Nonempty (Y' ≅ Z) ∧ Nonempty (Z' ≅ Y) := by
  have h := (GrothendieckRing.mk_eq_of_iso i').symm.trans (GrothendieckRing.mk_eq_of_iso i)
  rw [mk_biprod 𝒞 _ (Y' ⊞ Z'), mk_biprod 𝒞 _ (Y ⊞ Z)] at h
  replace h := add_left_cancel h
  obtain ⟨e⟩ := GrothendieckRing.nonempty_iso_of_mk_eq ℂ h
  rw [mk_biprod 𝒞 Y', mk_biprod 𝒞 Y] at h
  have hne : biprod.inl ≫ e.hom ≠ 0 := fun h0 => id_nonzero Y' (by
    rw [← biprod.inl_fst (X := Y') (Y := Z'), ← Category.comp_id (biprod.inl : Y' ⟶ Y' ⊞ Z'),
      ← e.hom_inv_id, ← Category.assoc biprod.inl, h0, zero_comp, zero_comp])
  have hcomp : biprod.inl ≫ e.hom ≫ biprod.fst ≠ 0 ∨ biprod.inl ≫ e.hom ≫ biprod.snd ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (biprod.hom_ext _ _ (by simpa using hc.1) (by simpa using hc.2))
  rcases hcomp with h1 | h1
  · have := isIso_of_hom_simple h1
    have e1 := asIso (biprod.inl ≫ e.hom ≫ biprod.fst)
    rw [GrothendieckRing.mk_eq_of_iso e1] at h
    exact Or.inl ⟨⟨e1⟩, GrothendieckRing.nonempty_iso_of_mk_eq ℂ (add_left_cancel h)⟩
  · have := isIso_of_hom_simple h1
    have e1 := asIso (biprod.inl ≫ e.hom ≫ biprod.snd)
    rw [GrothendieckRing.mk_eq_of_iso e1, add_comm] at h
    exact Or.inr ⟨⟨e1⟩, GrothendieckRing.nonempty_iso_of_mk_eq ℂ (add_right_cancel h)⟩

/-- The eigenvalues of two members of the family are never exchanged on the two summands. -/
theorem false_of_exchange {q₀ q : ℂˣ} {γ₀ γ : ℂ} {n : ℕ} (hn : Odd n)
    (hq₀ : IsClassicalValue (q₀ : ℂ)) (hγ₀ : γ₀ = 1 ∨ γ₀ = Complex.I) (hγ : γ = 1 ∨ γ = Complex.I)
    (h₁ : γ₀ * q₀ = -γ * (q : ℂ)⁻¹) (h₃ : γ₀ * (-(q₀ : ℂ) ^ n)⁻¹ = γ * (-(q : ℂ) ^ n)⁻¹)
    (h₂ : -γ₀ * (q₀ : ℂ)⁻¹ = γ * q) : False := by
  have hq := q.ne_zero
  have hq' := q₀.ne_zero
  have e₁ : γ₀ * (q₀ * q) = -γ := by rw [← mul_assoc, h₁, inv_mul_cancel_right₀ hq]
  have e₂ : γ * (q₀ * q) = -γ₀ := by
    rw [mul_comm (q₀ : ℂ), ← mul_assoc, ← h₂, inv_mul_cancel_right₀ hq']
  have hγ0 : γ₀ ≠ 0 := by rcases hγ₀ with rfl | rfl <;> simp
  have hsq : γ₀ ^ 2 = γ ^ 2 := by linear_combination γ₀ * e₂ - γ * e₁
  obtain rfl : γ = γ₀ := by
    rcases hγ₀ with rfl | rfl <;> rcases hγ with rfl | rfl <;> first | rfl | norm_num at hsq
  have e₃ : (q₀ * q : ℂ) = -1 := mul_left_cancel₀ hγ0 (by rw [e₁, mul_neg_one])
  have e₄ : (q₀ : ℂ) ^ n = (q : ℂ) ^ n := neg_injective (inv_injective (mul_left_cancel₀ hγ0 h₃))
  have e₅ : (q₀ : ℂ) ^ (n * 2) = -1 := by
    rw [pow_mul, sq]; nth_rw 2 [e₄]; rw [← mul_pow, e₃, hn.neg_one_pow]
  rcases hq₀ with h | h | h
  · rw [h, one_pow] at e₅; norm_num at e₅
  · rw [h, (even_two.mul_left n).neg_one_pow] at e₅; norm_num at e₅
  · refine h (isOfFinOrder_iff_pow_eq_one.2 ⟨n * 2 * 2, by have := hn.pos; omega, ?_⟩)
    rw [pow_mul, e₅, neg_one_sq]

/-- Eigenvalues of the family on the summands of any decomposition of the square are eigenvalues on
the marked summands. -/
theorem hasEigenvalues_of_square {X Y Z Y' Z' : 𝒞.C} [Simple Y] [Simple Z] [Simple Y'] [Simple Z']
    {q₀ q : ℂˣ} {γ₀ γ : ℂ} {n : ℕ} (hn : Odd n) (hq₀ : IsClassicalValue (q₀ : ℂ))
    (hγ₀ : γ₀ = 1 ∨ γ₀ = Complex.I) (hγ : γ = 1 ∨ γ = Complex.I)
    (h₀ : HasEigenvalues X Y Z (γ₀ * q₀) (-γ₀ * (q₀ : ℂ)⁻¹) (γ₀ * (-(q₀ : ℂ) ^ n)⁻¹))
    (i : X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)) (i' : X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y' ⊞ Z'))
    (h₁ : ∀ f, rSymbol ℂ X X Y' f = (γ * q) • f)
    (h₂ : ∀ f, rSymbol ℂ X X Z' f = (-γ * (q : ℂ)⁻¹) • f)
    (h₃ : ∀ f, rSymbol ℂ X X (𝟙_ 𝒞.C) f = (γ * (-(q : ℂ) ^ n)⁻¹) • f) :
    HasEigenvalues X Y Z (γ * q) (-γ * (q : ℂ)⁻¹) (γ * (-(q : ℂ) ^ n)⁻¹) := by
  replace h₁ : rSymbol ℂ X X Y' = (γ * q) • LinearMap.id := LinearMap.ext h₁
  replace h₂ : rSymbol ℂ X X Z' = (-γ * (q : ℂ)⁻¹) • LinearMap.id := LinearMap.ext h₂
  replace h₃ : rSymbol ℂ X X (𝟙_ 𝒞.C) = (γ * (-(q : ℂ) ^ n)⁻¹) • LinearMap.id := LinearMap.ext h₃
  rcases iso_or_swap 𝒞 i i' with ⟨⟨e⟩, ⟨f⟩⟩ | ⟨⟨e⟩, ⟨f⟩⟩
  · exact ⟨⟨h₀.1.1, rSymbol_eq_smul_id_of_iso (Iso.refl X) e h₁⟩,
      ⟨h₀.2.1.1, rSymbol_eq_smul_id_of_iso (Iso.refl X) f h₂⟩, h₀.2.2.1, h₃⟩
  · obtain ⟨e₁, e₂, e₃⟩ := h₀.unique (a' := -γ * (q : ℂ)⁻¹) (b' := γ * q)
      ⟨⟨h₀.1.1, rSymbol_eq_smul_id_of_iso (Iso.refl X) f h₂⟩,
        ⟨h₀.2.1.1, rSymbol_eq_smul_id_of_iso (Iso.refl X) e h₁⟩, h₀.2.2.1, h₃⟩
    exact (false_of_exchange hn hq₀ hγ₀ hγ e₁ e₃ e₂).elim

end General

end FurtherTheorems.SymplecticFusionRules
