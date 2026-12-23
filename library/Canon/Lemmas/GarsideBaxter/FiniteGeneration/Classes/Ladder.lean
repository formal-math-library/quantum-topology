import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# Naturality of double and iterated connecting classes

A map of two step extensions transports the spliced class, and a map between sequences of short
exact sequences transports the iterated connecting classes.

## Main statements

* `GarsideBaxter.FiniteGeneration.comp_spliced_naturality`: one map of two step extensions.
* `GarsideBaxter.FiniteGeneration.comp_iterated_naturality`: the iterated classes.
-/

noncomputable section

universe w v u

open CategoryTheory Abelian Limits

namespace GarsideBaxter.FiniteGeneration

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞]

/-- **A map of two step extensions** transports the spliced class. -/
theorem comp_spliced_naturality {W J₀ Z J₁ Y W' J₀' Z' J₁' Y' : 𝒞}
    {f₁ : W ⟶ J₀} {g₁ : J₀ ⟶ Z} {w₁ : f₁ ≫ g₁ = 0} {f₂ : Z ⟶ J₁} {g₂ : J₁ ⟶ Y} {w₂ : f₂ ≫ g₂ = 0}
    {f₁' : W' ⟶ J₀'} {g₁' : J₀' ⟶ Z'} {w₁' : f₁' ≫ g₁' = 0} {f₂' : Z' ⟶ J₁'} {g₂' : J₁' ⟶ Y'}
    {w₂' : f₂' ≫ g₂' = 0} (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (h₁' : (ShortComplex.mk f₁' g₁' w₁').ShortExact)
    (h₂' : (ShortComplex.mk f₂' g₂' w₂').ShortExact) (a : W ⟶ W') (b₀ : J₀ ⟶ J₀') (b : Z ⟶ Z')
    (b₁ : J₁ ⟶ J₁') (c : Y ⟶ Y') (e₁ : a ≫ f₁' = f₁ ≫ b₀) (e₂ : b₀ ≫ g₁' = g₁ ≫ b)
    (e₃ : b ≫ f₂' = f₂ ≫ b₁) (e₄ : b₁ ≫ g₂' = g₂ ≫ c) :
    (h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)).comp (Ext.mk₀ a) (add_zero 2) =
      (Ext.mk₀ c).comp (h₂'.extClass.comp h₁'.extClass (rfl : 1 + 1 = 2)) (zero_add 2) := by
  have n₁ : h₁.extClass.comp (Ext.mk₀ a) (add_zero 1) =
      (Ext.mk₀ b).comp h₁'.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality h₁ h₁'
      { τ₁ := a, τ₂ := b₀, τ₃ := b, comm₁₂ := e₁, comm₂₃ := e₂ }
  have n₂ : h₂.extClass.comp (Ext.mk₀ b) (add_zero 1) =
      (Ext.mk₀ c).comp h₂'.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality h₂ h₂'
      { τ₁ := b, τ₂ := b₁, τ₃ := c, comm₁₂ := e₃, comm₂₃ := e₄ }
  rw [Ext.comp_assoc_of_third_deg_zero, n₁,
    ← Ext.comp_assoc h₂.extClass (Ext.mk₀ b) h₁'.extClass (add_zero 1) (zero_add 1) (by omega),
    n₂, Ext.comp_assoc]
  omega

variable {Z Z' : ℕ → 𝒞} (C : ∀ n, Ext.{w} (Z n) (Z 0) n) (C' : ∀ n, Ext.{w} (Z' n) (Z' 0) n)
  (E : ∀ n, Ext.{w} (Z (n + 1)) (Z n) 1) (E' : ∀ n, Ext.{w} (Z' (n + 1)) (Z' n) 1)

/-- **A map between sequences of short exact sequences** transports the iterated classes. -/
theorem comp_iterated_naturality (hC₀ : C 0 = Ext.mk₀ (𝟙 _))
    (hC : ∀ n, C (n + 1) = (E n).comp (C n) (add_comm 1 n)) (hC₀' : C' 0 = Ext.mk₀ (𝟙 _))
    (hC' : ∀ n, C' (n + 1) = (E' n).comp (C' n) (add_comm 1 n)) (φ : ∀ n, Z n ⟶ Z' n)
    (hE : ∀ n, (E n).comp (Ext.mk₀ (φ n)) (add_zero 1) =
      (Ext.mk₀ (φ (n + 1))).comp (E' n) (zero_add 1)) (n : ℕ) :
    (C n).comp (Ext.mk₀ (φ 0)) (add_zero n) = (Ext.mk₀ (φ n)).comp (C' n) (zero_add n) := by
  induction n with
  | zero => rw [hC₀, hC₀', Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  | succ n ih =>
    rw [hC, hC', Ext.comp_assoc_of_third_deg_zero, ih, ← Ext.comp_assoc (E n), hE,
      Ext.comp_assoc]
    all_goals omega

end GarsideBaxter.FiniteGeneration
