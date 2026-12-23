/-
Categorifications whose eigenvalues are in one orbit of sign and inversion.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ParityTwist
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Reverse
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.BraidedEquivalence

/-!
# Tensor equivalence along the orbit of sign and inversion

Reversing the braiding and negating it on odd objects keep the tensor category. So, where the
eigenvalues decide the braided category, they decide the tensor category up to this orbit.

* `TubaWenzl.BraidedCategorification.hasEigenvalues_reverse`,
  `TubaWenzl.BraidedCategorification.hasEigenvalues_negate`: the eigenvalues of the two changes.
* `TubaWenzl.isTensorEquivalent_of_orbit`: eigenvalues in one orbit give tensor equivalent
  categories.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe w' w v u

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}

namespace BraidedCategorification

variable (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- The eigenvalues of the reversed braiding are the inverses. -/
theorem hasEigenvalues_reverse {X Y Z : 𝒞.C} {a b c : k} (h : HasEigenvalues X Y Z a b c) :
    HasEigenvalues (C := 𝒞.reverse.C) X Y Z a⁻¹ b⁻¹ c⁻¹ :=
  ⟨⟨h.1.1, (𝒞.rSymbol_reverse_iff X Y _).2 (by rw [inv_inv]; exact h.1.2)⟩,
    ⟨h.2.1.1, (𝒞.rSymbol_reverse_iff X Z _).2 (by rw [inv_inv]; exact h.2.1.2)⟩,
    h.2.2.1, (𝒞.rSymbol_reverse_iff X (𝟙_ 𝒞.C) _).2 (by rw [inv_inv]; exact h.2.2.2)⟩

/-- The eigenvalues of the negated braiding on an odd object are the negatives. -/
theorem hasEigenvalues_negate (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C) {X Y Z : 𝒞.C}
    {a b c : k} (hX : γ.component (Multiplicative.ofAdd 1) X) (h : HasEigenvalues X Y Z a b c) :
    HasEigenvalues (C := (𝒞.negate γ).C) X Y Z (-a) (-b) (-c) :=
  ⟨⟨h.1.1, (𝒞.rSymbol_negate_iff γ X Y hX a).2 h.1.2⟩,
    ⟨h.2.1.1, (𝒞.rSymbol_negate_iff γ X Z hX b).2 h.2.1.2⟩,
    h.2.2.1, (𝒞.rSymbol_negate_iff γ X (𝟙_ 𝒞.C) hX c).2 h.2.2.2⟩

end BraidedCategorification

omit [IsAlgClosed k] in
/-- A braided equivalence is a tensor equivalence. -/
theorem isTensorEquivalent_of_isBraidedEquivalence {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Braided] (h : IsBraidedEquivalence k F) : IsTensorEquivalent k C D :=
  ⟨F, inferInstance, h.1, h.2⟩

/-- **Eigenvalues in one orbit give tensor equivalent categories**, when equal eigenvalues
give braided equivalent ones and the categorifications have a parity in which the generating
object is odd. -/
theorem isTensorEquivalent_of_orbit {x : A × A × A}
    (hequiv : ∀ (𝒞 : BraidedCategorification.{w', w, v, u} k B) (X Y Z : 𝒞.C)
      (𝒞' : BraidedCategorification.{w', w, v, u} k B) (X' Y' Z' : 𝒞'.C) (a b c : k),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk Y' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk Z') →
      HasEigenvalues X Y Z a b c → HasEigenvalues X' Y' Z' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence k F)
    (hodd : ∀ (𝒞 : BraidedCategorification.{w', w, v, u} k B) (X : 𝒞.C),
      𝒞.iso.1 x.1 = GrothendieckRing.mk X →
      ∃ γ : Grading (Multiplicative (ZMod 2)) 𝒞.C, γ.component (Multiplicative.ofAdd 1) X)
    {𝒞 : BraidedCategorification.{w', w, v, u} k B} {X Y Z : 𝒞.C}
    {𝒞' : BraidedCategorification.{w', w, v, u} k B} {X' Y' Z' : 𝒞'.C} {a b c a' b' c' : k}
    (hm : 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z)
    (hm' : 𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk Y' ∧
      𝒞'.iso.1 x.2.2 = GrothendieckRing.mk Z')
    (he : HasEigenvalues X Y Z a b c) (he' : HasEigenvalues X' Y' Z' a' b' c')
    (horb : a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
      a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹) :
    IsTensorEquivalent k 𝒞.C 𝒞'.C := by
  rcases horb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨F, _, hF⟩ := hequiv 𝒞 X Y Z 𝒞' X' Y' Z' _ _ _ hm hm' he he'
    exact isTensorEquivalent_of_isBraidedEquivalence F hF
  · obtain ⟨F, _, hF⟩ := hequiv 𝒞.reverse X Y Z 𝒞' X' Y' Z' _ _ _ hm hm'
      (𝒞.hasEigenvalues_reverse he) he'
    exact 𝒞.isTensorEquivalent_reverse.trans (isTensorEquivalent_of_isBraidedEquivalence F hF)
  · obtain ⟨γ, hγ⟩ := hodd 𝒞 X hm.1
    obtain ⟨F, _, hF⟩ := hequiv (𝒞.negate γ) X Y Z 𝒞' X' Y' Z' _ _ _ hm hm'
      (𝒞.hasEigenvalues_negate γ hγ he) he'
    exact (𝒞.isTensorEquivalent_negate γ).trans (isTensorEquivalent_of_isBraidedEquivalence F hF)
  · obtain ⟨γ, hγ⟩ := hodd 𝒞.reverse X hm.1
    obtain ⟨F, _, hF⟩ := hequiv (𝒞.reverse.negate γ) X Y Z 𝒞' X' Y' Z' _ _ _ hm hm'
      (𝒞.reverse.hasEigenvalues_negate γ hγ (𝒞.hasEigenvalues_reverse he)) he'
    exact (𝒞.isTensorEquivalent_reverse.trans (𝒞.reverse.isTensorEquivalent_negate γ)).trans
      (isTensorEquivalent_of_isBraidedEquivalence F hF)

end TubaWenzl
