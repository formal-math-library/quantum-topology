/-
The co-Poisson bracket of a bimonoid that is cocommutative modulo a scalar.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Reduction
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Structures

/-!
# The co-Poisson bracket of a deformed cocommutative bimonoid

Let `B` be a bimonoid in a linear symmetric monoidal category on whose morphisms `h` is a
nonzerodivisor, and suppose that `Δ ≫ β - Δ = h • d`.  Then the class of `d` modulo `h` is a
co-Poisson bracket on the cocommutative bimonoid `B` modulo `h`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Reduction.coPoissonObj`: the co-Poisson bracket.

## Main results

* `FurtherTheorems.EtingofKazhdan.Reduction.isCommComonObj`: cocommutativity modulo `h`.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace FurtherTheorems.EtingofKazhdan

section Comonoid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {B : C}
  [ComonObj B]

/-- The opposite comultiplication followed by the comultiplication of the second factor is a
permutation of the comultiplication with three factors. -/
@[reassoc]
theorem comul_braiding_whiskerLeft :
    Δ[B] ≫ (β_ B B).hom ≫ B ◁ Δ[B] =
      Δ[B] ≫ B ◁ Δ[B] ≫ B ◁ (β_ B B).hom ≫ swapLeft B B B := by
  rw [← BraidedCategory.braiding_naturality_left, ComonObj.comul_assoc_assoc]
  simp [swapLeft]

/-- The opposite comultiplication followed by the comultiplication of the first factor is a
permutation of the comultiplication with three factors. -/
@[reassoc]
theorem comul_braiding_whiskerRight :
    Δ[B] ≫ (β_ B B).hom ≫ Δ[B] ▷ B ≫ (α_ B B B).hom =
      Δ[B] ≫ B ◁ Δ[B] ≫ swapLeft B B B ≫ B ◁ (β_ B B).hom := by
  rw [← BraidedCategory.braiding_naturality_right_assoc]
  simp [swapLeft]

omit [ComonObj B] in
/-- The exchanges of neighbours among three factors satisfy the braid relation. -/
@[reassoc]
theorem swapLeft_braid :
    swapLeft B B B ≫ B ◁ (β_ B B).hom ≫ swapLeft B B B =
      B ◁ (β_ B B).hom ≫ swapLeft B B B ≫ B ◁ (β_ B B).hom := by
  simpa [swapLeft] using BraidedCategory.yang_baxter B B B

end Comonoid

/-- A bimonoid that is cocommutative up to a multiple of `h` is cocommutative modulo `h`. -/
theorem Reduction.isCommComonObj {R : Type w} [CommRing R] {h : R} {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
    [BraidedCategory C] {B : C} [ComonObj B] {d : B ⟶ B ⊗ B}
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) : IsCommComonObj (⟨B⟩ : Reduction h C) where
  comul_comm := Reduction.red_eq_iff.2 ⟨d, by rw [hd]; abel⟩

variable {R : Type w} [CommRing R] {h : R} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [MonoidalCategory C] [SymmetricCategory C] {B : C} {d : B ⟶ B ⊗ B}

/-- The difference of the two comultiplications, divided by `h`, is antisymmetric. -/
theorem cobracket_symm_of_smul [ComonObj B] (hreg : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) : d ≫ (β_ B B).hom = -d := by
  rw [← sub_eq_zero, sub_neg_eq_add]
  apply hreg
  rw [smul_add, ← Linear.smul_comp, hd, Preadditive.sub_comp, Category.assoc,
    SymmetricCategory.symmetry, Category.comp_id]
  abel

variable [MonoidalPreadditive C] [MonoidalLinear R C]

/-- The difference of the two comultiplications, divided by `h`, satisfies the co-Jacobi
identity. -/
theorem cobracket_coleibniz_of_smul [ComonObj B]
    (hreg : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    d ≫ B ◁ d = d ≫ d ▷ B ≫ (α_ B B B).hom + d ≫ B ◁ d ≫ swapLeft B B B := by
  have h1 : h • h • (d ≫ B ◁ d) =
      Δ[B] ≫ B ◁ Δ[B] ≫ (B ◁ (β_ B B).hom ≫ swapLeft B B B ≫ B ◁ (β_ B B).hom -
        B ◁ (β_ B B).hom ≫ swapLeft B B B - B ◁ (β_ B B).hom + 𝟙 _) := by
    have e' : h • h • (d ≫ B ◁ d) = (h • d) ≫ B ◁ (h • d) := by simp
    rw [e', hd]
    simp only [Bimod.whiskerLeft_sub', Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.comp_add, whiskerLeft_comp, Category.assoc, comul_braiding_whiskerLeft_assoc,
      comul_braiding_whiskerLeft, Category.comp_id]
    abel
  have h2 : h • h • (d ≫ d ▷ B ≫ (α_ B B B).hom) =
      Δ[B] ≫ B ◁ Δ[B] ≫ (swapLeft B B B ≫ B ◁ (β_ B B).hom ≫ swapLeft B B B -
        swapLeft B B B ≫ B ◁ (β_ B B).hom - swapLeft B B B + 𝟙 _) := by
    have e : ∀ {Z : C} (f : Z ⟶ B ⊗ B), f ≫ (Δ[B] ≫ (β_ B B).hom - Δ[B]) ▷ B ≫ (α_ B B B).hom =
        f ≫ Δ[B] ▷ B ≫ (α_ B B B).hom ≫ (swapLeft B B B - 𝟙 _) := by
      intro Z f
      simp [Bimod.sub_whiskerRight', swapLeft]
    have e' : h • h • (d ≫ d ▷ B ≫ (α_ B B B).hom) =
        (h • d) ≫ (h • d) ▷ B ≫ (α_ B B B).hom := by simp
    rw [e', hd, e]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add,
      Category.assoc, comul_braiding_whiskerRight_assoc, comul_braiding_whiskerRight,
      Category.comp_id, ← ComonObj.comul_assoc_assoc, ← ComonObj.comul_assoc]
    abel
  have h3 : h • h • (d ≫ B ◁ d ≫ swapLeft B B B) = (h • h • (d ≫ B ◁ d)) ≫ swapLeft B B B := by
    rw [Linear.smul_comp, Linear.smul_comp, Category.assoc]
  rw [← sub_eq_zero]
  apply hreg
  apply hreg
  rw [smul_sub, smul_sub, smul_add, smul_add, h2, h3, h1]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, Category.comp_id, ← swapLeft_braid, swapLeft_swapLeft]
  abel

/-- The difference of the two comultiplications, divided by `h`, is a coderivation in its second
factor. -/
theorem cobracket_comul_of_smul [ComonObj B]
    (hreg : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    d ≫ B ◁ Δ[B] = Δ[B] ≫ d ▷ B ≫ (α_ B B B).hom + Δ[B] ≫ B ◁ d ≫ swapLeft B B B := by
  have h1 : h • (d ≫ B ◁ Δ[B]) = (h • d) ≫ B ◁ Δ[B] := by simp
  have h2 : h • (Δ[B] ≫ d ▷ B ≫ (α_ B B B).hom) = Δ[B] ≫ (h • d) ▷ B ≫ (α_ B B B).hom := by simp
  have h3 : h • (Δ[B] ≫ B ◁ d ≫ swapLeft B B B) = Δ[B] ≫ B ◁ (h • d) ≫ swapLeft B B B := by simp
  have h4 : Δ[B] ≫ Δ[B] ▷ B ≫ (β_ B B).hom ▷ B ≫ (α_ B B B).hom =
      Δ[B] ≫ B ◁ Δ[B] ≫ swapLeft B B B := by
    rw [ComonObj.comul_assoc_assoc]
    simp [swapLeft]
  rw [← sub_eq_zero]
  apply hreg
  rw [smul_sub, smul_add, h1, h2, h3, hd]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Bimod.whiskerLeft_sub',
    Bimod.sub_whiskerRight', Category.assoc, comul_braiding_whiskerLeft, comp_whiskerRight,
    whiskerLeft_comp, h4, ComonObj.comul_assoc]
  abel

/-- The difference of the two comultiplications, divided by `h`, is a derivation up to a multiple
of `h`. -/
theorem mul_cobracket_of_smul [BimonObj B]
    (hreg : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    μ[B] ≫ d = (d ⊗ₘ Δ[B] + Δ[B] ⊗ₘ d + h • (d ⊗ₘ d)) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) := by
  have h1 : μ[B] ≫ Δ[B] ≫ (β_ B B).hom =
      ((Δ[B] ≫ (β_ B B).hom) ⊗ₘ (Δ[B] ≫ (β_ B B).hom)) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) := by
    rw [BimonObj.mul_comul_assoc, BraidedCategory.braiding_naturality,
      SymmetricCategory.tensorμ_braid_swap_assoc, tensorHom_comp_tensorHom_assoc]
  have h2 : Δ[B] ≫ (β_ B B).hom = h • d + Δ[B] := by rw [hd, sub_add_cancel]
  rw [← sub_eq_zero]
  apply hreg
  have h3 : h • (μ[B] ≫ d) = μ[B] ≫ (h • d) := by simp
  rw [smul_sub, h3, hd, Preadditive.comp_sub, h1, h2, BimonObj.mul_comul]
  simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, smul_add]
  abel

/-- The co-Poisson bracket modulo `h`. -/
@[instance_reducible]
def Reduction.coPoissonObj [BimonObj B] (hreg : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) : CoPoissonObj (⟨B⟩ : Reduction h C) where
  cobracket := Reduction.red h d
  cobracket_symm := congrArg (Reduction.red h) (cobracket_symm_of_smul hreg hd)
  coleibniz := congrArg (Reduction.red h) (cobracket_coleibniz_of_smul hreg hd)
  cobracket_comul := congrArg (Reduction.red h) (cobracket_comul_of_smul hreg hd)
  mul_cobracket := by
    refine (congrArg (Reduction.red h) (mul_cobracket_of_smul hreg hd)).trans ?_
    simp only [Reduction.red_comp, Reduction.red_add, Reduction.red_tensorHom,
      Reduction.red_smul_self, add_zero]
    rfl

end FurtherTheorems.EtingofKazhdan
