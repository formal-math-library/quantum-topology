/-
The graded vector space with a line in every degree and its multiplications.
-/
import Canon.Lemmas.Links2.TwoGroupHom.GluedTensor
import Canon.Lemmas.Links2.TwoGroupHom.Pointed

/-!
# Twisted group algebras in the category of graded vector spaces

A 3-cocycle on a finite group `G` gives a homomorphism over vector spaces, and its glued category is
the category of graded vector spaces. The graded vector space with a line in every degree has a
multiplication for every function `ψ` of two elements of `G`. This file computes the products of
three factors.

* `Published2.TwoGroupHom.lines`: the graded vector space.
* `Published2.TwoGroupHom.linesMul ψ`: its multiplication.
-/

noncomputable section

namespace Published2.TwoGroupHom

open CategoryTheory MonoidalCategory TensorCat groupCohomology Glued

open scoped CategoryTheory.Prod

universe w

variable {k : Type w} [Field k] {G : Type} [Group G] {ω : G → G → G → kˣ} {hω : IsMulCocycle₃B ω}

variable (k) in
/-- The line over `k`. -/
abbrev line : (FinTensorCat.vect k).carrier :=
  𝟙_ (FinTensorCat.vect k).carrier

variable (ω hω) in
/-- The graded vector space with a line in every degree. -/
def lines : (ofCocycle ω hω).Glued := fun _ => line k

variable (k) in
/-- The identification of the tensor product of two lines with a line. -/
abbrev lineMul : line k ⊗ line k ⟶ line k :=
  (λ_ (line k)).hom

theorem lineMul_lineMul_ne_zero : lineMul k ▷ line k ≫ lineMul k ≠ 0 := by
  have : Simple (line k) := fgModuleCat_simple_field
  intro h
  exact id_nonzero (line k) ((IsIso.inv_hom_id (lineMul k ▷ line k ≫ lineMul k)).symm.trans
    ((congrArg (inv (lineMul k ▷ line k ≫ lineMul k) ≫ ·) h).trans Limits.comp_zero))

variable [Finite G] (ψ : G → G → k)

/-- The multiplication of the lines that has the coefficient `ψ g h` in the degrees `g` and `h`. -/
def linesMul : (tensor (ofCocycle ω hω)).obj (lines ω hω, lines ω hω) ⟶ lines ω hω := fun _ =>
  desc fun {g h} _ => ψ g h • lineMul k

/-- The product of three factors, with the parentheses on the left. -/
theorem ιLeft_linesMul {g h l a m : G} (p : g * h = a) (p' : a * l = m) :
    ιLeft (lines ω hω) (lines ω hω) (lines ω hω) p p' ≫
        ((tensor (ofCocycle ω hω)).map (linesMul ψ ×ₘ 𝟙 _) ≫ linesMul ψ) m =
      (ψ g h * ψ a l) • (lineMul k ▷ line k ≫ lineMul k) := by
  have h1 : ι (lines ω hω) (lines ω hω) p ≫ linesMul ψ a = ψ g h • lineMul k := ι_desc _ p
  have h2 : ι (lines ω hω) (lines ω hω) p' ≫ linesMul ψ m = ψ a l • lineMul k := ι_desc _ p'
  have h3 : (ψ g h • lineMul k) ▷ line k = ψ g h • (lineMul k ▷ line k) :=
    (tensorRight (line k)).map_smul _ _
  refine (Category.assoc _ _ _).trans ((congrArg _ (ι_map_id_assoc (linesMul ψ) _ p' _)).trans ?_)
  refine (congrArg _ (congrArg _ h2)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (((box p').flip.obj _).map_comp _ _).symm).trans ?_
  refine (congrArg (fun f => (tensorRight (line k)).map f ≫ (ψ a l • lineMul k)) h1).trans ?_
  change ((ψ g h • lineMul k) ▷ line k) ≫ (ψ a l • lineMul k) = _
  rw [h3, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The product of three factors, with the parentheses on the right. -/
theorem ιRight_linesMul {g h l b m : G} (q : h * l = b) (q' : g * b = m) :
    ιRight (lines ω hω) (lines ω hω) (lines ω hω) q q' ≫
        ((tensor (ofCocycle ω hω)).map (𝟙 _ ×ₘ linesMul ψ) ≫ linesMul ψ) m =
      (ψ h l * ψ g b) • (line k ◁ lineMul k ≫ lineMul k) := by
  have h1 : ι (lines ω hω) (lines ω hω) q ≫ linesMul ψ b = ψ h l • lineMul k := ι_desc _ q
  have h2 : ι (lines ω hω) (lines ω hω) q' ≫ linesMul ψ m = ψ g b • lineMul k := ι_desc _ q'
  have h3 : line k ◁ (ψ h l • lineMul k) = ψ h l • (line k ◁ lineMul k) :=
    (tensorLeft (line k)).map_smul _ _
  refine (Category.assoc _ _ _).trans ((congrArg _ (ι_id_map_assoc _ (linesMul ψ) q' _)).trans ?_)
  refine (congrArg _ (congrArg _ h2)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (((box q').obj _).map_comp _ _).symm).trans ?_
  refine (congrArg (fun f => (tensorLeft (line k)).map f ≫ (ψ g b • lineMul k)) h1).trans ?_
  change (line k ◁ (ψ h l • lineMul k)) ≫ (ψ g b • lineMul k) = _
  rw [h3, Linear.smul_comp, Linear.comp_smul, smul_smul]

end Published2.TwoGroupHom

end
