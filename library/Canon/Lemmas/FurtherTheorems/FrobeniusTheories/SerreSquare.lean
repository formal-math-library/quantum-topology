/-
The naturality 2-cell of the Serre automorphisms of the Morita bicategory on elements.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SerreNaturality
import Canon.Lemmas.Morita.SymmetricNames

/-!
# The naturality of the Serre automorphism in the Morita bicategory

In the Morita bicategory of algebras the composite that defines the Serre automorphism of `A`,
formed with bimodules `R : k ⟶ A ⊗ A'` and `E : A ⊗ A' ⟶ k`, has an element for every element of
`R` and every element of `E`. The naturality 2-cell at a bimodule `f : A ⟶ B`, pasted from seven
squares, is determined on these elements.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.serreComposite A A' R E`: the composite of seven bimodules.
* `FurtherTheorems.FrobeniusTheories.serreElt r e`: the element of it given by `r` and `e`.
* `FurtherTheorems.FrobeniusTheories.serreSquare`: the naturality 2-cell.

## Main statements

* `FurtherTheorems.FrobeniusTheories.serreSquare_apply`: its values on these elements.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct CategoryTheory.Prod

namespace FurtherTheorems.FrobeniusTheories

open MonoidalBicategory SymMonBicat

variable {k : Type u} [CommRing k]

section Paste

variable {a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ : Alg2.{u} k} {u₀ : a₀ ⟶ b₀}
    {u₁ : a₁ ⟶ b₁} {u₂ : a₂ ⟶ b₂} {u₃ : a₃ ⟶ b₃} {u₄ : a₄ ⟶ b₄} {u₅ : a₅ ⟶ b₅}
    {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃} {x₄ : a₃ ⟶ a₄} {x₅ : a₄ ⟶ a₅}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {y₄ : b₃ ⟶ b₄} {y₅ : b₄ ⟶ b₅}
    {m₀ : u₀.carrier} {m₁ : u₁.carrier} {m₂ : u₂.carrier} {m₃ : u₃.carrier} {m₄ : u₄.carrier}
    {m₅ : u₅.carrier} {p₁ : x₁.carrier} {p₂ : x₂.carrier} {p₃ : x₃.carrier} {p₄ : x₄.carrier}
    {p₅ : x₅.carrier} {q₁ : y₁.carrier} {q₂ : y₂.carrier} {q₃ : y₃.carrier} {q₄ : y₄.carrier}
    {q₅ : y₅.carrier}

/-- The value of two pasted squares, from the values of the squares. -/
theorem sqPaste2_tmul (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂)
    (h₁ : σ₁.hom (tmul u₀.str y₁.str m₀ q₁) = tmul x₁.str u₁.str p₁ m₁)
    (h₂ : σ₂.hom (tmul u₁.str y₂.str m₁ q₂) = tmul x₂.str u₂.str p₂ m₂) :
    (FullyDualPair.sqPaste2 σ₁ σ₂).hom (tmul u₀.str (y₁ ≫ y₂).str m₀ (tmul y₁.str y₂.str q₁ q₂)) =
      tmul (x₁ ≫ x₂).str u₂.str (tmul x₁.str x₂.str p₁ p₂) m₂ := by
  simp [FullyDualPair.sqPaste2, h₁, h₂]

/-- The value of three pasted squares, from the values of the squares. -/
theorem sqPaste3_tmul (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂)
    (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃)
    (h₁ : σ₁.hom (tmul u₀.str y₁.str m₀ q₁) = tmul x₁.str u₁.str p₁ m₁)
    (h₂ : σ₂.hom (tmul u₁.str y₂.str m₁ q₂) = tmul x₂.str u₂.str p₂ m₂)
    (h₃ : σ₃.hom (tmul u₂.str y₃.str m₂ q₃) = tmul x₃.str u₃.str p₃ m₃) :
    (FullyDualPair.sqPaste3 σ₁ σ₂ σ₃).hom (tmul u₀.str (y₁ ≫ y₂ ≫ y₃).str m₀
        (tmul y₁.str (y₂ ≫ y₃).str q₁ (tmul y₂.str y₃.str q₂ q₃))) =
      tmul (x₁ ≫ x₂ ≫ x₃).str u₃.str
        (tmul x₁.str (x₂ ≫ x₃).str p₁ (tmul x₂.str x₃.str p₂ p₃)) m₃ := by
  simp [FullyDualPair.sqPaste3, h₁, sqPaste2_tmul σ₂ σ₃ h₂ h₃]

/-- The value of five pasted squares, from the values of the squares. -/
theorem sqPaste5_tmul (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂)
    (σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃) (σ₄ : u₃ ≫ y₄ ≅ x₄ ≫ u₄) (σ₅ : u₄ ≫ y₅ ≅ x₅ ≫ u₅)
    (h₁ : σ₁.hom (tmul u₀.str y₁.str m₀ q₁) = tmul x₁.str u₁.str p₁ m₁)
    (h₂ : σ₂.hom (tmul u₁.str y₂.str m₁ q₂) = tmul x₂.str u₂.str p₂ m₂)
    (h₃ : σ₃.hom (tmul u₂.str y₃.str m₂ q₃) = tmul x₃.str u₃.str p₃ m₃)
    (h₄ : σ₄.hom (tmul u₃.str y₄.str m₃ q₄) = tmul x₄.str u₄.str p₄ m₄)
    (h₅ : σ₅.hom (tmul u₄.str y₅.str m₄ q₅) = tmul x₅.str u₅.str p₅ m₅) :
    (FullyDualPair.sqPaste5 σ₁ σ₂ σ₃ σ₄ σ₅).hom (tmul u₀.str (y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅).str m₀
        (tmul y₁.str (y₂ ≫ y₃ ≫ y₄ ≫ y₅).str q₁ (tmul y₂.str (y₃ ≫ y₄ ≫ y₅).str q₂
          (tmul y₃.str (y₄ ≫ y₅).str q₃ (tmul y₄.str y₅.str q₄ q₅))))) =
      tmul (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅).str u₅.str
        (tmul x₁.str (x₂ ≫ x₃ ≫ x₄ ≫ x₅).str p₁ (tmul x₂.str (x₃ ≫ x₄ ≫ x₅).str p₂
          (tmul x₃.str (x₄ ≫ x₅).str p₃ (tmul x₄.str x₅.str p₄ p₅)))) m₅ := by
  simp [FullyDualPair.sqPaste5, h₁, h₂, sqPaste3_tmul σ₃ σ₄ σ₅ h₃ h₄ h₅]

end Paste

/-! ### The factors of the Serre automorphism -/

section Factors

variable (A B C : Alg2.{u} k)

/-- The inverse right unitor `A ⟶ A ⊗ k`. -/
abbrev addUnit : A ⟶ tensorObj A (of k k) :=
  companion (B := tensorObj A (of k k)) (Algebra.TensorProduct.rid k k A.carrier).symm

/-- The inverse associator `A ⊗ (B ⊗ C) ⟶ (A ⊗ B) ⊗ C`. -/
abbrev groupLeft : tensorObj A (tensorObj B C) ⟶ tensorObj (tensorObj A B) C :=
  companion (A := tensorObj A (tensorObj B C)) (B := tensorObj (tensorObj A B) C)
    (Algebra.TensorProduct.assoc k k k A.carrier B.carrier C.carrier).symm

/-- The braiding `A ⊗ A ⟶ A ⊗ A`. -/
abbrev braid : tensorObj A A ⟶ tensorObj A A :=
  companion (A := tensorObj A A) (B := tensorObj A A)
    (Algebra.TensorProduct.comm k A.carrier A.carrier)

/-- The associator `(A ⊗ B) ⊗ C ⟶ A ⊗ (B ⊗ C)`. -/
abbrev groupRight : tensorObj (tensorObj A B) C ⟶ tensorObj A (tensorObj B C) :=
  companion (A := tensorObj (tensorObj A B) C) (B := tensorObj A (tensorObj B C))
    (Algebra.TensorProduct.assoc k k k A.carrier B.carrier C.carrier)

/-- The right unitor `A ⊗ k ⟶ A`. -/
abbrev dropUnit : tensorObj A (of k k) ⟶ A :=
  companion (A := tensorObj A (of k k)) (Algebra.TensorProduct.rid k k A.carrier)

variable {A} {A' : Alg2.{u} k}

/-- The last five factors of the composite that defines the Serre automorphism. -/
abbrev serreTail (E : tensorObj A A' ⟶ of k k) : tensorObj A (tensorObj A A') ⟶ A :=
  groupLeft A A A' ≫ tensorHom (braid A) (𝟙 A') ≫ groupRight A A A' ≫ tensorHom (𝟙 A) E ≫ dropUnit A

/-- The composite that defines the Serre automorphism of `A`, formed with `R` and `E` in place of
the right adjoint of the evaluation and of the evaluation. -/
abbrev serreComposite (R : of k k ⟶ tensorObj A A') (E : tensorObj A A' ⟶ of k k) : A ⟶ A :=
  addUnit A ≫ tensorHom (𝟙 A) R ≫ serreTail E

end Factors

variable {A B A' B' : Alg2.{u} k}

/-- The element of the composite that defines the Serre automorphism given by elements of `R`
and `E`. -/
def serreElt {R : of k k ⟶ tensorObj A A'} {E : tensorObj A A' ⟶ of k k} (r : R.carrier)
    (e : E.carrier) : (serreComposite R E).carrier :=
  tmul (addUnit A).str _ (1 : A.carrier) (tmul (tensorHom (𝟙 A) R).str _ ((1 : A.carrier) ⊗ₜ[k] r)
    (tmul (groupLeft A A A').str _ (1 : A.carrier ⊗[k] (A.carrier ⊗[k] A'.carrier))
      (tmul (tensorHom (braid A) (𝟙 A')).str _
        ((1 : A.carrier ⊗[k] A.carrier) ⊗ₜ[k] (1 : A'.carrier))
        (tmul (groupRight A A A').str _ (1 : (A.carrier ⊗[k] A.carrier) ⊗[k] A'.carrier)
          (tmul (tensorHom (𝟙 A) E).str (dropUnit A).str ((1 : A.carrier) ⊗ₜ[k] e)
            (1 : A.carrier ⊗[k] k))))))

/-! ### The seven squares -/

/-- The naturality square of the inverse right unitor. -/
abbrev addUnitSq (f : A ⟶ B) : f ≫ addUnit B ≅ addUnit A ≫ tensorHom f (𝟙 (of k k)) :=
  (symMonBicat k).monoidal.rInvNat f

theorem addUnitSq_apply (f : A ⟶ B) (n : f.carrier) :
    (addUnitSq f).hom (tmul f.str (addUnit B).str n (1 : B.carrier)) =
      tmul (addUnit A).str (tensorHom f (𝟙 (of k k))).str (1 : A.carrier) (n ⊗ₜ[k] (1 : k)) :=
  squareIso_hom_tmul_one ((right_isTransport k).symm.1 f) rfl

/-- The naturality square of the inverse associator. -/
abbrev groupLeftSq (f : A ⟶ B) (g : A' ⟶ B') :
    tensorHom f (tensorHom f g) ≫ groupLeft B B B' ≅
      groupLeft A A A' ≫ tensorHom (tensorHom f f) g :=
  (symMonBicat k).monoidal.assocInvNat f f g

theorem groupLeftSq_apply (f : A ⟶ B) (g : A' ⟶ B') (n m : f.carrier) (p : g.carrier) :
    (groupLeftSq f g).hom
        (tmul (tensorHom f (tensorHom f g)).str (groupLeft B B B').str (n ⊗ₜ[k] (m ⊗ₜ[k] p))
          (1 : B.carrier ⊗[k] (B.carrier ⊗[k] B'.carrier))) =
      tmul (groupLeft A A A').str (tensorHom (tensorHom f f) g).str
        (1 : A.carrier ⊗[k] (A.carrier ⊗[k] A'.carrier)) ((n ⊗ₜ[k] m) ⊗ₜ[k] p) :=
  squareIso_hom_tmul_one ((assoc_isTransport k).symm.1 ((f ×ₘ f) ×ₘ g)) rfl

/-- The naturality square of the braiding. -/
abbrev braidSq (f : A ⟶ B) : tensorHom f f ≫ braid B ≅ braid A ≫ tensorHom f f :=
  (symMonBicat k).symmetric.braiding.bNat f f

theorem braidSq_apply (f : A ⟶ B) (n m : f.carrier) :
    (braidSq f).hom (tmul (tensorHom f f).str (braid B).str (n ⊗ₜ[k] m)
        (1 : B.carrier ⊗[k] B.carrier)) =
      tmul (braid A).str (tensorHom f f).str (1 : A.carrier ⊗[k] A.carrier) (m ⊗ₜ[k] n) :=
  squareIso_hom_tmul_one ((braid_isTransport k).1 (f ×ₘ f)) rfl

/-- The naturality square of the associator. -/
abbrev groupRightSq (f : A ⟶ B) (g : A' ⟶ B') :
    tensorHom (tensorHom f f) g ≫ groupRight B B B' ≅
      groupRight A A A' ≫ tensorHom f (tensorHom f g) :=
  (symMonBicat k).monoidal.assocNat f f g

theorem groupRightSq_apply (f : A ⟶ B) (g : A' ⟶ B') (n m : f.carrier) (p : g.carrier) :
    (groupRightSq f g).hom
        (tmul (tensorHom (tensorHom f f) g).str (groupRight B B B').str ((n ⊗ₜ[k] m) ⊗ₜ[k] p)
          (1 : (B.carrier ⊗[k] B.carrier) ⊗[k] B'.carrier)) =
      tmul (groupRight A A A').str (tensorHom f (tensorHom f g)).str
        (1 : (A.carrier ⊗[k] A.carrier) ⊗[k] A'.carrier) (n ⊗ₜ[k] (m ⊗ₜ[k] p)) :=
  squareIso_hom_tmul_one ((assoc_isTransport k).1 ((f ×ₘ f) ×ₘ g)) rfl

/-- The naturality square of the right unitor. -/
abbrev dropUnitSq (f : A ⟶ B) : tensorHom f (𝟙 (of k k)) ≫ dropUnit B ≅ dropUnit A ≫ f :=
  (symMonBicat k).monoidal.tensorUnit.rNat f

theorem dropUnitSq_apply (f : A ⟶ B) (n : f.carrier) :
    (dropUnitSq f).hom (tmul (tensorHom f (𝟙 (of k k))).str (dropUnit B).str (n ⊗ₜ[k] (1 : k))
        (1 : B.carrier ⊗[k] k)) =
      tmul (dropUnit A).str f.str (1 : A.carrier ⊗[k] k) n :=
  squareIso_hom_tmul_one ((right_isTransport k).1 f) (one_smul k n)

section TensorSq

variable {a b a' b' c d c' d' : Alg2.{u} k} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
  {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'}

/-- The tensor product of two squares. -/
abbrev tensorSq (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    tensorHom u v ≫ tensorHom x' y' ≅ tensorHom x y ≫ tensorHom u' v' :=
  (symMonBicat k).monoidal.tensorNat σ τ

theorem tensorSq_apply (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') {m : u.carrier}
    {m' : u'.carrier} {p : x.carrier} {p' : x'.carrier} {n : v.carrier} {n' : v'.carrier}
    {q : y.carrier} {q' : y'.carrier}
    (hσ : σ.hom (tmul u.str x'.str m p') = tmul x.str u'.str p m')
    (hτ : τ.hom (tmul v.str y'.str n q') = tmul y.str v'.str q n') :
    (tensorSq σ τ).hom (tmul (tensorHom u v).str (tensorHom x' y').str (m ⊗ₜ[k] n)
        (p' ⊗ₜ[k] q')) =
      tmul (tensorHom x y).str (tensorHom u' v').str (p ⊗ₜ[k] q) (m' ⊗ₜ[k] n') := by
  show (tensorComp x u' y v').hom
    (σ.hom (tmul u.str x'.str m p') ⊗ₜ[k] τ.hom (tmul v.str y'.str n q')) = _
  rw [hσ, hτ]
  rfl

end TensorSq

theorem sqId_symm_apply (x : A ⟶ B) (m : x.carrier) :
    (FullyDualPair.sqId x).symm.hom (tmul x.str (𝟙 B : B ⟶ B).str m (1 : B.carrier)) =
      tmul (𝟙 A : A ⟶ A).str x.str (1 : A.carrier) m := by
  simp [FullyDualPair.sqId]

/-! ### The pasted square -/

section Serre

variable {R : of k k ⟶ tensorObj A A'} {E : tensorObj A A' ⟶ of k k}
  {R' : of k k ⟶ tensorObj B B'} {E' : tensorObj B B' ⟶ of k k} {f : A ⟶ B} {g : A' ⟶ B'}

/-- The naturality 2-cell of the composites that define the Serre automorphisms of `A` and `B` at
a bimodule `f : A ⟶ B`, formed with squares for `R` and `E`. -/
abbrev serreSquare (ρ : 𝟙 (of k k) ≫ R' ≅ R ≫ tensorHom f g)
    (ε : tensorHom f g ≫ E' ≅ E ≫ 𝟙 (of k k)) :
    f ≫ serreComposite R' E' ≅ serreComposite R E ≫ f :=
  FullyDualPair.sqPaste2 (addUnitSq f)
    (FullyDualPair.sqPaste2 (tensorSq (FullyDualPair.sqId f).symm ρ)
      (FullyDualPair.sqPaste5 (groupLeftSq f g) (tensorSq (braidSq f) (FullyDualPair.sqId g).symm)
        (groupRightSq f g) (tensorSq (FullyDualPair.sqId f).symm ε) (dropUnitSq f)))

theorem serreSquare_apply_of_eq (ρ : 𝟙 (of k k) ≫ R' ≅ R ≫ tensorHom f g)
    (ε : tensorHom f g ≫ E' ≅ E ≫ 𝟙 (of k k))
    {n m : f.carrier} {p : g.carrier} {r : R.carrier} {r' : R'.carrier} {e : E.carrier}
    {e' : E'.carrier}
    (hr : ρ.hom (tmul (𝟙 (of k k) : of k k ⟶ of k k).str R'.str (1 : k) r') =
      tmul R.str (tensorHom f g).str r (m ⊗ₜ[k] p))
    (he : ε.hom (tmul (tensorHom f g).str E'.str (n ⊗ₜ[k] p) e') =
      tmul E.str (𝟙 (of k k) : of k k ⟶ of k k).str e (1 : k)) :
    (serreSquare ρ ε).hom (tmul f.str (serreComposite R' E').str n (serreElt r' e')) =
      tmul (serreComposite R E).str f.str (serreElt r e) m :=
  sqPaste2_tmul _ _ (addUnitSq_apply f n)
    (sqPaste2_tmul _ _ (tensorSq_apply _ _ (sqId_symm_apply f n) hr)
      (sqPaste5_tmul _ _ _ _ _ (groupLeftSq_apply f g n m p)
        (tensorSq_apply _ _ (braidSq_apply f n m) (sqId_symm_apply g p))
        (groupRightSq_apply f g m n p)
        (tensorSq_apply _ _ (sqId_symm_apply f m) he) (dropUnitSq_apply f m)))

/-- The naturality 2-cell on elements: with `r' = ρ (r ⊗ (m ⊗ p))` and
`e = ε⁻¹ ((n ⊗ p) ⊗ e')`, it sends `n ⊗ (r', e')` to `(r, e) ⊗ m`. -/
theorem serreSquare_apply (ε : E ≅ tensorHom f g ≫ E') (ρ : R ≫ tensorHom f g ≅ R')
    (n m : f.carrier) (p : g.carrier) (r : R.carrier) (e' : E'.carrier) :
    (serreSquare (λ_ R' ≪≫ ρ.symm) (ε.symm ≪≫ (ρ_ E).symm)).hom
        (tmul f.str (serreComposite R' E').str n
          (serreElt (ρ.hom (tmul R.str (tensorHom f g).str r (m ⊗ₜ[k] p))) e')) =
      tmul (serreComposite R E).str f.str
        (serreElt r (ε.inv (tmul (tensorHom f g).str E'.str (n ⊗ₜ[k] p) e'))) m := by
  refine serreSquare_apply_of_eq _ _ (p := p) ?_ ?_
  · show ρ.inv ((λ_ R').hom (tmul (𝟙 (of k k) : of k k ⟶ of k k).str R'.str (1 : k) _)) = _
    rw [leftUnitor_hom_tmul, map_one, Module.End.one_apply, hom_inv_apply]
  · exact rightUnitor_inv_apply E _

end Serre

end FurtherTheorems.FrobeniusTheories
