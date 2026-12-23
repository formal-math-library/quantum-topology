/-
Choices of flux sectors, of identifications of their products and of associativity isomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorProduct
import Canon.TensorCat.Picard.CategoricalGroupNerve

/-!
# Sections of `BPic(C) → BAut^br(C)` over the 3-skeleton

Over the 3-skeleton of the nerve of `Aut^br(C)` the projection `BPic(C) → BAut^br(C)` has sections:
they choose a flux sector for each autoequivalence, identifications of the products of sectors, and
associativity isomorphisms between these.

* `FurtherTheory.FourthInvariant.AutSectors C`: the flux sectors of all braided autoequivalences.
* `FurtherTheory.FourthInvariant.AutSectors.Identifications S`: identifications of their products.
* `FurtherTheory.FourthInvariant.AutSectors.Identifications.Associators t`: associativity
  isomorphisms of these.
* `FurtherTheory.FourthInvariant.AutSectors.IsPhase a x z`: on the 4-simplex `x` the pentagon of the
  associativity isomorphisms `a` fails by the phase `z`.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier]

variable (C) in
/-- The flux sectors of all braided autoequivalences of `C`: for each `F` an invertible module
category `M_F` that corresponds to it. -/
abbrev AutSectors :=
  SectorFamily (Discrete.functor fun F : BraidedAutGroupoid k C.carrier => F)

namespace AutSectors

variable (S : AutSectors C)

/-- **Identifications** `M_F ⊠_C M_{F'} ≃ M_{F''}` of the products of flux sectors, one for each
isomorphism `e : F ∘ F' ≅ F''`: products of module categories that carry the isomorphisms
`b ⊙ m ≅ F(b) ⊙ m` of the sectors of `F` and `F'`, through `e`, to those of the sector of `F''`. -/
def Identifications :=
  { t : ∀ ⦃F F' F'' : BraidedAutGroupoid k C.carrier⦄, (F ⊗ F' ⟶ F'') →
      FinBimodCat.Composite (S.module F).revBimod (S.module F').revBimod (S.module F'').revBimod //
    ∀ ⦃F F' F'' : BraidedAutGroupoid k C.carrier⦄ (e : F ⊗ F' ⟶ F''),
      @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ (t e) ∧
        S.Carries (i := F) (j := F') (l := F'') (t e) e }

variable {S} (t : S.Identifications)

/-- Associativity isomorphisms of the identifications, over the tetrahedra of the nerve. -/
abbrev Identifications.Associators :=
  ∀ ⦃A B D AB BD X : BraidedAutGroupoid k C.carrier⦄ (p : A ⊗ B ⟶ AB) (q : B ⊗ D ⟶ BD)
    (p' : AB ⊗ D ⟶ X) (q' : A ⊗ BD ⟶ X), p ▷ D ≫ p' = (α_ A B D).hom ≫ A ◁ q ≫ q' →
      BimodClass.AssocIso (t.1 p) (t.1 p') (t.1 q) (t.1 q')

variable {t} (a : t.Associators)

/-- The pentagon of associativity isomorphisms on a 4-simplex fails by the **phase** `z`: the
composite along the outer bracketings is `z` times that through the inner one. -/
def IsPhase (x : Simplex (BraidedAutGroupoid k C.carrier) (Fin 5)) (z : kˣ) : Prop :=
  ∀ (h₁ : (0 : Fin 5) ≤ 1) (h₂ : (1 : Fin 5) ≤ 2) (h₃ : (2 : Fin 5) ≤ 3) (h₄ : (3 : Fin 5) ≤ 4)
    (b₁ : (S.module (x.edge 0 1 h₁)).revBimod.carrier)
    (b₂ : (S.module (x.edge 1 2 h₂)).revBimod.carrier)
    (b₃ : (S.module (x.edge 2 3 h₃)).revBimod.carrier)
    (b₄ : (S.module (x.edge 3 4 h₄)).revBimod.carrier),
    ((a _ _ _ _ (x.triangle_assoc (h₁.trans h₂) h₃ h₄)).iso
          (((t.1 (x.triangle h₁ h₂)).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
        ((a _ _ _ _ (x.triangle_assoc h₁ h₂ (h₃.trans h₄))).iso b₁ b₂
          (((t.1 (x.triangle h₃ h₄)).functor.functor.obj b₃).obj b₄)).hom =
      (z : k) •
        (((t.1 (x.triangle ((h₁.trans h₂).trans h₃) h₄)).functor.functor.map
            ((a _ _ _ _ (x.triangle_assoc h₁ h₂ h₃)).iso b₁ b₂ b₃).hom).app b₄ ≫
          ((a _ _ _ _ (x.triangle_assoc h₁ (h₂.trans h₃) h₄)).iso b₁
            (((t.1 (x.triangle h₂ h₃)).functor.functor.obj b₂).obj b₃) b₄).hom ≫
            ((t.1 (x.triangle h₁ ((h₂.trans h₃).trans h₄))).functor.functor.obj b₁).map
              ((a _ _ _ _ (x.triangle_assoc h₂ h₃ h₄)).iso b₂ b₃ b₄).hom)

end AutSectors

end FurtherTheory.FourthInvariant

end
