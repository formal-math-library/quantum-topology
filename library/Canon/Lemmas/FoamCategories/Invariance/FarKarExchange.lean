/-
Exchanging two images of idempotents.
-/
import Canon.Lemmas.Bicategory.Hcomp

/-!
# Exchanging two images of idempotents

An invertible 2-morphism `θ : f ≫ g ≅ g' ≫ f'` of a locally preadditive bicategory that commutes
with idempotents of the four 1-morphisms exchanges the composites of their images in the
idempotent completions of the categories of formal sums (`FoamCat.karExchangeIso`), naturally in
the morphisms given by 2-morphisms with which it commutes (`FoamCat.karExchangeIso_natural`).
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory Idempotents

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] {a b b' c : B}

omit [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
/-- A 2-morphism that commutes with whiskerings on either side commutes with horizontal
composites. -/
theorem hcomp₂B_comp_of_whisker {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {g' g₁' : a ⟶ b'}
    {f' f₁' : b' ⟶ c} {η : f ⟶ f₁} {κ : g ⟶ g₁} {κ' : g' ⟶ g₁'} {η' : f' ⟶ f₁'}
    {θ : f ≫ g ⟶ g' ≫ f'} {θ₁₀ : f₁ ≫ g ⟶ g' ≫ f₁'} {θ₁ : f₁ ≫ g₁ ⟶ g₁' ≫ f₁'}
    (h₁ : η ▷ g ≫ θ₁₀ = θ ≫ g' ◁ η') (h₂ : f₁ ◁ κ ≫ θ₁ = θ₁₀ ≫ κ' ▷ f₁') :
    hcomp₂B η κ ≫ θ₁ = θ ≫ hcomp₂B κ' η' := by
  simp only [hcomp₂B, Category.assoc]
  rw [h₂, reassoc_of% h₁, whisker_exchange]

section PairMap

variable {b₁ b₂ : B} {F : a ⟶ b} {G : b ⟶ c} {F' : a ⟶ b₁} {G' : b₁ ⟶ c} {F'' : a ⟶ b₂}
  {G'' : b₂ ⟶ c}

/-- The matrix with one entry between two composites of single 1-morphisms. -/
def pairMap (η : F ≫ G ⟶ F' ≫ G') :
    matComp (matOf F) (matOf G) ⟶ matComp (matOf F') (matOf G') :=
  fun _ _ => η

omit [LocallyPreadditive B] in
/-- Such matrices compose entrywise. -/
theorem pairMap_comp (η : F ≫ G ⟶ F' ≫ G') (η' : F' ≫ G' ⟶ F'' ≫ G'') :
    pairMap η ≫ pairMap η' = pairMap (η ≫ η') := by
  ext x y
  show ∑ _z : PUnit × PUnit, η ≫ η' = η ≫ η'
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]

omit [LocallyPreadditive B] in
/-- Horizontal composites of matrices with one entry have one entry. -/
theorem matCompMap_matOfMap {F₁ : a ⟶ b} {G₁ : b ⟶ c} (η : F ⟶ F₁) (κ : G ⟶ G₁) :
    matCompMap (matOfMap η) (matOfMap κ) = pairMap (hcomp₂B η κ) :=
  rfl

end PairMap

variable {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {g' g₁' : a ⟶ b'} {f' f₁' : b' ⟶ c}
  {e : f ⟶ f} {d : g ⟶ g} {d' : g' ⟶ g'} {e' : f' ⟶ f'}
  (he : e ≫ e = e) (hd : d ≫ d = d) (hd' : d' ≫ d' = d') (he' : e' ≫ e' = e')
  (θ : f ≫ g ≅ g' ≫ f') (hθe : hcomp₂B e d ≫ θ.hom = θ.hom ≫ hcomp₂B d' e')

/-- **The exchange of two images of idempotents.** -/
def karExchangeIso :
    karComp (karOfIdem f e he) (karOfIdem g d hd) ≅
      karComp (karOfIdem g' d' hd') (karOfIdem f' e' he') :=
  have hi : hcomp₂B d' e' ≫ θ.inv = θ.inv ≫ hcomp₂B e d := by
    rw [Iso.comp_inv_eq, Category.assoc, hθe, Iso.inv_hom_id_assoc]
  have hE : hcomp₂B e d ≫ hcomp₂B e d = hcomp₂B e d := by rw [← hcomp₂_comp, he, hd]
  have hE' : hcomp₂B d' e' ≫ hcomp₂B d' e' = hcomp₂B d' e' := by rw [← hcomp₂_comp, hd', he']
  { hom :=
      { f := pairMap (hcomp₂B e d ≫ θ.hom)
        comm := by
          show matCompMap (matOfMap e) (matOfMap d) ≫ _ ≫ matCompMap (matOfMap d') (matOfMap e') = _
          rw [matCompMap_matOfMap, matCompMap_matOfMap, pairMap_comp, pairMap_comp,
            Category.assoc, ← hθe, reassoc_of% hE, reassoc_of% hE] }
    inv :=
      { f := pairMap (hcomp₂B d' e' ≫ θ.inv)
        comm := by
          show matCompMap (matOfMap d') (matOfMap e') ≫ _ ≫ matCompMap (matOfMap e) (matOfMap d) = _
          rw [matCompMap_matOfMap, matCompMap_matOfMap, pairMap_comp, pairMap_comp,
            Category.assoc, ← hi, reassoc_of% hE', reassoc_of% hE'] }
    hom_inv_id := by
      refine Karoubi.hom_ext _ _ ?_
      show pairMap (hcomp₂B e d ≫ θ.hom) ≫ pairMap (hcomp₂B d' e' ≫ θ.inv) =
        matCompMap (matOfMap e) (matOfMap d)
      rw [pairMap_comp, matCompMap_matOfMap, hi, Category.assoc, Iso.hom_inv_id_assoc, hE]
    inv_hom_id := by
      refine Karoubi.hom_ext _ _ ?_
      show pairMap (hcomp₂B d' e' ≫ θ.inv) ≫ pairMap (hcomp₂B e d ≫ θ.hom) =
        matCompMap (matOfMap d') (matOfMap e')
      rw [pairMap_comp, matCompMap_matOfMap, hθe, Category.assoc, Iso.inv_hom_id_assoc, hE'] }

variable {he hd hd' he' θ hθe}
  {e₁ : f₁ ⟶ f₁} {d₁ : g₁ ⟶ g₁} {d₁' : g₁' ⟶ g₁'} {e₁' : f₁' ⟶ f₁'}
  {he₁ : e₁ ≫ e₁ = e₁} {hd₁ : d₁ ≫ d₁ = d₁} {hd₁' : d₁' ≫ d₁' = d₁'} {he₁' : e₁' ≫ e₁' = e₁'}
  {θ₁ : f₁ ≫ g₁ ≅ g₁' ≫ f₁'} {hθe₁ : hcomp₂B e₁ d₁ ≫ θ₁.hom = θ₁.hom ≫ hcomp₂B d₁' e₁'}

/-- **The exchange is natural** in morphisms given by 2-morphisms with which it commutes. -/
theorem karExchangeIso_natural {η : f ⟶ f₁} {κ : g ⟶ g₁} {κ' : g' ⟶ g₁'} {η' : f' ⟶ f₁'}
    {φ : karOfIdem f e he ⟶ karOfIdem f₁ e₁ he₁} {ψ : karOfIdem g d hd ⟶ karOfIdem g₁ d₁ hd₁}
    {ψ' : karOfIdem g' d' hd' ⟶ karOfIdem g₁' d₁' hd₁'}
    {φ' : karOfIdem f' e' he' ⟶ karOfIdem f₁' e₁' he₁'}
    (hφ : φ.f = matOfMap η) (hψ : ψ.f = matOfMap κ) (hψ' : ψ'.f = matOfMap κ')
    (hφ' : φ'.f = matOfMap η') (hηe : e ≫ η ≫ e₁ = η) (hκe : d ≫ κ ≫ d₁ = κ)
    (hnat : hcomp₂B η κ ≫ θ₁.hom = θ.hom ≫ hcomp₂B κ' η') :
    karCompMap φ ψ ≫ (karExchangeIso he₁ hd₁ hd₁' he₁' θ₁ hθe₁).hom =
      (karExchangeIso he hd hd' he' θ hθe).hom ≫ karCompMap ψ' φ' := by
  refine Karoubi.hom_ext _ _ ?_
  show matCompMap φ.f ψ.f ≫ pairMap (hcomp₂B e₁ d₁ ≫ θ₁.hom) =
    pairMap (hcomp₂B e d ≫ θ.hom) ≫ matCompMap ψ'.f φ'.f
  rw [hφ, hψ, hψ', hφ']
  change pairMap (hcomp₂B η κ) ≫ pairMap (hcomp₂B e₁ d₁ ≫ θ₁.hom) =
    pairMap (hcomp₂B e d ≫ θ.hom) ≫ pairMap (hcomp₂B κ' η')
  rw [pairMap_comp, pairMap_comp]
  have h₁ : η ≫ e₁ = η := by rw [← hηe, Category.assoc, Category.assoc, he₁]
  have h₂ : κ ≫ d₁ = κ := by rw [← hκe, Category.assoc, Category.assoc, hd₁]
  have h₃ : e ≫ η = η := by rw [← hηe, reassoc_of% he]
  have h₄ : d ≫ κ = κ := by rw [← hκe, reassoc_of% hd]
  rw [Category.assoc, ← hnat, ← Category.assoc, ← hcomp₂_comp, ← Category.assoc, ← hcomp₂_comp,
    h₁, h₂, h₃, h₄]

end FoamCat

end
