import Canon.Lemmas.LanglandsTheory.Family.HomotopyColours

/-!
# Naturality of the isomorphisms of cylinders

Functors between two situations in which functors agree after an equivalence carry the
isomorphism of the first to that of the second.

## Main results

* `LanglandsTheory.Hecke.map_factorsIso_natural`
-/

open CategoryTheory LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {A C D T A' C' D' T' : Type*} [Category* A] [Category* C] [Category* D] [Category* T]
  [Category* A'] [Category* C'] [Category* D'] [Category* T'] {F : C ⥤ D} [F.IsEquivalence]
  {G G' : D ⥤ T} {F' : C' ⥤ D'} [F'.IsEquivalence] {H H' : D' ⥤ T'} (h : F ⋙ G = F ⋙ G')
  (h' : F' ⋙ H = F' ⋙ H') {S : D ⥤ D'} {V : T ⥤ T'}

variable {R : A ⥤ D} {R' : A' ⥤ D'} {U U₁ : A ⥤ T} {U' U₁' : A' ⥤ T'} {S₂ : A ⥤ A'}

/-- The same for composites with one functor into the middle. -/
theorem map_factorsIso_natural {S₁ : C ⥤ C'} (eF : F ⋙ S = S₁ ⋙ F') (e : G ⋙ V = S ⋙ H)
    (e' : G' ⋙ V = S ⋙ H') (eR : R ⋙ S = S₂ ⋙ R') (hU : R ⋙ G = U) (hU₁ : R ⋙ G' = U₁)
    (hU' : R' ⋙ H = U') (hU₁' : R' ⋙ H' = U₁') (τ : U ≅ U₁)
    (hτ : τ = factorsIso F R h hU hU₁) (τ' : U' ≅ U₁')
    (hτ' : τ' = factorsIso F' R' h' hU' hU₁') (Z : A)
    (p : V.obj (U.obj Z) = U'.obj (S₂.obj Z)) (q : U₁'.obj (S₂.obj Z) = V.obj (U₁.obj Z)) :
    V.map (τ.hom.app Z) = eqToHom p ≫ τ'.hom.app (S₂.obj Z) ≫ eqToHom q := by
  subst hτ hτ' hU hU₁ hU' hU₁'
  have key : ∀ {W : D'} (eW : S.obj (R.obj Z) = W),
      V.map ((isoOfCompEq F h).hom.app (R.obj Z)) =
        eqToHom ((Functor.congr_obj e _).trans (congrArg H.obj eW)) ≫
          (isoOfCompEq F' h').hom.app W ≫
            eqToHom ((congrArg H'.obj eW.symm).trans (Functor.congr_obj e' _).symm) := by
    rintro W rfl
    exact map_isoOfCompEq_square F F' V S S₁ h h' eF e e' _
  simpa [factorsIso] using key (Functor.congr_obj eR Z)

variable {X X₁ : Type*} [Category* X] [Category* X₁] {X' X₁' : Type*} [Category* X'] [Category* X₁']

/-- The same for the components between values of composite functors. -/
theorem map_comp_factorsIso_natural {P : A ⥤ X} {L : X ⥤ T} {P₁ : A ⥤ X₁} {L₁ : X₁ ⥤ T}
    {P' : A' ⥤ X'} {L' : X' ⥤ T'} {P₁' : A' ⥤ X₁'} {L₁' : X₁' ⥤ T'} {S₁ : C ⥤ C'}
    (eF : F ⋙ S = S₁ ⋙ F') (e : G ⋙ V = S ⋙ H) (e' : G' ⋙ V = S ⋙ H')
    (eR : R ⋙ S = S₂ ⋙ R') (hU : R ⋙ G = P ⋙ L) (hU₁ : R ⋙ G' = P₁ ⋙ L₁)
    (hU' : R' ⋙ H = P' ⋙ L') (hU₁' : R' ⋙ H' = P₁' ⋙ L₁') (τ : P ⋙ L ≅ P₁ ⋙ L₁)
    (hτ : τ = factorsIso F R h hU hU₁) (τ' : P' ⋙ L' ≅ P₁' ⋙ L₁')
    (hτ' : τ' = factorsIso F' R' h' hU' hU₁') (Z : A)
    (c : L.obj (P.obj Z) ⟶ L₁.obj (P₁.obj Z)) (hc : c = τ.hom.app Z)
    (c' : L'.obj (P'.obj (S₂.obj Z)) ⟶ L₁'.obj (P₁'.obj (S₂.obj Z)))
    (hc' : c' = τ'.hom.app (S₂.obj Z))
    (p : V.obj (L.obj (P.obj Z)) = L'.obj (P'.obj (S₂.obj Z)))
    (q : L₁'.obj (P₁'.obj (S₂.obj Z)) = V.obj (L₁.obj (P₁.obj Z))) :
    V.map c = eqToHom p ≫ c' ≫ eqToHom q := by
  subst hc hc'
  exact map_factorsIso_natural h h' eF e e' eR hU hU₁ hU' hU₁' τ hτ τ' hτ' Z p q

end LanglandsTheory.Hecke
