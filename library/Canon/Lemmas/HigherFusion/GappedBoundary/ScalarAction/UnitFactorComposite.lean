/-
Composition of morphisms over a section with a prescribed factor at the unit.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.UnitFactor

/-!
# Composition and products with a factor at the unit, abstractly

Categories of witnesses `W`, `K_W` and `T` sit over the two short sides and the composite of the
categories of `Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.UnitFactor`, compatibly with
the section and its retractions. If a witness of `T` with trivial second side has as composite a
conjugate of its first side, composing with a fixed second side takes products to products.

* `HigherFusion.exists_unitFactor_composite`: the statement.
-/

open CategoryTheory

namespace HigherFusion

variable {H₂ H₀ H₁ K₂ K₀ K₁ S V W KW T R : Type*} [Category H₂] [Category H₀] [Category H₁]
  [Category K₂] [Category K₀] [Category K₁] [Category S] [Category V] [Category W] [Category KW]
  [Category T] [Category R]
  {d₂ : W ⥤ H₂} {d₀ : W ⥤ H₀} {d₁ : W ⥤ H₁} {D₂ : KW ⥤ K₂} {D₀ : KW ⥤ K₀} {D₁ : KW ⥤ K₁}
  {I₂ : H₂ ⥤ K₂} {I₀ : H₀ ⥤ K₀} {I₁ : H₁ ⥤ K₁} {IW : W ⥤ KW}
  {P₂ Q₂ : K₂ ⥤ H₂} {P₀ Q₀ : K₀ ⥤ H₀} {P₁ Q₁ : K₁ ⥤ H₁} {PW QW : KW ⥤ W}
  {F₂ : K₂ ⥤ S} {F₀ : K₀ ⥤ S} {F₁ : K₁ ⥤ S} {FW : KW ⥤ T}
  {Z₂ : H₂ ⥤ V} {Z₀ : H₀ ⥤ V} {Z₁ : H₁ ⥤ V} {ZW : W ⥤ R}
  {U : V ⥤ S} {UW : R ⥤ T} {τ₂ τ₀ τ₁ : T ⥤ S} {ρ₂ ρ₀ ρ₁ : R ⥤ V}

/-- Composition with a fixed second side takes products to products. -/
theorem exists_unitFactor_composite [(D₂.prod' D₀).Full] [(d₂.prod' d₀).Faithful]
    (hV : ∀ v w : V, Subsingleton (v ⟶ w))
    (sI₂ : IW ⋙ D₂ = d₂ ⋙ I₂) (sI₀ : IW ⋙ D₀ = d₀ ⋙ I₀) (sI₁ : IW ⋙ D₁ = d₁ ⋙ I₁)
    (hP₂ : I₂ ⋙ P₂ = 𝟭 H₂) (hP₀ : I₀ ⋙ P₀ = 𝟭 H₀) (hP₁ : I₁ ⋙ P₁ = 𝟭 H₁)
    (hPW : IW ⋙ PW = 𝟭 W) (sP₂ : PW ⋙ d₂ = D₂ ⋙ P₂) (sP₀ : PW ⋙ d₀ = D₀ ⋙ P₀)
    (sP₁ : PW ⋙ d₁ = D₁ ⋙ P₁)
    (hQ₂ : I₂ ⋙ Q₂ = 𝟭 H₂) (hQ₀ : I₀ ⋙ Q₀ = 𝟭 H₀) (hQ₁ : I₁ ⋙ Q₁ = 𝟭 H₁)
    (hQW : IW ⋙ QW = 𝟭 W) (sQ₂ : QW ⋙ d₂ = D₂ ⋙ Q₂) (sQ₀ : QW ⋙ d₀ = D₀ ⋙ Q₀)
    (sQ₁ : QW ⋙ d₁ = D₁ ⋙ Q₁)
    (hF₂ : I₂ ⋙ F₂ = Z₂ ⋙ U) (hF₀ : I₀ ⋙ F₀ = Z₀ ⋙ U) (hF₁ : I₁ ⋙ F₁ = Z₁ ⋙ U)
    (hFW : IW ⋙ FW = ZW ⋙ UW) (sF₂ : FW ⋙ τ₂ = D₂ ⋙ F₂) (sF₀ : FW ⋙ τ₀ = D₀ ⋙ F₀)
    (sF₁ : FW ⋙ τ₁ = D₁ ⋙ F₁)
    (sZ₂ : ZW ⋙ ρ₂ = d₂ ⋙ Z₂) (sZ₁ : ZW ⋙ ρ₁ = d₁ ⋙ Z₁)
    (sU₂ : UW ⋙ τ₂ = ρ₂ ⋙ U) (sU₀ : UW ⋙ τ₀ = ρ₀ ⋙ U) (sU₁ : UW ⋙ τ₁ = ρ₁ ⋙ U)
    (sZ₀ : ZW ⋙ ρ₀ = d₀ ⋙ Z₀)
    (conj : ∀ {p q : R} (M : UW.obj p ⟶ UW.obj q) (r : p ⟶ q) {A : S} (φ : A ⟶ A)
      (i : τ₂.obj (UW.obj p) ≅ A),
      τ₂.map M = (i.hom ≫ φ ≫ i.inv) ≫ τ₂.map (UW.map r) →
        τ₀.map M = τ₀.map (UW.map r) → ∃ i' : τ₁.obj (UW.obj p) ≅ A,
          τ₁.map M = (i'.hom ≫ φ ≫ i'.inv) ≫ τ₁.map (UW.map r))
    {p q : W} (v v' : p ⟶ q) (h₀ : d₀.map v = d₀.map v') {a : S} {φ : a ⟶ a}
    {t : I₂.obj (d₂.obj p) ⟶ I₂.obj (d₂.obj q)}
    (ht : P₂.map t = eqToHom (Functor.congr_obj hP₂ _) ≫ d₂.map v ≫
      eqToHom (Functor.congr_obj hP₂ _).symm)
    (ht' : Q₂.map t = eqToHom (Functor.congr_obj hQ₂ _) ≫ d₂.map v' ≫
      eqToHom (Functor.congr_obj hQ₂ _).symm)
    {ρ : Z₂.obj (d₂.obj p) ⟶ Z₂.obj (d₂.obj q)} {i : U.obj (Z₂.obj (d₂.obj p)) ≅ a}
    (hs : F₂.map t = eqToHom (Functor.congr_obj hF₂ _) ≫ (i.hom ≫ φ ≫ i.inv) ≫ U.map ρ ≫
      eqToHom (Functor.congr_obj hF₂ _).symm) :
    ∃ t' : I₁.obj (d₁.obj p) ⟶ I₁.obj (d₁.obj q),
      P₁.map t' = eqToHom (Functor.congr_obj hP₁ _) ≫ d₁.map v ≫
          eqToHom (Functor.congr_obj hP₁ _).symm ∧
        Q₁.map t' = eqToHom (Functor.congr_obj hQ₁ _) ≫ d₁.map v' ≫
          eqToHom (Functor.congr_obj hQ₁ _).symm ∧
        ∃ (ρ' : Z₁.obj (d₁.obj p) ⟶ Z₁.obj (d₁.obj q)) (i' : U.obj (Z₁.obj (d₁.obj p)) ≅ a),
          F₁.map t' = eqToHom (Functor.congr_obj hF₁ _) ≫ (i'.hom ≫ φ ≫ i'.inv) ≫ U.map ρ' ≫
            eqToHom (Functor.congr_obj hF₁ _).symm := by
  obtain ⟨u, hu⟩ := (D₂.prod' D₀).map_surjective (X := IW.obj p) (Y := IW.obj q)
    ((eqToHom (Functor.congr_obj sI₂ p) ≫ t ≫ eqToHom (Functor.congr_obj sI₂ q).symm,
      eqToHom (Functor.congr_obj sI₀ p) ≫ I₀.map (d₀.map v) ≫
        eqToHom (Functor.congr_obj sI₀ q).symm))
  have u₂ : D₂.map u = _ := congrArg Prod.fst hu
  have u₀ : D₀.map u = _ := congrArg Prod.snd hu
  have cP : PW.map u = eqToHom (Functor.congr_obj hPW p) ≫ v ≫
      eqToHom (Functor.congr_obj hPW q).symm := by
    apply (d₂.prod' d₀).map_injective
    have a₂ := Functor.congr_hom sP₂ u
    have a₀ := Functor.congr_hom sP₀ u
    have b₀ := Functor.congr_hom hP₀ (d₀.map v)
    simp only [Functor.comp_map, Functor.id_map] at a₂ a₀ b₀
    refine Prod.ext ?_ ?_
    · change d₂.map _ = d₂.map _
      simp [a₂, u₂, ht, eqToHom_map]
    · change d₀.map _ = d₀.map _
      simp [a₀, u₀, b₀, eqToHom_map]
  have cQ : QW.map u = eqToHom (Functor.congr_obj hQW p) ≫ v' ≫
      eqToHom (Functor.congr_obj hQW q).symm := by
    apply (d₂.prod' d₀).map_injective
    have a₂ := Functor.congr_hom sQ₂ u
    have a₀ := Functor.congr_hom sQ₀ u
    have b₀ := Functor.congr_hom hQ₀ (d₀.map v)
    simp only [Functor.comp_map, Functor.id_map] at a₂ a₀ b₀
    refine Prod.ext ?_ ?_
    · change d₂.map _ = d₂.map _
      simp [a₂, u₂, ht', eqToHom_map]
    · change d₀.map _ = d₀.map _
      simp [a₀, u₀, b₀, eqToHom_map, ← h₀]
  let M : UW.obj (ZW.obj p) ⟶ UW.obj (ZW.obj q) :=
    eqToHom (Functor.congr_obj hFW p).symm ≫ FW.map u ≫ eqToHom (Functor.congr_obj hFW q)
  have f₂ := Functor.congr_hom sF₂ u
  have f₀ := Functor.congr_hom sF₀ u
  have f₁ := Functor.congr_hom sF₁ u
  have g₀ := Functor.congr_hom hF₀ (d₀.map v)
  have k₂ := Functor.congr_hom sU₂ (ZW.map v)
  have k₀ := Functor.congr_hom sU₀ (ZW.map v)
  have z₀ := Functor.congr_hom sZ₀ v
  have z₂ := Functor.congr_hom sZ₂ v
  simp only [Functor.comp_map] at f₂ f₀ f₁ g₀ k₂ k₀ z₀ z₂
  let e : τ₂.obj (UW.obj (ZW.obj p)) ≅ a :=
    eqToIso ((Functor.congr_obj sU₂ (ZW.obj p)).trans
      (congrArg U.obj (Functor.congr_obj sZ₂ p))) ≪≫ i
  obtain ⟨i', hi'⟩ := conj M (ZW.map v) φ e
    (by simp [M, e, f₂, u₂, hs, k₂, z₂, eqToHom_map, (hV _ _).elim ρ (Z₂.map (d₂.map v))])
    (by simp [M, f₀, u₀, g₀, k₀, z₀, eqToHom_map])
  have a₁ := Functor.congr_hom sP₁.symm u
  have b₁ := Functor.congr_hom sQ₁.symm u
  have c₁ := Functor.congr_hom sF₁.symm u
  have hM : FW.map u = eqToHom (Functor.congr_obj hFW p) ≫ M ≫
      eqToHom (Functor.congr_obj hFW q).symm := by simp [M]
  have k₁ := Functor.congr_hom sU₁ (ZW.map v)
  have z₁ := Functor.congr_hom sZ₁ v
  simp only [Functor.comp_map] at a₁ b₁ c₁ k₁ z₁
  refine ⟨eqToHom (Functor.congr_obj sI₁ p).symm ≫ D₁.map u ≫
      eqToHom (Functor.congr_obj sI₁ q), ?_, ?_, Z₁.map (d₁.map v),
    (eqToIso ((Functor.congr_obj sU₁ (ZW.obj p)).trans
      (congrArg U.obj (Functor.congr_obj sZ₁ p)))).symm ≪≫ i', ?_⟩
  · simp [eqToHom_map, a₁, cP]
  · simp [eqToHom_map, b₁, cQ]
  · simp [eqToHom_map, c₁, hM, hi', k₁, z₁]

end HigherFusion
