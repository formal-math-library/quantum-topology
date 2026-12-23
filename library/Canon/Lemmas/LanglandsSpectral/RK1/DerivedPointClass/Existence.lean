import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.BaseChange

/-!
# Objects with a prescribed class

The fibre of the connecting map less the image of a map `ξ : 𝟙 ⟶ L` carries a map to the unit
along `I`; when this is invertible its class is `ξ`, and it is invertible after every base change
that kills `ξ`.

## Main results

* `LanglandsSpectral.RankOne.UnitTriangle.classOf_asIso`: the class of the fibre.
* `UnitTriangle.IsBaseChange.isIso_map_symm`: invertibility where `ξ` vanishes.
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral.RankOne

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} {adj : I ⊣ S}

namespace UnitTriangle

variable (T : UnitTriangle adj) {ξ : 𝟙_ C ⟶ T.degree} {M : D} {g : M ⟶ S.obj (𝟙_ C)}
  {h : S.obj T.degree ⟶ M⟦(1 : ℤ)⟧}

/-- **The fibre of the connecting map less `ξ` has class `ξ`** once it is trivial along `I`. -/
theorem classOf_asIso (hM : Triangle.mk g (T.boundary - S.map ξ) h ∈ distTriang D)
    [IsIso ((adj.homEquiv M (𝟙_ C)).symm g)] :
    T.classOf (asIso ((adj.homEquiv M (𝟙_ C)).symm g)) = ξ := by
  refine T.classOf_eq _ ?_
  have h₀ : g ≫ (T.boundary - S.map ξ) = 0 := comp_distTriang_mor_zero₁₂ _ hM
  rw [Preadditive.comp_sub, sub_eq_zero] at h₀
  rw [adj.homEquiv_naturality_right]
  simp only [asIso_hom, Equiv.apply_symm_apply, h₀]

variable {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C'] [Preadditive C']
  {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [Preadditive D'] [HasShift D' ℤ]
  [HasZeroObject D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {I' : D' ⥤ C'} [I'.Monoidal] [I'.Additive] {S' : C' ⥤ D'} {adj' : I' ⊣ S'}
  {T : UnitTriangle adj} {T' : UnitTriangle adj'}
  {F : D ⥤ D'} [F.CommShift ℤ] [F.IsTriangulated] {G : C ⥤ C'} [G.Monoidal]
  {c : F ⋙ I' ≅ I ⋙ G} {l : G.obj T.degree ⟶ T'.degree}

/-- **Where `ξ` vanishes the fibre is trivial.** -/
theorem IsBaseChange.isIso_map_symm (hT : T.IsBaseChange T' c l) [IsIso l]
    [IsIso (adj.exchangeMap adj' c.hom (𝟙_ C))] [IsIso (adj.exchangeMap adj' c.hom T.degree)]
    {ξ : 𝟙_ C ⟶ T.degree} (hξ : G.map ξ ≫ l = 0) {M : D} {g : M ⟶ S.obj (𝟙_ C)}
    {h : S.obj T.degree ⟶ M⟦(1 : ℤ)⟧}
    (hM : Triangle.mk g (T.boundary - S.map ξ) h ∈ distTriang D) :
    IsIso (G.map ((adj.homEquiv M (𝟙_ C)).symm g)) := by
  have := adj'.right_adjoint_additive
  let φ : F.obj (S.obj (𝟙_ C)) ≅ S'.obj (𝟙_ C') :=
    asIso (adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G))
  let ψ : F.obj (S.obj T.degree) ≅ T'.fibre⟦(1 : ℤ)⟧ :=
    asIso (adj.exchangeMap adj' c.hom T.degree ≫ S'.map l) ≪≫ T'.cofibreIso.symm
  have hψ : F.map (T.boundary - S.map ξ) ≫ ψ.hom = φ.hom ≫ T'.connecting := by
    have h₁ : adj.exchangeMap adj' c.hom (𝟙_ C) ≫ S'.map (η G) ≫ T'.boundary =
        F.map T.boundary ≫ adj.exchangeMap adj' c.hom T.degree ≫ S'.map l := hT
    have h₂ : F.map (S.map ξ) ≫ adj.exchangeMap adj' c.hom T.degree ≫ S'.map l = 0 := by
      rw [reassoc_of% (adj.exchangeMap_naturality adj' c.hom ξ), ← S'.map_comp, hξ, S'.map_zero,
        comp_zero]
    rw [← cancel_mono T'.cofibreIso.hom]
    simp only [ψ, φ, Iso.trans_hom, asIso_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id,
      F.map_sub, Preadditive.sub_comp, h₂, sub_zero]
    exact h₁.symm
  let A : Triangle D' := F.mapTriangle.obj (Triangle.mk g (T.boundary - S.map ξ) h)
  let B : Triangle D' := (Triangle.mk T'.incl (adj'.homEquiv _ _ (η I')) T'.connecting).rotate
  have hA : A ∈ distTriang D' := F.map_distinguished _ hM
  have hB : B ∈ distTriang D' := rot_of_distTriang _ T'.mem
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ A B hA hB φ.hom ψ.hom hψ
  have : IsIso a :=
    isIso₁_of_isIso₂₃ (Triangle.homMk A B a φ.hom ψ.hom ha hψ ha') hA hB
      (inferInstanceAs (IsIso φ.hom)) (inferInstanceAs (IsIso ψ.hom))
  let a' : F.obj M ⟶ 𝟙_ D' := a
  have : IsIso a' := ‹IsIso a›
  have ha₁ : F.map g ≫ φ.hom = adj'.homEquiv _ _ (I'.map a' ≫ η I') := by
    rw [adj'.homEquiv_naturality_left]
    exact ha
  have hf : c.hom.app M ≫ G.map ((adj.homEquiv M (𝟙_ C)).symm g) ≫ η G = I'.map a' ≫ η I' := by
    apply (adj'.homEquiv _ _).injective
    rw [← ha₁, ← assoc, adj'.homEquiv_naturality_right,
      ← map_homEquiv_exchangeMap adj adj' c.hom, Equiv.apply_symm_apply, assoc]
    rfl
  have : IsIso (c.hom.app M ≫ G.map ((adj.homEquiv M (𝟙_ C)).symm g) ≫ η G) := by
    rw [hf]; infer_instance
  have := IsIso.of_isIso_comp_left (c.hom.app M) (G.map ((adj.homEquiv M (𝟙_ C)).symm g) ≫ η G)
  exact IsIso.of_isIso_comp_right _ (η G)

end UnitTriangle

end LanglandsSpectral.RankOne

end
