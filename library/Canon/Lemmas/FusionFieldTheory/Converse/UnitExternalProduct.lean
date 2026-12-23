/-
The external product of a bimodule category with the regular bimodule category of vector spaces.
-/
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Dual.ExternalProduct
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.TensorCat.BimoduleBalanced

/-!
# The unit of the external product of bimodule categories

For right unit presentations `U : A ⊠ Vect → A` and `U' : B ⊠ Vect → B`, the external product of
an `A`–`B` bimodule category `M` with the regular bimodule category of vector spaces is
equivalent to `M` as a bimodule category, by `m ↦ m ⊠ k`.

* `FusionFieldTheory.exists_externalProduct_regular_vect`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k]

/-- The functor `c ↦ (c, 𝟙)` into a product of monoidal categories is monoidal. -/
private noncomputable local instance sectLTensorUnitMonoidal {C D : Type*} [Category C]
    [MonoidalCategory C] [Category D] [MonoidalCategory D] :
    (Prod.sectL C (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => (Iso.refl (X ⊗ Y)).prod (λ_ (𝟙_ D))
      μIso_hom_natural_left := fun {X Y} f X' => by
        refine Prod.ext ?_ ?_
        · change f ▷ X' ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ f ▷ X'
          simp
        · change 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
          simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        refine Prod.ext ?_ ?_
        · change X' ◁ f ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ X' ◁ f
          simp
        · change 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
          simp
      associativity := fun X Y Z => by
        refine Prod.ext ?_ ?_
        · change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
            (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
          simp
        · change (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) =
            (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ≫ 𝟙_ D ◁ (λ_ (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
          monoidal
      left_unitality := fun X => by
        refine Prod.ext ?_ ?_
        · change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
          simp
        · change (λ_ (𝟙_ D)).hom = 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
          simp
      right_unitality := fun X => by
        refine Prod.ext ?_ ?_
        · change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
          simp
        · change (ρ_ (𝟙_ D)).hom = 𝟙_ D ◁ 𝟙 (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D)
          monoidal }

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory

section

variable {A B : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k A B)

/-- The functor `m ↦ (m, k)` into the product with the regular bimodule category of vector
spaces. -/
noncomputable def unitSection :
    M.carrier ⥤ M.carrier × (regular (FinTensorCat.vect k)).carrier :=
  Prod.sectL M.carrier (show (regular (FinTensorCat.vect k)).carrier from
    𝟙_ (FinTensorCat.vect k).carrier)

/-- The functor `m ↦ (m, k)` commutes with the left actions through `a ↦ (a, k)`. -/
noncomputable def unitSectionLeftLinearOver :
    LeftLinearOver (Prod.sectL A.carrier (𝟙_ (FinTensorCat.vect k).carrier)) (unitSection M) where
  iso a m := (Iso.refl (a ⊙ₗ m)).prod (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).symm
  naturality_left {a a'} f m := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv =
      (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫
        𝟙 (𝟙_ (FinTensorCat.vect k).carrier) ▷ 𝟙_ (FinTensorCat.vect k).carrier
    simp
  naturality_right a {m m'} g := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv =
      (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫
        𝟙_ (FinTensorCat.vect k).carrier ◁ 𝟙 (𝟙_ (FinTensorCat.vect k).carrier)
    simp
  associativity a a' m := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (αₗ a a' m).hom = (αₗ a a' m).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _
      simp
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫
          (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ▷ _ ≫ (α_ _ _ _).hom =
        𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ _ ◁ (λ_ _).inv
      monoidal
  unitality m := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom
      simp
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = 𝟙 _
      simp

/-- The functor `m ↦ (m, k)` commutes with the right actions through `b ↦ (b, k)`. -/
noncomputable def unitSectionRightLinearOver :
    RightLinearOver (Prod.sectL B.carrier (𝟙_ (FinTensorCat.vect k).carrier)) (unitSection M) where
  iso m b := (Iso.refl (m ⊙ᵣ b)).prod (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).symm
  naturality_left {m m'} g b := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv =
      (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫
        𝟙 (𝟙_ (FinTensorCat.vect k).carrier) ▷ 𝟙_ (FinTensorCat.vect k).carrier
    simp
  naturality_right m {b b'} f := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv =
      (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫
        𝟙_ (FinTensorCat.vect k).carrier ◁ 𝟙 (𝟙_ (FinTensorCat.vect k).carrier)
    simp
  associativity m b b' := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ b'
      simp
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫
          _ ◁ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ (α_ _ _ _).inv =
        𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ (λ_ _).inv ▷ _
      monoidal
  unitality m := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (ρᵣ m).hom = (ρᵣ m).hom
      simp
    · change (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom = 𝟙 _
      monoidal

/-- The two linear structures of `m ↦ (m, k)` are compatible with the middle associators. -/
theorem isBilinearOver_unitSection :
    IsBilinearOver (unitSectionLeftLinearOver M) (unitSectionRightLinearOver M) := by
  intro a m b
  refine Prod.ext ?_ ?_
  · change (BimoduleCategory.middleAssocIso a m b).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a m b).hom
    simp
  · change 𝟙 _ ≫ (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ _ ◁ (λ_ _).inv =
      (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).inv ≫ (λ_ _).inv ▷ _ ≫ (α_ _ _ _).hom
    monoidal

end

/-- The unit isomorphisms of a right unit presentation form a monoidal isomorphism between
`a ↦ a ⊠ k` and the identity functor. -/
theorem exists_isMonoidal_unitIso {A : FinTensorCat.{w, w, w + 1} k}
    {U : FinTensorCat.Product A (FinTensorCat.vect k) A} (hU : U.IsRightUnit) :
    ∃ e : Prod.sectL A.carrier (𝟙_ (FinTensorCat.vect k).carrier) ⋙ U.functor ≅ 𝟭 A.carrier,
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  refine ⟨NatIso.ofComponents ψ fun f => hψ₁ f, ⟨?_, fun c c' => ?_⟩⟩
  · have h : ε (Prod.sectL A.carrier (𝟙_ (FinTensorCat.vect k).carrier) ⋙ U.functor) =
        ε U.functor :=
      (congrArg (ε U.functor ≫ ·) (U.functor.map_id _)).trans (Category.comp_id _)
    exact (congrArg (· ≫ (ψ (𝟙_ A.carrier)).hom) h).trans hψ₃
  · exact ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm

/-- For right unit presentations of `A` and `B`, every bimodule category `M` from `A` to `B` is
equivalent to an external product of itself with the regular bimodule category of vector
spaces. -/
theorem exists_externalProduct_regular_vect {A B : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k A B) {U : FinTensorCat.Product A (FinTensorCat.vect k) A}
    (hU : U.IsRightUnit) {U' : FinTensorCat.Product B (FinTensorCat.vect k) B}
    (hU' : U'.IsRightUnit) :
    ∃ Q : FinBimodCat k A B, Nonempty (ExternalProduct M (regular (FinTensorCat.vect k)) U U' Q) ∧
      Nonempty (Bicategory.Equivalence M Q) := by
  obtain ⟨Q, ⟨e⟩⟩ := exists_externalProduct M (regular (FinTensorCat.vect k)) U U'
  refine ⟨Q, ⟨e⟩, ?_⟩
  obtain ⟨eU, _⟩ := exists_isMonoidal_unitIso hU
  obtain ⟨eU', _⟩ := exists_isMonoidal_unitIso hU'
  let G : M.carrier ⥤ Q.carrier := unitSection M ⋙ Functor.uncurry.obj e.functor
  let l : LeftLinearOver (𝟭 A.carrier) G :=
    ((unitSectionLeftLinearOver M).comp e.leftLinearOver).ofIso eU
  let r : RightLinearOver (𝟭 B.carrier) G :=
    ((unitSectionRightLinearOver M).comp e.rightLinearOver).ofIso eU'
  have hlr : IsBilinearOver l r :=
    ((isBilinearOver_unitSection M).comp e.isBilinearOver).ofIso eU eU'
  let _ : G.LeftLinear A.carrier := leftLinearOfLineator G l.iso
    (fun f m => l.naturality_left f m) (fun a _ _ g => l.naturality_right a g)
    (fun a a' m => by simpa using l.associativity a a' m) (fun m => by simpa using l.unitality m)
  -- the underlying functor is `m ↦ m ⊠ k`
  let unit : (regular (FinTensorCat.vect k)).carrier := 𝟙_ (FinTensorCat.vect k).carrier
  let iG : e.functor.flip.obj unit ≅ G :=
    NatIso.ofComponents (fun m => Iso.refl _) fun {m m'} f => by
      change (e.functor.map f).app unit ≫ 𝟙 _ =
        𝟙 _ ≫ (e.functor.map f).app unit ≫ (e.functor.obj m').map (𝟙 unit)
      simp
  have hG : IsRightExactLinear k G :=
    IsRightExactLinear.of_iso iG (e.isDeligneTensorProduct.isRightExactBilinear.2 unit)
  let _ : G.RightLinear B.carrier := rightLinearOfLineator G r.iso
    (fun m _ _ f => r.naturality_right m f) (fun g b => r.naturality_left g b)
    (fun m b b' => by simpa using r.associativity m b b') (fun m => by simpa using r.unitality m)
  let F : M ⟶ Q :=
    { toFunctor := G
      isRightExactLinear := hG
      middle := fun a m b => hlr a m b }
  -- tensoring by vector spaces also presents `Q` as a Deligne product, so `G` is an equivalence
  obtain ⟨T, hT, ⟨ψ⟩⟩ := IsFiniteAbelian.exists_vectTensoring k M.carrier
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := IsDeligneTensorProduct.exists_equivalence
    (isDeligneTensorProduct_of_unitIso ψ hT M.isFiniteAbelian.abelian) e.isDeligneTensorProduct
  let iΦ : Φ.functor ≅ G :=
    (Functor.leftUnitor Φ.functor).symm ≪≫ Functor.isoWhiskerRight ψ.symm Φ.functor ≪≫
      ((flipFunctor _ _ _).mapIso i).app unit ≪≫ iG
  have hequiv : F.toFunctor.IsEquivalence :=
    Functor.isEquivalence_of_iso iΦ
  obtain ⟨F', ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence F hequiv
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

end FusionFieldTheory
