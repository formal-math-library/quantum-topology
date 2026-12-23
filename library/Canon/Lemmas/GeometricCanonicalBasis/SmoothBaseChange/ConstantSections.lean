/-
Derived sections of constant sheaves over objects of the pro-étale site.
-/
import Canon.Lemmas.GeometricCanonicalBasis.ConstantBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtaleBaseChange

/-!
# Derived sections of constant sheaves

The derived sections of the constant sheaf over an object `U` of the pro-étale site of a scheme `X`
depend only on the scheme `U`. So the map of derived sections for a morphism `g` from `Y` to `X` and
a morphism `q` from `V` to `U` over it is an isomorphism if the constant sheaf on `U` is the direct
image of the constant sheaf on `V`.

## Main results

* `AdicComplex.sectionsMap_constantUnit_comp`: compositions.
* `AdicComplex.isIso_sectionsMap_constantUnit_of_isIso`: the criterion on `q`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The preimage of the final object of the pro-étale site is final. -/
theorem isIso_to_proEtBaseChange (q : Y ⟶ X)
    (b : Scheme.ProEt.mk (𝟙 Y) ⟶ (proEtBaseChange q).obj (.mk (𝟙 X))) : IsIso b := by
  have h₁ : b.left ≫ pullback.snd (𝟙 X) q = 𝟙 Y := Over.w b.hom
  have h₂ : IsIso (b.left ≫ pullback.snd (𝟙 X) q) := (congrArg IsIso h₁).mpr (IsIso.id Y)
  have : IsIso ((Scheme.ProEt.forget Y ⋙ Over.forget Y).map b) :=
    IsIso.of_isIso_comp_right b.left (pullback.snd (𝟙 X) q)
  exact isIso_of_reflects_iso b (Scheme.ProEt.forget Y ⋙ Over.forget Y)

namespace AdicComplex

/-- The maps of derived sections of constant sheaves for a composition of morphisms. -/
theorem sectionsMap_constantUnit_comp {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (e : g ≫ f = k)
    {U : X.ProEt} {V : Y.ProEt} {W : Z.ProEt} (v : V ⟶ (proEtBaseChange f).obj U)
    (w : W ⟶ (proEtBaseChange g).obj V) (w' : W ⟶ (proEtBaseChange k).obj U)
    (h : (w.left ≫ proEtBaseChangeFst g V) ≫ v.left ≫ proEtBaseChangeFst f U =
      w'.left ≫ proEtBaseChangeFst k U) :
    sectionsMap (constantUnit ℓ f) v ≫ sectionsMap (constantUnit ℓ g) w =
      sectionsMap (constantUnit ℓ k) w' := by
  have h₁ := (restrictSections f v).naturality (constantUnit ℓ g)
  have h₂ := restrictSections_comp e h (constant ℓ Z)
  rw [sectionsMap, sectionsMap, sectionsMap, ← constantUnit_comp' e, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, h₂]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)

/-- The derived sections of the constant sheaf do not change along a weakly étale morphism. -/
theorem isIso_sectionsMap_constantUnit_of_weaklyEtale (g : Y ⟶ X) [WeaklyEtale g] (V : Y.ProEt) :
    IsIso (sectionsMap (constantUnit ℓ g) ((proEtMapAdjunction g).unit.app V)) := by
  have h₁ : constantUnit ℓ g = (pullbackPushforwardAdjunction ℓ g).unit.app _ ≫
    (pushforward ℓ g).map (pullbackConstantIso ℓ g).hom := Adjunction.homEquiv_unit _ _ _ _
  have h₂ := isIso_sectionsMap_unit g V (constant ℓ X)
  have h₃ := sectionsMap_comp_map ((proEtMapAdjunction g).unit.app V)
    (L := (pullback ℓ g).obj (constant ℓ X)) ((pullbackPushforwardAdjunction ℓ g).unit.app _)
    (pullbackConstantIso ℓ g).hom
  rw [h₁]
  exact (congrArg IsIso h₃).mp (IsIso.comp_isIso' h₂ inferInstance)

/-- Let `q : V ⟶ U` be a morphism over `g : Y ⟶ X`, where `U` is weakly étale over `X` and `V` over
`Y`. If the constant sheaf on `U` is the derived direct image of the one on `V`, then the two
constant sheaves have the same derived sections over `U` and `V`. -/
theorem isIso_sectionsMap_constantUnit_of_isIso {U V : Scheme.{u}} {j : U ⟶ X} {j' : V ⟶ Y}
    [WeaklyEtale j] [WeaklyEtale j'] {q : V ⟶ U} {g : Y ⟶ X} [IsIso (constantUnit ℓ q)]
    (v : (proEtMap j').obj (.mk (𝟙 V)) ⟶ (proEtBaseChange g).obj ((proEtMap j).obj (.mk (𝟙 U))))
    (hv : v.left ≫ proEtBaseChangeFst g _ = q) : IsIso (sectionsMap (constantUnit ℓ g) v) := by
  have h : q ≫ j = j' ≫ g := by
    have := comp_proEtBaseChangeFst_hom g v
    rw [hv] at this
    exact (congrArg (q ≫ ·) (Category.id_comp j)).symm.trans
      (this.trans (congrArg (· ≫ g) (Category.id_comp j')))
  let a : Scheme.ProEt.mk (𝟙 U) ⟶ (proEtBaseChange j).obj ((proEtMap j).obj (.mk (𝟙 U))) :=
    (proEtMapAdjunction j).unit.app _
  let a' : Scheme.ProEt.mk (𝟙 V) ⟶ (proEtBaseChange j').obj ((proEtMap j').obj (.mk (𝟙 V))) :=
    (proEtMapAdjunction j').unit.app _
  obtain ⟨b, hb⟩ : ∃ b : Scheme.ProEt.mk (𝟙 V) ⟶ (proEtBaseChange q).obj (.mk (𝟙 U)),
      b.left ≫ proEtBaseChangeFst q (.mk (𝟙 U)) = q :=
    ⟨proEtLift q q ((Category.comp_id q).trans (Category.id_comp q).symm),
      proEtLift_fst q (W := .mk (𝟙 V)) (U := .mk (𝟙 U)) q _⟩
  have := isIso_to_proEtBaseChange q b
  let c : Scheme.ProEt.mk (𝟙 V) ⟶ (proEtBaseChange (q ≫ j)).obj ((proEtMap j).obj (.mk (𝟙 U))) :=
    proEtLift (q ≫ j) q ((congrArg (q ≫ ·) (Category.id_comp j)).trans (Category.id_comp _).symm)
  have hc : c.left ≫ proEtBaseChangeFst (q ≫ j) _ = q := proEtLift_fst _ _ _
  have ha : a.left ≫ proEtBaseChangeFst j _ = 𝟙 U := unit_app_left_comp_fst j _
  have ha' : a'.left ≫ proEtBaseChangeFst j' _ = 𝟙 V := unit_app_left_comp_fst j' _
  have h₁ := sectionsMap_constantUnit_comp (ℓ := ℓ) (rfl : q ≫ j = q ≫ j) a b c (by
    rw [ha, hb, hc]
    exact Category.comp_id q)
  have h₂ := sectionsMap_constantUnit_comp (ℓ := ℓ) h.symm v a' c (by
    rw [ha', hv, hc]
    exact Category.id_comp q)
  have h₃ : IsIso (sectionsMap (constantUnit ℓ j) a) :=
    isIso_sectionsMap_constantUnit_of_weaklyEtale j _
  have h₄ : IsIso (sectionsMap (constantUnit ℓ j') a') :=
    isIso_sectionsMap_constantUnit_of_weaklyEtale j' _
  have h₅ : IsIso (sectionsMap (constantUnit ℓ q) b) :=
    IsIso.comp_isIso' inferInstance inferInstance
  rw [← isIso_comp_right_iff _ (sectionsMap (constantUnit ℓ j') a'), h₂, ← h₁]
  infer_instance

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
