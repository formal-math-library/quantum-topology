import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedComp

/-!
# Associativity of the direct image

The isomorphisms between the direct image along a composition and the composition of the direct
images satisfy the associativity law, for sheaves of `ℚ̄_ℓ`-modules and for complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z W : Scheme.{u}} (h : W ⟶ Z) (g : Z ⟶ Y) (f : Y ⟶ X)

section BaseChange

variable {h g f}

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms to a threefold base change agree if their compositions with the projections do. -/
theorem proEtBaseChange_hom_ext₃ {U : X.ProEt} {V : W.ProEt}
    {a b : V ⟶ (proEtBaseChange h).obj ((proEtBaseChange g).obj ((proEtBaseChange f).obj U))}
    (e : ((a.left ≫ proEtBaseChangeFst h _) ≫ proEtBaseChangeFst g _) ≫ proEtBaseChangeFst f U =
      ((b.left ≫ proEtBaseChangeFst h _) ≫ proEtBaseChangeFst g _) ≫ proEtBaseChangeFst f U) :
    a = b := by
  have h₁ {S T : Scheme.{u}} {t : S ⟶ T} {V : S.ProEt} {U : T.ProEt}
      (a : V ⟶ (proEtBaseChange t).obj U) :
      (a.left ≫ proEtBaseChangeFst t U) ≫ U.hom = V.hom ≫ t := by
    have h₂ : a.left ≫ ((proEtBaseChange t).obj U).hom = V.hom := Over.w a.hom
    have h₃ : proEtBaseChangeFst t U ≫ U.hom = ((proEtBaseChange t).obj U).hom ≫ t :=
      pullback.condition
    rw [Category.assoc, h₃, reassoc_of% h₂]
  have h₂ (U : Y.ProEt) : proEtBaseChangeFst g U ≫ U.hom = ((proEtBaseChange g).obj U).hom ≫ g :=
    pullback.condition
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (pullback.hom_ext (pullback.hom_ext e ?_)
    ((h₁ a).trans (h₁ b).symm)) ((Over.w a.hom).trans (Over.w b.hom).symm))
  have h₃ := congrArg (· ≫ g) ((h₁ a).trans (h₁ b).symm)
  simp only [Category.assoc, ← h₂] at h₃
  simp only [Category.assoc]
  exact h₃

end BaseChange

/-- Two compositions of morphisms agree if the pieces do. -/
theorem comp_eq_of_comp_eq {C : Type*} [Category* C] {A B B' D E E' F G : C} {c₁ : A ⟶ B}
    {c₂ : B ⟶ D} {p : D ⟶ E} {q : E ⟶ F} {r : F ⟶ G} {s : B ⟶ F} {t : A ⟶ G} {d₁ : A ⟶ B'}
    {m : B' ⟶ D} {p' : B' ⟶ E'} {d₂ : E' ⟶ E} {s' : E' ⟶ G} (h₁ : c₂ ≫ p ≫ q = s)
    (h₂ : c₁ ≫ s ≫ r = t) (h₃ : m ≫ p = p' ≫ d₂) (h₄ : d₂ ≫ q ≫ r = s') (h₅ : d₁ ≫ p' ≫ s' = t) :
    (((c₁ ≫ c₂) ≫ p) ≫ q) ≫ r = (((d₁ ≫ m) ≫ p) ≫ q) ≫ r := by
  simp only [Category.assoc, ← h₁, ← h₄] at *
  rw [h₂, reassoc_of% h₃, h₅]

/-- The associativity law for base changes. -/
theorem proEtBaseChangeComp_assoc (U : X.ProEt) :
    (proEtBaseChangeComp (h ≫ g) f).hom.app U ≫
        (proEtBaseChangeComp h g).hom.app ((proEtBaseChange f).obj U) =
      (proEtBaseChangeComp h (g ≫ f)).hom.app U ≫
        (proEtBaseChange h).map ((proEtBaseChangeComp g f).hom.app U) :=
  proEtBaseChange_hom_ext₃ (comp_eq_of_comp_eq
    (proEtBaseChangeComp_hom_app_left_fst_fst h g ((proEtBaseChange f).obj U))
    (proEtBaseChangeComp_hom_app_left_fst_fst (h ≫ g) f U)
    (isPullback_proEtBaseChangeFst h ((proEtBaseChangeComp g f).hom.app U)).w
    (proEtBaseChangeComp_hom_app_left_fst_fst g f U)
    (proEtBaseChangeComp_hom_app_left_fst_fst h (g ≫ f) U))

/-- A presheaf takes a commutative square to a commutative square. -/
theorem map_op_comp_map_op {C D : Type*} [Category* C] [Category* D] (N : Cᵒᵖ ⥤ D) {U V V' T : C}
    {a : U ⟶ V} {b : V ⟶ T} {a' : U ⟶ V'} {b' : V' ⟶ T} (h : a ≫ b = a' ≫ b') :
    N.map b.op ≫ N.map a.op = N.map b'.op ≫ N.map a'.op := by
  rw [← N.map_comp, ← N.map_comp, ← op_comp, ← op_comp, h]

/-- The associativity law for the direct images of sheaves. -/
theorem AdicSheaf.pushforwardComp_assoc (M : AdicSheaf ℓ W) :
    (AdicSheaf.pushforward ℓ f).map ((AdicSheaf.pushforwardComp ℓ h g).hom.app M) ≫
        (AdicSheaf.pushforwardComp ℓ (h ≫ g) f).hom.app M =
      (AdicSheaf.pushforwardComp ℓ g f).hom.app ((AdicSheaf.pushforward ℓ h).obj M) ≫
        (AdicSheaf.pushforwardComp ℓ h (g ≫ f)).hom.app M :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
    (LinearMap.ext fun m ↦ congrArg (fun φ ↦ φ.hom m) (map_op_comp_map_op M.val.presheaf
      (proEtBaseChangeComp_assoc h g f U.unop))))

/-- The associativity law for the derived direct images. -/
theorem AdicComplex.pushforwardComp_assoc (K : AdicComplex ℓ W) :
    (AdicComplex.pushforward ℓ f).map ((AdicComplex.pushforwardComp ℓ h g).hom.app K) ≫
        (AdicComplex.pushforwardComp ℓ (h ≫ g) f).hom.app K =
      (AdicComplex.pushforwardComp ℓ g f).hom.app ((AdicComplex.pushforward ℓ h).obj K) ≫
        (AdicComplex.pushforwardComp ℓ h (g ≫ f)).hom.app K :=
  rightDerivedFunctorPlusComp_assoc (AdicSheaf.pushforwardComp ℓ h g)
    (AdicSheaf.pushforwardComp ℓ g f) (AdicSheaf.pushforwardComp ℓ (h ≫ g) f)
    (AdicSheaf.pushforwardComp ℓ h (g ≫ f)) (AdicSheaf.pushforwardComp_assoc ℓ h g f) K

end ComparisonTheorems.GeometricCanonicalBasis
