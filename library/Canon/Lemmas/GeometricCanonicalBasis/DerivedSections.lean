import Canon.Lemmas.GeometricCanonicalBasis.AdaptedClass
import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact
import Canon.Lemmas.GeometricCanonicalBasis.DerivedComposition
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Derived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived

/-!
# Derived sections over weakly étale schemes

For a weakly étale scheme `U` over `X` we define the derived sections over `U` of complexes of
sheaves of `ℚ̄_ℓ`-modules on `X`. Let `f : Y ⟶ X` be a morphism of schemes. A morphism from a weakly
étale scheme `V` over `Y` to the base change of `U` gives a map from the derived sections over `U`
of a direct image to the derived sections over `V`.

## Main definitions

* `AdicComplex.sections`: the derived sections.
* `AdicComplex.restrictSections`: the map from the derived sections of a direct image.
* `AdicComplex.sectionsMap`: the map of derived sections given by a morphism to a direct image.

## Main results

* `AdicComplex.isIso_of_forall_isIso_sections`: a morphism of complexes is an isomorphism if it is
  one on the derived sections over all affine schemes.
* `AdicComplex.isIso_sectionsMap_square_iff`: derived sections of direct images along the two sides
  of a commutative square.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry ZeroObject

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard commShiftRightDerivedFunctorPlus

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

section Sheaf

variable (ℓ) in
/-- The sections of sheaves of `ℚ̄_ℓ`-modules over an object of the pro-étale site. -/
def AdicSheaf.sections (U : X.ProEt) : AdicSheaf ℓ X ⥤ AddCommGrpCat.{u + 1} :=
  SheafOfModules.toSheaf _ ⋙
    (sheafSections (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}).obj (op U)

instance (U : X.ProEt) : (AdicSheaf.sections ℓ U).Additive where
  map_add := rfl

instance (U : X.ProEt) : PreservesFiniteLimits (AdicSheaf.sections ℓ U) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf (coefficientSheaf ℓ X) ⋙
    sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)))

/-- A complex of sheaves is exact if its complexes of sections over affine schemes are exact. -/
theorem acyclic_of_forall_acyclic_sections {K : CochainComplex (AdicSheaf ℓ X) ℤ}
    (h : ∀ U : X.ProEt, IsAffine U.left →
      (((AdicSheaf.sections ℓ U).mapHomologicalComplex (.up ℤ)).obj K).Acyclic) : K.Acyclic := by
  intro n
  let T := SheafOfModules.toSheaf.{u + 1} (coefficientSheaf ℓ X)
  have hT : PreservesFiniteColimits T :=
    (((Functor.exact_tfae T).out 0 3).1 fun _ hS ↦ shortExact_toSheaf hS :
      _ ∧ PreservesFiniteColimits _).2
  refine ((K.sc n).exact_map_iff_of_faithful T).1 ?_
  refine exact_of_forall_imageSieve_mem fun U y hy ↦ mem_topology_of_forall_affine fun V i hV ↦ ?_
  obtain ⟨x, hx⟩ := (ShortComplex.ab_exact_iff _).1 (h V hV n) ((K.X n).val.presheaf.map i.op y)
    ((NatTrans.naturality_apply (T.map (K.sc n).g).hom i.op y).trans
      ((congrArg _ hy).trans (map_zero _)))
  refine (Scheme.ProEt.topology X).superset_covering ?_ ((Scheme.ProEt.topology X).top_mem V)
  rintro W j -
  refine ⟨(K.sc n).X₁.val.presheaf.map j.op x, ?_⟩
  refine (NatTrans.naturality_apply (T.map (K.sc n).f).hom j.op x).trans
    ((congrArg ((K.X n).val.presheaf.map j.op) hx).trans ?_)
  exact (ConcreteCategory.congr_hom ((K.X n).val.presheaf.map_comp i.op j.op) y).symm

/-- The restriction of sections of a direct image. -/
def AdicSheaf.restrict (f : Y ⟶ X) {U : X.ProEt} {V : Y.ProEt}
    (v : V ⟶ (proEtBaseChange f).obj U) :
    AdicSheaf.pushforward ℓ f ⋙ AdicSheaf.sections ℓ U ⟶ AdicSheaf.sections ℓ V :=
  (SheafOfModules.toSheaf _).whiskerLeft
    ((sheafSections (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map v.op)

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms to a twofold base change agree if their compositions with the projections do. -/
theorem proEtBaseChange_hom_ext₂ {g : Z ⟶ Y} {f : Y ⟶ X} {U : X.ProEt} {W : Z.ProEt}
    {a b : W ⟶ (proEtBaseChange g).obj ((proEtBaseChange f).obj U)}
    (e : (a.left ≫ proEtBaseChangeFst g _) ≫ proEtBaseChangeFst f U =
      (b.left ≫ proEtBaseChangeFst g _) ≫ proEtBaseChangeFst f U) : a = b := by
  exact proEtBaseChange_hom_ext g (pullback.hom_ext e
    ((comp_proEtBaseChangeFst_hom g a).trans (comp_proEtBaseChangeFst_hom g b).symm))

variable (g : Z ⟶ Y) (f : Y ⟶ X) {U : X.ProEt} {V : Y.ProEt} {W : Z.ProEt}
  {w : W ⟶ (proEtBaseChange g).obj V} {v : V ⟶ (proEtBaseChange f).obj U}
  {w' : W ⟶ (proEtBaseChange (g ≫ f)).obj U}
  (h : (w.left ≫ proEtBaseChangeFst g V) ≫ v.left ≫ proEtBaseChangeFst f U =
    w'.left ≫ proEtBaseChangeFst (g ≫ f) U)

include h

/-- The restriction along a composition is the composition of the restrictions. -/
theorem AdicSheaf.restrict_comp (M : AdicSheaf ℓ Z) :
    (AdicSheaf.sections ℓ U).map ((AdicSheaf.pushforwardComp ℓ g f).hom.app M) ≫
        (AdicSheaf.restrict (g ≫ f) w').app M =
      (AdicSheaf.restrict f v).app ((AdicSheaf.pushforward ℓ g).obj M) ≫
        (AdicSheaf.restrict g w).app M := by
  have h' : w' ≫ (proEtBaseChangeComp g f).hom.app U = w ≫ (proEtBaseChange g).map v := by
    have h₁ := (isPullback_proEtBaseChangeFst g v).w
    have h₂ := proEtBaseChangeComp_hom_app_left_fst_fst g f U
    have h₃ : (w' ≫ (proEtBaseChangeComp g f).hom.app U).left =
      w'.left ≫ ((proEtBaseChangeComp g f).hom.app U).left := rfl
    have h₄ : (w ≫ (proEtBaseChange g).map v).left =
      w.left ≫ ((proEtBaseChange g).map v).left := rfl
    refine proEtBaseChange_hom_ext₂ ?_
    rw [h₃, h₄]
    simp only [Category.assoc] at h ⊢
    rw [h₂, reassoc_of% h₁, h]
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ congrArg (fun φ ↦ φ.hom m)
    (map_op_comp_map_op M.val.presheaf h'))

end Sheaf

namespace AdicComplex

variable (ℓ) in
/-- The derived sections of complexes of sheaves of `ℚ̄_ℓ`-modules over an object of the pro-étale
site. -/
def sections (U : X.ProEt) : AdicComplex ℓ X ⥤ DerivedCategory.Plus AddCommGrpCat.{u + 1} :=
  (AdicSheaf.sections ℓ U).rightDerivedFunctorPlus

/-- A complex is zero if its derived sections over all affine schemes are. -/
theorem isZero_of_forall_isZero_sections {K : AdicComplex ℓ X}
    (h : ∀ U : X.ProEt, IsAffine U.left → IsZero ((sections ℓ U).obj K)) : IsZero K := by
  obtain ⟨M, hM, ⟨e⟩⟩ := StatementNotions.WebsterWilliamson.exists_injective_iso _ K
  have h₁ : M.obj.Acyclic := acyclic_of_forall_acyclic_sections fun U hU n ↦ by
    have h₂ := isIso_homologyToRightDerived_app (F := AdicSheaf.sections ℓ U)
      (StatementNotions.WebsterWilliamson.isAcyclicClass_injective _) hM n
    refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (.of_iso ?_
      (@asIso _ _ _ _ _ h₂))
    exact (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).map_isZero
      (.of_iso (h U hU) ((sections ℓ U).mapIso e))
  have h₂ (n : ℤ) : IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj
      (DerivedCategory.Plus.Q.obj M)) :=
    .of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h₁ n))
      ((DerivedCategory.homologyFunctorFactors _ n).app M.obj)
  have h₃ : IsIso (0 : DerivedCategory.Plus.Q.obj M ⟶ 0) :=
    (DerivedCategory.Plus.isIso_iff _).2 fun n ↦
      (h₂ n).isIso (Functor.map_isZero _ (isZero_zero _)) _
  exact .of_iso (isZero_zero _) (e.symm ≪≫ asIso (0 : DerivedCategory.Plus.Q.obj M ⟶ 0))

/-- A morphism of complexes is an isomorphism if it is one on the derived sections over all affine
schemes. -/
theorem isIso_of_forall_isIso_sections {K L : AdicComplex ℓ X} (φ : K ⟶ L)
    (h : ∀ U : X.ProEt, IsAffine U.left → IsIso ((sections ℓ U).map φ)) : IsIso φ := by
  obtain ⟨C, g, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle φ
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_forall_isZero_sections fun U hU ↦ ?_)
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    ((AdicSheaf.sections ℓ U).rightDerivedFunctorPlus.map_distinguished _ hT)).2 (h U hU)

section Restrict

/-- The restriction of derived sections of a direct image. -/
def restrictSections (f : Y ⟶ X) {U : X.ProEt} {V : Y.ProEt} (v : V ⟶ (proEtBaseChange f).obj U) :
    pushforward ℓ f ⋙ sections ℓ U ⟶ sections ℓ V :=
  derivedCompositionMap (AdicSheaf.restrict f v)

/-- The restriction of derived sections along a composition is the composition of the
restrictions. -/
theorem restrictSections_comp {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (e : g ≫ f = k) {U : X.ProEt}
    {V : Y.ProEt} {W : Z.ProEt} {w : W ⟶ (proEtBaseChange g).obj V}
    {v : V ⟶ (proEtBaseChange f).obj U} {w' : W ⟶ (proEtBaseChange k).obj U}
    (h : (w.left ≫ proEtBaseChangeFst g V) ≫ v.left ≫ proEtBaseChangeFst f U =
      w'.left ≫ proEtBaseChangeFst k U) (K : AdicComplex ℓ Z) :
    (sections ℓ U).map ((pushforwardComp' e).hom.app K) ≫ (restrictSections k w').app K =
      (restrictSections f v).app ((pushforward ℓ g).obj K) ≫ (restrictSections g w).app K := by
  subst e
  have h₁ : (pushforwardComp' (rfl : g ≫ f = g ≫ f)).hom.app K =
      (pushforwardComp ℓ g f).hom.app K :=
    Category.comp_id _
  rw [h₁]
  exact derivedCompositionMap_assoc (AdicSheaf.pushforwardComp ℓ g f) _ _ _
    (AdicSheaf.restrict_comp g f h) K

/-- The map of derived sections given by a morphism to a direct image. -/
def sectionsMap {f : Y ⟶ X} {K : AdicComplex ℓ X} {L : AdicComplex ℓ Y}
    (φ : K ⟶ (pushforward ℓ f).obj L) {U : X.ProEt} {V : Y.ProEt}
    (v : V ⟶ (proEtBaseChange f).obj U) : (sections ℓ U).obj K ⟶ (sections ℓ V).obj L :=
  (sections ℓ U).map φ ≫ (restrictSections f v).app L

instance (f : Y ⟶ X) {U : X.ProEt} {V : Y.ProEt} (v : V ⟶ (proEtBaseChange f).obj U) [IsIso v]
    (L : AdicComplex ℓ Y) : IsIso ((restrictSections f v).app L) :=
  have : IsIso (AdicSheaf.restrict (ℓ := ℓ) f v) :=
    have : IsIso ((sheafSections (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).map v.op) :=
      Functor.map_isIso _ _
    Functor.isIso_whiskerLeft _ _
  inferInstanceAs (IsIso ((derivedCompositionMap (AdicSheaf.restrict (ℓ := ℓ) f v)).app L))

variable {X' Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
  (w : g' ≫ f = f' ≫ g) {K : AdicComplex ℓ Y} {L : AdicComplex ℓ Y'}
  (φ : K ⟶ (pushforward ℓ g').obj L) {U : X.ProEt} {V : X'.ProEt} {U' : Y.ProEt} {V' : Y'.ProEt}
  (v : V ⟶ (proEtBaseChange g).obj U) {u : U' ⟶ (proEtBaseChange f).obj U}
  {v' : V' ⟶ (proEtBaseChange g').obj U'} {u' : V' ⟶ (proEtBaseChange f').obj V}
  (h : (v'.left ≫ proEtBaseChangeFst g' U') ≫ u.left ≫ proEtBaseChangeFst f U =
    (u'.left ≫ proEtBaseChangeFst f' V) ≫ v.left ≫ proEtBaseChangeFst g U)

include h

/-- Derived sections of direct images along the two sides of a commutative square. -/
theorem sectionsMap_square_comp :
    sectionsMap (f := g) (L := (pushforward ℓ f').obj L) ((pushforward ℓ f).map φ ≫
        (pushforwardSquareIso w).hom.app L) v ≫ (restrictSections f' u').app L =
      (restrictSections f u).app K ≫ sectionsMap φ v' := by
  have h₀ : ((u'.left ≫ proEtBaseChangeFst f' V) ≫ v.left ≫ proEtBaseChangeFst g U) ≫ U.hom =
      V'.hom ≫ f' ≫ g := by
    have h₁ := comp_proEtBaseChangeFst_hom g v
    have h₂ := comp_proEtBaseChangeFst_hom f' u'
    simp only [Category.assoc] at h₁ h₂ ⊢
    rw [h₁, reassoc_of% h₂]
  have hw' := (proEtLift_fst (f' ≫ g) _ h₀).symm
  have h₁ := restrictSections_comp w (h.trans hw') L
  have h₂ := restrictSections_comp rfl hw' L
  have h₃ : (pushforwardSquareIso w).hom.app L ≫ (pushforwardComp' rfl).hom.app L =
      (pushforwardComp' w).hom.app L := by
    simp [pushforwardSquareIso]
  have h₄ := (restrictSections f u).naturality φ
  rw [sectionsMap, sectionsMap, Category.assoc, ← h₂, ← Category.assoc, ← Functor.map_comp,
    Category.assoc, h₃, Functor.map_comp, Category.assoc, h₁]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans (Category.assoc _ _ _))

/-- Derived sections of direct images along the two sides of a commutative square, as derived
sections over base changes. -/
theorem isIso_sectionsMap_square_iff [IsIso u] [IsIso u'] :
    IsIso (sectionsMap (f := g) (L := (pushforward ℓ f').obj L) ((pushforward ℓ f).map φ ≫
      (pushforwardSquareIso w).hom.app L) v) ↔ IsIso (sectionsMap φ v') := by
  rw [← isIso_comp_right_iff _ ((restrictSections f' u').app L), sectionsMap_square_comp w φ v h,
    isIso_comp_left_iff]

end Restrict

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
