/-
The left member of an adjunction of one-sided modules with a dualizable unit as a retract of
the acting category.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularTwoDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableAdjoints
import Canon.Lemmas.TensorCat.Dual.ModuleRetract
import Canon.Lemmas.TensorCat.LineatorComp

/-!
# Adjoint modules are retracts of the acting category

* `HigherFusion.exists_epi_of_isRelativeDeligneKellyProduct`: every object of a relative
  Deligne–Kelly product is a quotient of a finite sum of images of pairs of objects.
* `HigherFusion.BimodCatC.exists_leftModuleRetract`: let `M` be a left module category over a
  tensor category `E`, seen as a 1-morphism from `vect k` to `E`, with a right adjoint whose
  unit has adjoints on both sides, and suppose every object of `M` is `x ⊙ₗ p` for one object
  `p`. The value `ω` of the unit at the line is projective, so it is a retract of a finite sum
  of pure tensors; balancing and additivity turn the sum into one tensor `r ⊠ p`. Carried
  along the zigzag `m ↦ m ⊠ ω`, this presents `M` as a retract of `E`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace HigherFusion

universe w v u

section Generation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Every object of a relative Deligne–Kelly product is a quotient of a finite sum of images of
pairs of objects: the universal balanced functor factors through the full subcategory of these
quotients, which is closed under finite colimits. -/
theorem exists_epi_of_isRelativeDeligneKellyProduct {B : TensorCat.BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) (X : P) : boxQuotient B.functor X := by
  have := h.hasFiniteColimits
  let S := boxQuotient B.functor
  have hcl : ∀ (J : Type) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J :=
    fun J _ _ => .mk fun Y ⟨p⟩ => boxQuotient_of_isColimit _ p.isColimit p.prop_diag_obj
  have hcre : ∀ (J : Type) [SmallCategory J] [FinCategory J], CreatesColimitsOfShape J S.ι :=
    fun J _ _ => inferInstance
  have hfc : HasFiniteColimits S.FullSubcategory :=
    ⟨fun J _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape S.ι⟩
  have hι : IsRightExactLinear k S.ι :=
    ⟨inferInstance, inferInstance, ⟨fun J _ _ => inferInstance⟩⟩
  have hrex : ∀ {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
      (F : A ⥤ S.FullSubcategory),
      IsRightExactLinear k (F ⋙ S.ι) → IsRightExactLinear k F := by
    intro A _ _ _ F ⟨h₁, h₂, h₃⟩
    refine ⟨⟨fun {_ _ f g} => ObjectProperty.hom_ext _ (h₁.map_add (f := f) (g := g))⟩,
      ⟨fun f r => ObjectProperty.hom_ext _ (h₂.map_smul f r)⟩, ⟨fun J _ _ => ?_⟩⟩
    exact preservesColimitsOfShape_of_reflects_of_preserves F S.ι
  let B' : TensorCat.BalancedFunctor k C M N S.FullSubcategory :=
    { functor :=
        { obj := fun m => S.lift (B.functor.obj m) fun n =>
            ⟨1, fun _ => m, fun _ => n, fun _ => 𝟙 _, fun f g hfg => by simpa using hfg 0⟩
          map := fun f =>
            { app := fun n => ObjectProperty.homMk ((B.functor.map f).app n)
              naturality := fun _ _ g =>
                ObjectProperty.hom_ext _ ((B.functor.map f).naturality g) }
          map_id := fun m => by
            ext n; exact congrArg (fun t => NatTrans.app t n) (B.functor.map_id m)
          map_comp := fun f g => by
            ext n; exact congrArg (fun t => NatTrans.app t n) (B.functor.map_comp f g) }
      isRightExactBilinear := ⟨fun m => hrex _ (B.isRightExactBilinear.1 m),
        fun n => hrex _ (B.isRightExactBilinear.2 n)⟩
      balancing := fun m c n => S.isoMk (B.balancing m c n)
      balancing_naturality := fun f g l =>
        ObjectProperty.hom_ext _ (B.balancing_naturality f g l)
      pentagon := fun m c c' n => ObjectProperty.hom_ext _ (B.pentagon m c c' n)
      triangle := fun m n => ObjectProperty.hom_ext _ (B.triangle m n) }
  have := h.isEquivalence S.FullSubcategory
  have := h.isEquivalence P
  obtain ⟨G, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := B.postcompFunctor S.FullSubcategory) B'
  let G₁ : (rightExactLinear k P P).FullSubcategory := ⟨G.obj ⋙ S.ι, G.property.comp hι⟩
  let G₀ : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let j : (B.postcompFunctor P).obj G₁ ≅ (B.postcompFunctor P).obj G₀ :=
    TensorCat.BalancedFunctor.isoMk
      (Functor.isoWhiskerRight (TensorCat.BalancedFunctor.functorIso i)
        ((Functor.whiskeringRight N S.FullSubcategory P).obj S.ι))
      fun m c n => congrArg S.ι.map (i.hom.comm m c n)
  let θ : G.obj ⋙ S.ι ≅ 𝟭 P :=
    (rightExactLinear k P P).ι.mapIso ((B.postcompFunctor P).preimageIso j)
  exact boxQuotient_of_iso _ (θ.app X) (G.obj.obj X).property

end Generation

section LinearTransformation

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {M N Q R : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} Q] [Category.{v} R]
  [MonoidalLeftAction E M] [MonoidalLeftAction E N]

/-- A transformation of left linear functors commutes with the lineators. -/
private def IsLin (F G : M ⥤ N) [F.LeftLinear E] [G.LeftLinear E] (η : F ⟶ G) : Prop :=
  ∀ (x : E) (m : M), δₗ F x m ≫ x ⊴ₗ η.app m = η.app (x ⊙ₗ m) ≫ δₗ G x m

private theorem isLin_comp {F G H : M ⥤ N} [F.LeftLinear E] [G.LeftLinear E] [H.LeftLinear E]
    {η : F ⟶ G} {θ : G ⟶ H} (hη : IsLin (E := E) F G η) (hθ : IsLin (E := E) G H θ) :
    IsLin (E := E) F H (η ≫ θ) := fun x m => by
  rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% hη x m, hθ x m, Category.assoc]

private theorem isLin_inv {F G : M ⥤ N} [F.LeftLinear E] [G.LeftLinear E] (i : F ≅ G)
    (h : IsLin (E := E) F G i.hom) : IsLin (E := E) G F i.inv := fun x m => by
  rw [← cancel_epi (i.hom.app (x ⊙ₗ m)), ← reassoc_of% h x m,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  simp

variable [MonoidalLeftAction E Q] [MonoidalLeftAction E R]

private theorem isLin_whiskerRight {F G : M ⥤ N} [F.LeftLinear E] [G.LeftLinear E] (η : F ⟶ G)
    (H : N ⥤ Q) [H.LeftLinear E] (h : IsLin (E := E) F G η) :
    letI := leftLinearComp (C := E) F H
    letI := leftLinearComp (C := E) G H
    IsLin (E := E) (F ⋙ H) (G ⋙ H) (Functor.whiskerRight η H) := fun x m => by
  change (H.map (δₗ F x m) ≫ δₗ H x (F.obj m)) ≫ x ⊴ₗ H.map (η.app m) =
    H.map (η.app (x ⊙ₗ m)) ≫ H.map (δₗ G x m) ≫ δₗ H x (G.obj m)
  rw [Category.assoc, ← δₗ_naturality_right, ← Functor.map_comp_assoc, h x m,
    Functor.map_comp_assoc]

private theorem isLin_whiskerLeft (F : M ⥤ N) [F.LeftLinear E] {G H : N ⥤ Q} [G.LeftLinear E]
    [H.LeftLinear E] (η : G ⟶ H) (h : IsLin (E := E) G H η) :
    letI := leftLinearComp (C := E) F G
    letI := leftLinearComp (C := E) F H
    IsLin (E := E) (F ⋙ G) (F ⋙ H) (Functor.whiskerLeft F η) := fun x m => by
  change (G.map (δₗ F x m) ≫ δₗ G x (F.obj m)) ≫ x ⊴ₗ η.app (F.obj m) =
    η.app (F.obj (x ⊙ₗ m)) ≫ H.map (δₗ F x m) ≫ δₗ H x (F.obj m)
  rw [Category.assoc, h x (F.obj m), η.naturality_assoc]

private theorem isLin_associator (F : M ⥤ N) [F.LeftLinear E] (G : N ⥤ Q) [G.LeftLinear E]
    (H : Q ⥤ R) [H.LeftLinear E] :
    letI := leftLinearComp (C := E) F G
    letI := leftLinearComp (C := E) G H
    letI := leftLinearComp (C := E) (F ⋙ G) H
    letI := leftLinearComp (C := E) F (G ⋙ H)
    IsLin (E := E) ((F ⋙ G) ⋙ H) (F ⋙ G ⋙ H) (Functor.associator F G H).hom := fun x m => by
  change (H.map (G.map (δₗ F x m) ≫ δₗ G x (F.obj m)) ≫ δₗ H x (G.obj (F.obj m))) ≫
      x ⊴ₗ 𝟙 (H.obj (G.obj (F.obj m))) =
    𝟙 _ ≫ H.map (G.map (δₗ F x m)) ≫ H.map (δₗ G x (F.obj m)) ≫ δₗ H x (G.obj (F.obj m))
  simp

end LinearTransformation

namespace BimodCatC

universe z

variable {k : Type z} [Field k] {A E : TensorCatC k}

/-- An isomorphism of 2-morphisms is an isomorphism of their functors. -/
private def natIsoOfIso {P Q : BimodCatC k A E} {F G : P ⟶ Q} (i : F ≅ G) :
    F.toFunctor ≅ G.toFunctor where
  hom := i.hom.1
  inv := i.inv.1
  hom_inv_id := congrArg Subtype.val i.hom_inv_id
  inv_hom_id := congrArg Subtype.val i.inv_hom_id

/-- Let `M` be a module category over `E` with a right adjoint whose unit has adjoints on both
sides, all of whose objects are `x ⊙ₗ p` for one object `p`. Then `M` is a retract of `E`,
through a right exact linear functor. -/
theorem exists_leftModuleRetract {M : BimodCatC k (TensorCatC.vect k) E}
    {R : BimodCatC k E (TensorCatC.vect k)} (adj : Adjunction M R)
    (hu : HasBothAdjoints adj.unit) (p : M.carrier)
    (hp : ∀ m : M.carrier, ∃ x : E.carrier, Nonempty (m ≅ x ⊙ₗ p)) :
    ∃ S : LeftModuleRetract E.carrier M.carrier, IsRightExactLinear k S.functor := by
  obtain ⟨-, g, ⟨adjg⟩⟩ := hu
  let ω : adj.GF.carrier := adj.unit.toFunctor.obj (𝟙_ (TensorCatC.vect k).carrier)
  have : PreservesFiniteColimits g.toFunctor := g.isRightExactLinear.2.2
  have : Projective ω :=
    @projective_of_rightAdjoint _ _ _ _ _ _ (bimoduleFunctorAdjunction adjg) _ _
      (fgModuleCat_projective _)
  -- the value of the unit at the line is a retract of one pure tensor over `p`
  let T : R.carrier ⥤ adj.GF.carrier := adj.compGF.functor.functor.flip.obj p
  have : T.Additive := (adj.compGF.functor.isRightExactBilinear.2 p).1
  obtain ⟨r, s, π, hs⟩ : ∃ (r : R.carrier) (s : ω ⟶ T.obj r) (π : T.obj r ⟶ ω), s ≫ π = 𝟙 ω := by
    obtain ⟨n, c, d, a, ha⟩ := exists_epi_of_isRelativeDeligneKellyProduct
      adj.compGF.isRelativeDeligneKellyProduct ω
    choose x hx using hp
    let S : Fin n → R.carrier := fun i => c i ⊙ᵣ x (d i)
    let j : ∀ i, T.obj (S i) ≅ (adj.compGF.functor.functor.obj (c i)).obj (d i) := fun i =>
      adj.compGF.functor.balancing (c i) (x (d i)) p ≪≫
        (adj.compGF.functor.functor.obj (c i)).mapIso (hx (d i)).some.symm
    have : HasFiniteBiproducts R.carrier := HasFiniteBiproducts.of_hasFiniteCoproducts
    let b : T.obj (⨁ S) ⟶ ω := ∑ i, T.map (biproduct.π S i) ≫ (j i).hom ≫ a i
    have hb : ∀ i, T.map (biproduct.ι S i) ≫ b = (j i).hom ≫ a i := fun i => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [← T.map_comp_assoc, biproduct.ι_π_self, T.map_id, Category.id_comp]
      · intro l _ hl
        rw [← T.map_comp_assoc, biproduct.ι_π_ne S hl.symm, T.map_zero, zero_comp]
      · exact fun h => absurd (Finset.mem_univ i) h
    have : Epi b := ⟨fun f g hfg => ha f g fun i => by
      rw [← cancel_epi (j i).hom, ← Category.assoc, ← Category.assoc, ← hb, Category.assoc,
        Category.assoc, hfg]⟩
    exact ⟨⨁ S, Projective.factorThru (𝟙 ω) b, b, Projective.factorThru_comp _ _⟩
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨e₁, he₁⟩, ⟨-, -, -, hbX, ea, hea⟩, -, ⟨ψ⟩, ⟨e₂, he₂⟩,
    ⟨φ⟩⟩ := adj.left_zigzag
  let H : M.carrier ⥤ adj.FG.carrier := adj.compFG.functor.functor.flip.obj r
  let K : adj.FG.carrier ⥤ E.carrier := adj.counit.toFunctor
  let P : E.carrier ⥤ M.carrier := (Composite.leftUnit M).functor.functor.flip.obj p
  let _ : K.LeftLinear E.carrier := adj.counit.leftLinear
  let _ : P.LeftLinear E.carrier := (Composite.leftUnit M).leftLinear p
  let D : Y.carrier ⥤ M.carrier := h₂.toFunctor
  let U : X.carrier ⥤ M.carrier := a'.toFunctor ⋙ h₂.toFunctor
  let Z : adj.FG.carrier ⥤ Y.carrier := cY.functor.functor.flip.obj p
  let J : adj.GF.carrier → M.carrier ⥤ X.carrier := fun y => cX.functor.functor.flip.obj y
  let o : (TensorCatC.vect k).carrier := 𝟙_ _
  -- `m ↦ m ⊠ ω` is the first functor of the zigzag
  let e₁' : ∀ m : M.carrier, h₁.toFunctor.obj (m ⊙ᵣ o) ≅ (J ω).obj m := fun m => e₁ m o
  have n₁ : ∀ {m m' : M.carrier} (f : m ⟶ m'), h₁.toFunctor.map (f ⊵ᵣ o) ≫ (e₁' m').hom =
      (e₁' m).hom ≫ (J ω).map f := fun {m m'} f => by
    have h := he₁.1 f (𝟙 o)
    have e1 : ((Composite.rightUnit M).functor.functor.obj m').map (𝟙 o) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have e2 : adj.unit.toFunctor.map (𝟙 o) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    rw [e1, e2, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h
    exact h
  let u : J ω ≅ h₁.toFunctor := NatIso.ofComponents
    (fun m => (e₁' m).symm ≪≫ h₁.toFunctor.mapIso (ρᵣ m)) fun {m m'} f => by
      change (J ω).map f ≫ (e₁' m').inv ≫ h₁.toFunctor.map (ρᵣ m').hom =
        ((e₁' m).inv ≫ h₁.toFunctor.map (ρᵣ m).hom) ≫ h₁.toFunctor.map f
      rw [← cancel_epi (e₁' m).hom, ← reassoc_of% n₁ f, Iso.hom_inv_id_assoc, Category.assoc,
        Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
        ← MonoidalRightAction.actionUnitIso_hom_naturality]
  have hu : IsLin (E := E.carrier) (J ω) h₁.toFunctor u.hom := fun x m => by
    have h := he₁.2.2.1 x m o
    have e1 : (cX.functor.functor.map (δₗ (𝟙 M : M ⟶ M).toFunctor x m)).app
        (adj.unit.toFunctor.obj o) = 𝟙 _ :=
      congrArg (fun t => t.app (adj.unit.toFunctor.obj o)) (cX.functor.functor.map_id (x ⊙ₗ m))
    rw [e1] at h
    have c : h₁.toFunctor.map (BimoduleCategory.middleAssocIso x m o).hom ≫
        δₗ h₁.toFunctor x (m ⊙ᵣ o) ≫ x ⊴ₗ (e₁' m).hom =
          (e₁' (x ⊙ₗ m)).hom ≫ δₗ (J ω) x m :=
      h.trans (congrArg (CategoryStruct.comp _) (Category.id_comp _))
    change δₗ (J ω) x m ≫ x ⊴ₗ ((e₁' m).inv ≫ h₁.toFunctor.map (ρᵣ m).hom) =
      ((e₁' (x ⊙ₗ m)).inv ≫ h₁.toFunctor.map (ρᵣ (x ⊙ₗ m)).hom) ≫ δₗ h₁.toFunctor x m
    rw [← cancel_epi (e₁' (x ⊙ₗ m)).hom, ← reassoc_of% c, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_hom_inv_assoc,
      ← δₗ_naturality_right, ← Functor.map_comp_assoc, BimoduleCategory.triangle_right]
  -- the associativity at `r ⊠ p`
  let v : (H ⋙ Z) ⋙ a.toFunctor ≅ J (T.obj r) := NatIso.ofComponents (fun m => ea m r p)
    fun {m m'} f => by
      have h := hea.1 f (𝟙 r) (𝟙 p)
      have e1 : (adj.compFG.functor.functor.obj m').map (𝟙 r) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have e2 : (cY.functor.functor.obj ((adj.compFG.functor.functor.obj m').obj r)).map (𝟙 p) =
          𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      have e3 : (adj.compGF.functor.functor.map (𝟙 r)).app p ≫
          (adj.compGF.functor.functor.obj r).map (𝟙 p) = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.comp_id]
      rw [e1, e2, e3, Category.comp_id, Category.comp_id, CategoryTheory.Functor.map_id,
        Category.comp_id] at h
      exact h
  have hv : IsLin (E := E.carrier) _ _ v.hom := fun x m =>
    (Category.assoc _ _ _).trans (hea.2.2.2.1 x m r p)
  let w : a.toFunctor ⋙ U ≅ D := Functor.isoWhiskerRight (natIsoOfIso ψ) h₂.toFunctor
  have hw : IsLin (E := E.carrier) _ _ w.hom := fun x y => by
    have hψ : (a'.toFunctor.map (δₗ a.toFunctor x y) ≫ δₗ a'.toFunctor x (a.toFunctor.obj y)) ≫
        x ⊴ₗ (natIsoOfIso ψ).hom.app y = (natIsoOfIso ψ).hom.app (x ⊙ₗ y) :=
      (ψ.hom.2.1 x y).trans (Category.comp_id _)
    change (U.map (δₗ a.toFunctor x y) ≫
      h₂.toFunctor.map (δₗ a'.toFunctor x (a.toFunctor.obj y)) ≫
        δₗ h₂.toFunctor x (a'.toFunctor.obj (a.toFunctor.obj y))) ≫
        x ⊴ₗ h₂.toFunctor.map ((natIsoOfIso ψ).hom.app y) =
      h₂.toFunctor.map ((natIsoOfIso ψ).hom.app (x ⊙ₗ y)) ≫ δₗ h₂.toFunctor x y
    rw [← hψ]
    simp only [U, Functor.comp_map, Category.assoc]
    erw [← δₗ_naturality_right, Functor.map_comp_assoc, Functor.map_comp_assoc]
    rfl
  let e : Z ⋙ D ≅ K ⋙ P := NatIso.ofComponents (fun z => e₂ z p) fun {z z'} f => by
    have h := he₂.1 f (𝟙 p)
    have e1 : (cY.functor.functor.obj z').map (𝟙 p) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    have e2 : ((Composite.leftUnit M).functor.functor.obj (adj.counit.toFunctor.obj z')).map
        ((𝟙 M : M ⟶ M).toFunctor.map (𝟙 p)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [e1, e2, Category.comp_id, Category.comp_id] at h
    exact h
  have he : IsLin (E := E.carrier) _ _ e.hom := fun x z =>
    (Category.assoc _ _ _).trans (he₂.2.2.1 x z p)
  let φ' : h₁.toFunctor ⋙ U ≅ (𝟙 M : M ⟶ M).toFunctor := natIsoOfIso φ
  have hφ : IsLin (E := E.carrier) _ _ φ'.hom := fun x m => φ.hom.2.1 x m
  let i₁ : J ω ⋙ U ≅ (𝟙 M : M ⟶ M).toFunctor := Functor.isoWhiskerRight u U ≪≫ φ'
  have hi₁ : IsLin (E := E.carrier) _ _ i₁.hom := isLin_comp (isLin_whiskerRight _ U hu) hφ
  let i₂ : J (T.obj r) ⋙ U ≅ (H ⋙ K) ⋙ P :=
    (Functor.isoWhiskerRight v U).symm ≪≫ Functor.associator (H ⋙ Z) a.toFunctor U ≪≫
      Functor.isoWhiskerLeft (H ⋙ Z) w ≪≫ Functor.associator H Z D ≪≫
      Functor.isoWhiskerLeft H e ≪≫ (Functor.associator H K P).symm
  have hi₂ : IsLin (E := E.carrier) _ _ i₂.hom :=
    isLin_comp (isLin_inv _ (isLin_whiskerRight _ U hv))
      (isLin_comp (isLin_associator (H ⋙ Z) a.toFunctor U)
        (isLin_comp (isLin_whiskerLeft (H ⋙ Z) _ hw)
          (isLin_comp (isLin_associator H Z D)
            (isLin_comp (isLin_whiskerLeft H _ he)
              (isLin_inv _ (isLin_associator H K P))))))
  let t {y y' : adj.GF.carrier} (q : y ⟶ y') : J y ⋙ U ⟶ J y' ⋙ U :=
    Functor.whiskerRight (cX.functor.functor.flip.map q) U
  have ht : ∀ {y y' : adj.GF.carrier} (q : y ⟶ y'), IsLin (E := E.carrier) _ _ (t q) :=
    fun {y y'} q => isLin_whiskerRight _ U fun x m => (hbX.1 x m q).symm
  let incl : (𝟙 M : M ⟶ M).toFunctor ⟶ (H ⋙ K) ⋙ P := i₁.inv ≫ t s ≫ i₂.hom
  let retr : (H ⋙ K) ⋙ P ⟶ (𝟙 M : M ⟶ M).toFunctor := i₂.inv ≫ t π ≫ i₁.hom
  have hincl : IsLin (E := E.carrier) _ _ incl :=
    isLin_comp (isLin_inv _ hi₁) (isLin_comp (ht s) hi₂)
  have hretr : IsLin (E := E.carrier) _ _ retr :=
    isLin_comp (isLin_inv _ hi₂) (isLin_comp (ht π) hi₁)
  have hr : incl ≫ retr = 𝟙 _ := by
    simp only [incl, retr, t, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.whiskerRight_comp_assoc, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id,
      Functor.whiskerRight_id', Category.id_comp, Iso.inv_hom_id]
  refine ⟨{ functor := H ⋙ K
            point := p
            incl := fun m => incl.app m
            retr := fun m => retr.app m
            incl_naturality := fun f => incl.naturality f
            retr_naturality := fun f => retr.naturality f
            incl_retr := fun m => congrArg (fun q => q.app m) hr
            incl_linear := fun x m => ?_
            retr_linear := fun x m => ?_ },
    (adj.compFG.functor.isRightExactBilinear.2 r).comp adj.counit.isRightExactLinear⟩
  · exact (hincl x m).symm.trans (Category.id_comp _)
  · exact ((Category.assoc _ _ _).symm.trans (hretr x m)).trans (Category.comp_id _)

end BimodCatC

end HigherFusion
