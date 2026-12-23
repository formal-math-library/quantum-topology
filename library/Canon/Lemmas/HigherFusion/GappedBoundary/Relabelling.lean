/-
Presentations of Cat_ℂ in which the complex numbers are read through an automorphism.
-/
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj

/-!
# Relabelling the cells of `Cat_ℂ`

Let `s` be an automorphism of the field of complex numbers. It need not be continuous. In the
twist of a complex linear category the number `r` acts as `s r` acts in the category itself. If
every cell of a presented `Cat_ℂ` is named after the twist of its label, the result is again a
presentation of `Cat_ℂ`, of the same 2-category. It differs from the first one in the numbers
among the 2-morphisms, to which `s` is applied.

## Main definitions

* `Supplements.CatCTwist.twist s A`: the twist of a complex linear category.
* `Supplements.CatCTwist.relabel s P`: the presentation by twists.

## Main results

* `Supplements.CatCTwist.twist_twist`: the twists by `s` and by its inverse cancel.
* `Supplements.CatCTwist.relabel_two_scalarTwo`: the numbers in the new presentation.
-/

open CategoryTheory Limits Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion TensorCat

noncomputable section

namespace Supplements.CatCTwist

universe v u

variable (s : ℂ ≃+* ℂ)

section Linear

/-- The linear structure on `C` in which the number `r` acts as `s r`. -/
@[reducible]
def twistLinear (C : Type u) [Category.{v} C] [Preadditive C] [L : Linear ℂ C] : Linear ℂ C where
  homModule _ _ := Module.compHom _ (s : ℂ →+* ℂ)
  smul_comp X Y Z r f g := L.smul_comp X Y Z (s r) f g
  comp_smul X Y Z f r g := L.comp_smul X Y Z f (s r) g

/-- The twists by `s` and by its inverse cancel. -/
theorem twistLinear_twistLinear (C : Type u) [Category.{v} C] [Preadditive C] [L : Linear ℂ C] :
    @twistLinear s C _ _ (twistLinear s.symm C) = L := by
  cases L with
  | mk h₁ h₂ h₃ =>
    unfold twistLinear
    congr 1
    funext X Y
    apply Module.ext
    ext r f
    exact congrArg (fun r : ℂ => r • f) (s.symm_apply_apply r)

variable {C D P : Type u} [Category.{v} C] [Preadditive C] [LC : Linear ℂ C]
  [Category.{v} D] [Preadditive D] [LD : Linear ℂ D] [Category.{v} P] [Preadditive P]
  [LP : Linear ℂ P]

/-- A linear functor is linear for the twisted structures. -/
theorem linear_twist (F : C ⥤ D) (h : F.Linear ℂ) :
    @Functor.Linear ℂ _ C D _ _ _ _ (twistLinear s C) (twistLinear s D) F :=
  @Functor.Linear.mk _ _ _ _ _ _ _ _ (twistLinear s C) (twistLinear s D) _
    fun f r => h.map_smul f (s r)

/-- A functor is linear for the twisted structures exactly when it is linear. -/
theorem linear_twist_iff (F : C ⥤ D) :
    @Functor.Linear ℂ _ C D _ _ _ _ (twistLinear s C) (twistLinear s D) F ↔ F.Linear ℂ := by
  refine ⟨fun h => ?_, linear_twist s F⟩
  have h' := @linear_twist s.symm C D _ _ (twistLinear s C) _ _ (twistLinear s D) F h
  have e (E : Type u) [Category.{v} E] [Preadditive E] [L : Linear ℂ E] :
      @twistLinear s.symm E _ _ (twistLinear s E) = L :=
    twistLinear_twistLinear s.symm E
  rwa [e, e] at h'

/-- The twists have the same right exact functors. -/
theorem rexFunctors_twist :
    @rexFunctors ℂ _ C _ _ (twistLinear s C) D _ _ (twistLinear s D) = rexFunctors ℂ C D := by
  funext F
  exact propext (and_congr_right fun _ => and_congr_left fun _ => linear_twist_iff s F)

/-- The twists have the same right exact functors of two variables. -/
theorem rexBifunctors_twist :
    @rexBifunctors ℂ _ C _ _ (twistLinear s C) D _ _ (twistLinear s D) P _ _ (twistLinear s P) =
      rexBifunctors ℂ C D P := by
  funext F
  unfold rexBifunctors
  rw [rexFunctors_twist, rexFunctors_twist]

/-- An equivalence between the groupoids of two full subcategories is one also if the subcategories
are given by other predicates with the same meaning. -/
private theorem isEquivalence_core_lift {X Y : Type*} [Category X] [Category Y] (G : X ⥤ Y)
    {Q Q' : ObjectProperty X} {R R' : ObjectProperty Y} (hQ : Q = Q') (hR : R = R')
    (h : ∀ x : Q.FullSubcategory, R ((Q.ι ⋙ G).obj x))
    (h' : ∀ x : Q'.FullSubcategory, R' ((Q'.ι ⋙ G).obj x))
    (he : (R.lift (Q.ι ⋙ G) h).core.IsEquivalence) :
    (R'.lift (Q'.ι ⋙ G) h').core.IsEquivalence := by
  subst hQ hR
  exact he

/-- A Deligne–Kelly product is one of the twists. -/
theorem isDeligneKellyProduct_twist {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct ℂ T) :
    @IsDeligneKellyProduct ℂ _ C _ _ (twistLinear s C) D _ _ (twistLinear s D) P _ _
      (twistLinear s P) T := by
  refine @IsDeligneKellyProduct.mk ℂ _ C _ _ (twistLinear s C) D _ _ (twistLinear s D) P _ _
    (twistLinear s P) T h.hasFiniteColimits
    ((@rexBifunctors_twist s C D P _ _ LC _ _ LD _ _ LP).symm ▸ h.rexBifunctor) ?_
  intro E _ _ L _
  have e₁ : @rexFunctors ℂ _ P _ _ LP E _ _ (twistLinear s.symm E) =
      @rexFunctors ℂ _ P _ _ (twistLinear s P) E _ _ L := by
    conv_rhs => rw [← twistLinear_twistLinear s E]
    exact (@rexFunctors_twist s P E _ _ LP _ _ (twistLinear s.symm E)).symm
  have e₂ : @rexBifunctors ℂ _ C _ _ LC D _ _ LD E _ _ (twistLinear s.symm E) =
      @rexBifunctors ℂ _ C _ _ (twistLinear s C) D _ _ (twistLinear s D) E _ _ L := by
    conv_rhs => rw [← twistLinear_twistLinear s E]
    exact (@rexBifunctors_twist s C D E _ _ LC _ _ LD _ _ (twistLinear s.symm E)).symm
  exact isEquivalence_core_lift _ e₁ e₂ _ _ (@IsDeligneKellyProduct.isEquivalence ℂ _ C _ _ LC D _ _
    LD P _ _ LP T h E _ _ (twistLinear s.symm E) _)

end Linear

section Cells

/-- The twist of an object of `Cat_ℂ`: the number `r` acts as `s r`. -/
def twist (A : CatCObj) : CatCObj :=
  { carrier := A.carrier, str := A.str, preadditive := A.preadditive
    linear := twistLinear s A.carrier, hasFiniteColimits := A.hasFiniteColimits
    essentiallySmall := A.essentiallySmall }

/-- The twists by `s` and by its inverse cancel. -/
theorem twist_twist (A : CatCObj) : twist s (twist s.symm A) = A := by
  obtain ⟨⟨C⟩⟩ := A
  unfold twist
  congr 2
  exact twistLinear_twistLinear s _

variable {A B : CatCObj}

/-- A right exact linear functor between the twists. -/
def twistOne (F : A ⟶ B) : twist s A ⟶ twist s B :=
  { functor := F.functor, additive := F.additive, linear := linear_twist s F.functor F.linear
    preservesFiniteColimits := F.preservesFiniteColimits }

/-- Every right exact linear functor between the twists is one between the categories. -/
def untwistOne (F : twist s A ⟶ twist s B) : A ⟶ B :=
  { functor := F.functor, additive := F.additive
    linear := (@linear_twist_iff s A.carrier B.carrier A.str A.preadditive A.linear B.str
      B.preadditive B.linear F.functor).1 F.linear
    preservesFiniteColimits := F.preservesFiniteColimits }

/-- A natural transformation, between functors of the twists. -/
def twistTwo {F G : A ⟶ B} (η : F ⟶ G) : twistOne s F ⟶ twistOne s G := η

/-- A natural isomorphism, between functors of the twists. -/
def twistIso {F G : A ⟶ B} (η : F ≅ G) : twistOne s F ≅ twistOne s G :=
  ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩

/-- An equivalence of categories is one of their twists. -/
def twistEquivalence (e : Bicategory.Equivalence A B) :
    Bicategory.Equivalence (twist s A) (twist s B) :=
  .mkOfAdjointifyCounit (f := twistOne s e.hom) (g := twistOne s e.inv) (twistIso s e.unit)
    (twistIso s e.counit)

end Cells

section VectorSpaces

/-- The vector space `V` on which the number `r` acts as `s r`. -/
def TwistedSpace (_ : ℂ ≃+* ℂ) (V : Type) : Type := V

variable (V : Type) [AddCommGroup V]

instance : AddCommGroup (TwistedSpace s V) :=
  inferInstanceAs (AddCommGroup V)

variable [Module ℂ V]

instance : Module ℂ (TwistedSpace s V) :=
  Module.compHom V (s : ℂ →+* ℂ)

instance [Module.Finite ℂ V] : Module.Finite ℂ (TwistedSpace s V) := by
  have : RingHomSurjective (s.symm : ℂ →+* ℂ) := ⟨s.symm.surjective⟩
  let f : V →ₛₗ[(s.symm : ℂ →+* ℂ)] TwistedSpace s V :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => congrArg (fun r : ℂ => r • x) (s.apply_symm_apply r).symm }
  exact Module.Finite.of_surjective f fun x => ⟨x, rfl⟩

/-- Two opposite twists of a vector space cancel. -/
def twistedSpaceTwice : TwistedSpace s.symm (TwistedSpace s V) ≃ₗ[ℂ] V where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := congrArg (fun r : ℂ => r • (show V from x)) (s.apply_symm_apply r)

/-- The twists of finite-dimensional vector spaces and of their linear maps. -/
def twistSpaces : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ where
  obj M := FGModuleCat.of ℂ (TwistedSpace s M)
  map f := FGModuleCat.ofHom
    { toFun := fun x => f.hom.hom x
      map_add' := fun x y => f.hom.hom.map_add x y
      map_smul' := fun r x => f.hom.hom.map_smul (s r) x }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Two opposite twists of vector spaces cancel. -/
def twistSpacesTwice : twistSpaces s ⋙ twistSpaces s.symm ≅ 𝟭 (FGModuleCat.{0} ℂ) :=
  NatIso.ofComponents (fun M => (twistedSpaceTwice s M).toFGModuleCatIso) fun _ => rfl

instance : (twistSpaces s).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (twistSpaces s) (twistSpaces s.symm) (twistSpacesTwice s).symm
    (twistSpacesTwice s.symm)).isEquivalence_functor

instance : (twistSpaces s).Additive where
  map_add := rfl

/-- The category of vector spaces is linearly equivalent to its twist. -/
def twistVect : Bicategory.Equivalence catCVect (twist s catCVect) :=
  .mkOfAdjointifyCounit
    (f :=
      { functor := twistSpaces s.symm
        additive := inferInstanceAs (twistSpaces s.symm).Additive
        linear := @Functor.Linear.mk _ _ _ _ _ _ _ _ _ (twistLinear s (FGModuleCat.{0} ℂ)) _
          fun f r => by
            apply FGModuleCat.hom_ext
            ext x
            exact congrArg (fun r : ℂ => r • f.hom.hom x) (s.symm_apply_apply r).symm
        preservesFiniteColimits :=
          inferInstanceAs (PreservesFiniteColimits (twistSpaces s.symm)) })
    (g :=
      { functor := twistSpaces s
        additive := inferInstanceAs (twistSpaces s).Additive
        linear := @Functor.Linear.mk _ _ _ _ _ _ _ _ (twistLinear s (FGModuleCat.{0} ℂ)) _ _
          fun _ _ => rfl
        preservesFiniteColimits := inferInstanceAs (PreservesFiniteColimits (twistSpaces s)) })
    ⟨(twistSpacesTwice s.symm).inv, (twistSpacesTwice s.symm).hom,
      (twistSpacesTwice s.symm).inv_hom_id, (twistSpacesTwice s.symm).hom_inv_id⟩
    ⟨(twistSpacesTwice s).hom, (twistSpacesTwice s).inv, (twistSpacesTwice s).hom_inv_id,
      (twistSpacesTwice s).inv_hom_id⟩

end VectorSpaces

section Products

/-- A Deligne–Kelly product of two categories is one of their twists. -/
def twistProduct {A B E : CatCObj} (T : CatCProduct A B E) :
    CatCProduct (twist s A) (twist s B) (twist s E) :=
  ⟨T.1, @isDeligneKellyProduct_twist s A.carrier B.carrier E.carrier A.str A.preadditive A.linear
    B.str B.preadditive B.linear E.str E.preadditive E.linear T.1 T.2⟩

/-- The twists of two categories and of their product. -/
def twistProducts (τ : CatCProducts) : CatCProducts :=
  ⟨twist s τ.1, twist s τ.2.1, twist s τ.2.2.1, twistProduct s τ.2.2.2⟩

/-- Functors on the factors and on the products, between the twists. -/
def twistProductHom {τ τ' : CatCProducts} (p : CatCProductHom τ τ') :
    CatCProductHom (twistProducts s τ) (twistProducts s τ') :=
  ⟨twistOne s p.1, twistOne s p.2.1, twistOne s p.2.2.1, p.2.2.2⟩

/-- Transformations on the factors and on the products, between the twists. -/
def twistProductHomTwo {τ τ' : CatCProducts} {p q : CatCProductHom τ τ'}
    (η : CatCProductHomTwo p q) :
    CatCProductHomTwo (twistProductHom s p) (twistProductHom s q) :=
  ⟨(twistTwo s η.1.1, twistTwo s η.1.2.1, twistTwo s η.1.2.2), η.2⟩

/-- An exchange of the factors, for the twists. -/
def twistExchange (β : CatCExchanges) : CatCExchanges :=
  ⟨twistProducts s β.1, twistProduct s β.2.1, ⟨β.2.2.down⟩⟩

end Products

section Families

/-- A family of products with exchanges stays one if its members are named otherwise. -/
theorem isSymmetricProduct_reindex {W V V₃ : Type*} [Category W] [Category V] [Category V₃]
    {Φ₁ Φ₂ : W ⥤ V} {Φ₃ : W ⥤ V₃} {σ : W ⥤ W}
    {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p} {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p}
    {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p}
    {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G : T → V} {K : T → V₃}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')} {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')}
    {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
    {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)}
    (h : TCPresentation.IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb)
    {T' : Type*} {S' : T' → T' → Type*} {B' : Type*} (l' r' : B' → T') (f : T' → T)
    (fm : ∀ {τ τ' : T'}, S' τ τ' → S (f τ) (f τ'))
    (Fb' : ∀ β : B', G (f (l' β)) ⟶ F (f (r' β)))
    (Gb' : ∀ β : B', F (f (l' β)) ⟶ G (f (r' β))) (Kb' : ∀ β : B', K (f (l' β)) ⟶ K (f (r' β)))
    (hb : ∀ β' : B', ∃ β : B, ∃ (_ : l β = f (l' β')) (_ : r β = f (r' β')),
      Fb β ≍ Fb' β' ∧ Gb β ≍ Gb' β' ∧ Kb β ≍ Kb' β') :
    TCPresentation.IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l' r' (fun τ => F (f τ))
      (fun τ => G (f τ)) (fun τ => K (f τ)) (fun s => Fm (fm s)) (fun s => Gm (fm s))
      (fun s => Km (fm s)) Fb' Gb' Kb' := by
  obtain ⟨t, a, b, c, hs, hβ⟩ := h
  refine ⟨fun τ => t (f τ), fun τ => a (f τ), fun τ => b (f τ), fun τ => c (f τ),
    fun s => hs (fm s), fun β' => ?_⟩
  obtain ⟨β, hl, hr, e₁, e₂, e₃⟩ := hb β'
  have key : ∀ (p q : T) (_ : p = f (l' β')) (_ : q = f (r' β')) (x₁ : G p ⟶ F q)
      (x₂ : F p ⟶ G q) (x₃ : K p ⟶ K q), x₁ ≍ Fb' β' → x₂ ≍ Gb' β' → x₃ ≍ Kb' β' →
      (∃ e : σ.obj (t p) ⟶ t q, Φ₁.map e ≫ (a q).hom = eqToHom (h₁ _) ≫ (b p).hom ≫ x₁ ∧
        Φ₂.map e ≫ (b q).hom = eqToHom (h₂ _) ≫ (a p).hom ≫ x₂ ∧
          Φ₃.map e ≫ (c q).hom = eqToHom (h₃ _) ≫ (c p).hom ≫ x₃) →
      ∃ e : σ.obj (t (f (l' β'))) ⟶ t (f (r' β')),
        Φ₁.map e ≫ (a _).hom = eqToHom (h₁ _) ≫ (b _).hom ≫ Fb' β' ∧
        Φ₂.map e ≫ (b _).hom = eqToHom (h₂ _) ≫ (a _).hom ≫ Gb' β' ∧
          Φ₃.map e ≫ (c _).hom = eqToHom (h₃ _) ≫ (c _).hom ≫ Kb' β' := by
    rintro p q rfl rfl x₁ x₂ x₃ e₁ e₂ e₃ h
    obtain rfl := eq_of_heq e₁
    obtain rfl := eq_of_heq e₂
    obtain rfl := eq_of_heq e₃
    exact h
  exact key _ _ hl hr _ _ _ e₁ e₂ e₃ (hβ β)

end Families

section Presentation

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The presentation in which each cell is named after the twist of its label. -/
def relabel : CatCPresentation K where
  obj A := P.obj (twist s A)
  one F := P.one (twistOne s F)
  two η := P.two (twistTwo s η)
  isCatC :=
    { one_id := fun A => P.isCatC.one_id (twist s A)
      two_id := fun F => P.isCatC.two_id (twistOne s F)
      composition := fun A B C => by
        obtain ⟨t, a, b, c, h⟩ := P.isCatC.composition (twist s A) (twist s B) (twist s C)
        exact ⟨fun p => t (twistOne s p.1, twistOne s p.2),
          fun p => a (twistOne s p.1, twistOne s p.2),
          fun p => b (twistOne s p.1, twistOne s p.2),
          fun p => c (twistOne s p.1, twistOne s p.2),
          fun {p q} η θ => h (p := (twistOne s p.1, twistOne s p.2))
            (q := (twistOne s q.1, twistOne s q.2)) (twistTwo s η) (twistTwo s θ)⟩
      two_comp := fun η θ => P.isCatC.two_comp (twistTwo s η) (twistTwo s θ)
      obj_essSurj := fun x => by
        obtain ⟨A, h⟩ := P.isCatC.obj_essSurj x
        exact ⟨twist s.symm A, (twist_twist s A).symm ▸ h⟩
      one_essSurj := fun x => by
        obtain ⟨F, h⟩ := P.isCatC.one_essSurj x
        exact ⟨untwistOne s F, h⟩
      two_bijective := fun F G => P.isCatC.two_bijective (twistOne s F) (twistOne s G)
      obj_equiv_iff := fun {A B} => by
        refine P.isCatC.obj_equiv_iff.trans ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨twistEquivalence s e⟩⟩
        have e' := twistEquivalence s.symm e
        have h (A : CatCObj) : twist s.symm (twist s A) = A := twist_twist s.symm A
        rw [h, h] at e'
        exact ⟨e'⟩
      one_equiv_iff := P.isCatC.one_equiv_iff.trans
        ⟨fun ⟨e⟩ => ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩, fun ⟨e⟩ => ⟨twistIso s e⟩⟩
      two_discrete := fun F G => P.isCatC.two_discrete (twistOne s F) (twistOne s G)
      product := by
        obtain ⟨hK, ⟨h, e, he⟩, h₁, h₂⟩ := P.isCatC.product
        refine ⟨hK, ⟨h, e, ?_⟩, ⟨h₁.1, ?_⟩, fun τ τ' => ?_⟩
        · exact FurtherTheory.FusionLoops.HigherCat.IsEquivalentObj.trans_of_isNFoldSegal
            (P.monoidal.2 (1 : ℕ)).1 he (P.isCatC.obj_equiv_iff.2 ⟨twistVect s⟩)
        · exact isSymmetricProduct_reindex h₁.2 (fun β : CatCExchanges => β.1)
            (fun β => ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩) (twistProducts s)
            (fun p => twistProductHom s p) _ _ _
            fun β => ⟨twistExchange s β, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
        · have h := h₂ (twistProducts s τ) (twistProducts s τ')
          exact ⟨h.1, isSymmetricProduct_reindex h.2 (B' := PEmpty.{1}) PEmpty.elim PEmpty.elim
            (fun p : CatCProductHom τ τ' => twistProductHom s p)
            (fun η => twistProductHomTwo s η) _ _ _ fun β => β.elim⟩ }

/-- The endomorphism of a functor that multiplies by the number `r`. -/
def scalarTwo {A B : CatCObj} (r : ℂ) (F : A ⟶ B) : F ⟶ F where
  app X := r • 𝟙 (F.functor.obj X)
  naturality _ _ _ := by simp

/-- The 2-morphism that is `r` times an identity in the new presentation is `s⁻¹ r` times one in the
old. -/
theorem relabel_two_scalarTwo {A B : CatCObj} (r : ℂ) (F : A ⟶ B) :
    (relabel s P).two (scalarTwo r F) = P.two (scalarTwo (s.symm r) (twistOne s F)) := by
  refine congrArg (fun η : twistOne s F ⟶ twistOne s F => P.two η)
    (NatTrans.ext (funext fun X => ?_))
  exact congrArg (fun r : ℂ => r • 𝟙 (F.functor.obj X)) (s.apply_symm_apply r).symm

end Presentation

end Supplements.CatCTwist

end
