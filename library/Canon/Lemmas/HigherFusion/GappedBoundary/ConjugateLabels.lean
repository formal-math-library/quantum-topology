import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Relabelling `Cat_ℂ` by an automorphism of the complex numbers

An automorphism `σ` of the field of complex numbers changes the linear structure of every linear
category, the scalar `z` acting by `σ z`, and leaves functors and transformations as they are. A
presentation of `Cat_ℂ` followed by this change is a presentation of the same 2-category, in which
the number `z` has become the number `σ z`.

## Main definitions

* `AdditionalLemmas.ConjugateLabels.conj σ A`: the category `A` with the scalar `z` acting by `σ z`.
* `AdditionalLemmas.ConjugateLabels.relabel σ P`: the changed labels, a presentation of `Cat_ℂ`.

## Main results

* `AdditionalLemmas.ConjugateLabels.isNumber_relabel`: the numbers after the change.
-/

open CategoryTheory CategoryTheory.Limits Bicategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace AdditionalLemmas.ConjugateLabels

universe v u

variable (σ : ℂ ≃+* ℂ)

section Linear

variable (A : Type u) [Category.{v} A] [Preadditive A]

/-- The linear structure of `A` in which the scalar `z` acts as `σ z` did. -/
abbrev conjLinear [Linear ℂ A] : Linear ℂ A where
  homModule X Y := Module.compHom (X ⟶ Y) (σ : ℂ →+* ℂ)
  smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (σ r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (σ r) g

/-- A linear structure is determined by the modules of morphisms. -/
theorem linear_ext {i j : Linear ℂ A} (h : i.homModule = j.homModule) : i = j := by
  cases i
  cases j
  cases h
  rfl

/-- Changing the scalars back gives the old linear structure. -/
theorem conjLinear_conjLinear_symm [i : Linear ℂ A] :
    @conjLinear σ A _ _ (conjLinear σ.symm A) = i :=
  linear_ext A (funext fun _ => funext fun _ => Module.ext' _ _ fun r f =>
    congrArg (fun t : ℂ => t • f) (σ.symm_apply_apply r))

end Linear

/-- The category `A` with the scalar `z` acting by `σ z`. -/
def conj (A : CatCObj) : CatCObj where
  carrier := A.carrier
  str := A.str
  preadditive := A.preadditive
  linear := conjLinear σ A.carrier
  hasFiniteColimits := A.hasFiniteColimits
  essentiallySmall := A.essentiallySmall

/-- Changing the scalars back gives the old category. -/
theorem conj_conj_symm (A : CatCObj) : conj σ (conj σ.symm A) = A := by
  obtain ⟨⟨C⟩⟩ := A
  unfold conj
  congr 2
  exact conjLinear_conjLinear_symm σ C

variable {A B : CatCObj}

/-- A right exact linear functor between the changed categories. -/
def conjHom (F : A ⟶ B) : conj σ A ⟶ conj σ B where
  functor := F.functor
  additive := F.additive
  linear := ⟨fun f r => F.linear.map_smul f (σ r)⟩
  preservesFiniteColimits := F.preservesFiniteColimits

/-- A natural transformation between the changed functors. -/
def conjTwo {F G : A ⟶ B} (η : F ⟶ G) : conjHom σ F ⟶ conjHom σ G :=
  η

/-- A right exact linear functor between the changed categories is one between the old ones. -/
theorem conjHom_surjective (F : conj σ A ⟶ conj σ B) : ∃ G : A ⟶ B, conjHom σ G = F := by
  let G : A.carrier ⥤ B.carrier := F.functor
  have h {X Y : A.carrier} (f : X ⟶ Y) (r : ℂ) : G.map (σ r • f) = σ r • G.map f :=
    F.linear.map_smul f r
  exact ⟨{ functor := G
           additive := F.additive
           linear := ⟨fun f r => by simpa using h f (σ.symm r)⟩
           preservesFiniteColimits := F.preservesFiniteColimits }, rfl⟩

/-- An isomorphism between the changed functors. -/
def conjIso {F G : A ⟶ B} (e : F ≅ G) : conjHom σ F ≅ conjHom σ G :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- Equivalent categories stay equivalent. -/
theorem nonempty_equivalence_conj (h : Nonempty (Bicategory.Equivalence A B)) :
    Nonempty (Bicategory.Equivalence (conj σ A) (conj σ B)) := by
  obtain ⟨e⟩ := h
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := conjHom σ e.hom) (g := conjHom σ e.inv)
    (conjIso σ e.unit) (conjIso σ e.counit)⟩

/-- Two categories are equivalent exactly when the changed categories are. -/
theorem nonempty_equivalence_conj_iff : Nonempty (Bicategory.Equivalence (conj σ A) (conj σ B)) ↔
    Nonempty (Bicategory.Equivalence A B) := by
  refine ⟨fun h => ?_, nonempty_equivalence_conj σ⟩
  have e (C : CatCObj) : conj σ.symm (conj σ C) = C := conj_conj_symm σ.symm C
  exact e A ▸ e B ▸ nonempty_equivalence_conj σ.symm h

section Unit

/-- The vector space `V` with the scalar `z` acting by `σ z`, as a functor. -/
def conjVect : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ :=
  (ModuleCat.isFG.{0} ℂ).lift
    ((ModuleCat.isFG.{0} ℂ).ι ⋙ ModuleCat.restrictScalars σ.toRingHom) fun V => by
      let f : V →ₛₗ[(σ.symm : ℂ →+* ℂ)] (ModuleCat.restrictScalars σ.toRingHom).obj V.obj :=
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun z v => congrArg (fun t : ℂ => t • v) (σ.apply_symm_apply z).symm }
      exact Module.Finite.of_surjective f fun v => ⟨v, rfl⟩

instance : (conjVect σ).Full :=
  have : (ModuleCat.restrictScalars σ.toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv σ
  Functor.Full.of_comp_faithful_iso ((ModuleCat.isFG.{0} ℂ).liftCompιIso _ _)

instance : (conjVect σ).Faithful :=
  Functor.Faithful.of_comp_iso ((ModuleCat.isFG.{0} ℂ).liftCompιIso _ _)

instance : (conjVect σ).EssSurj where
  mem_essImage V := by
    let e : ((conjVect σ).obj ((conjVect σ.symm).obj V)).obj ≃ₗ[ℂ] V.obj :=
      { toFun := fun v => v
        invFun := fun v => v
        map_add' := fun _ _ => rfl
        map_smul' := fun z v => congrArg (fun t : ℂ => t • (show V.obj from v)) (σ.symm_apply_apply z)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨(conjVect σ.symm).obj V, ⟨(ModuleCat.isFG.{0} ℂ).ι.preimageIso e.toModuleIso⟩⟩

/-- Changing the scalars of vector spaces is an equivalence. -/
theorem isEquivalence_conjVect : (conjVect σ).IsEquivalence where

/-- It is additive. -/
theorem additive_conjVect : (conjVect σ).Additive where

/-- Scalars act on the morphisms between the changed vector spaces by `σ⁻¹`. -/
theorem conjVect_map_smul {V W : FGModuleCat.{0} ℂ} (f : V ⟶ W) (z : ℂ) :
    (conjVect σ).map (z • f) = σ.symm z • (conjVect σ).map f := by
  ext v
  exact congrArg (fun t : ℂ => t • f.hom.hom v) (σ.apply_symm_apply z).symm

end Unit

section Product

open TensorCat

variable (C D P : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [Category.{v} D]
  [Preadditive D] [Linear ℂ D] [Category.{v} P] [Preadditive P] [Linear ℂ P]

/-- The right exact linear functors out of a changed category are those into the category changed
back. -/
theorem rexFunctors_conjLinear (E : Type u) [Category.{v} E] [Preadditive E] [i : Linear ℂ E] :
    @rexFunctors ℂ _ C _ _ (conjLinear σ C) E _ _ i =
      @rexFunctors ℂ _ C _ _ _ E _ _ (conjLinear σ.symm E) := by
  refine funext fun F => propext (and_congr_right fun _ => and_congr_left fun _ => ?_)
  have h₁ : @Functor.Linear ℂ _ C E _ _ _ _ (conjLinear σ C) i F ↔
      ∀ {X Y : C} (f : X ⟶ Y) (r : ℂ), F.map (σ r • f) = r • F.map f :=
    ⟨fun h _ _ f r => @Functor.Linear.map_smul ℂ _ C E _ _ _ _ (conjLinear σ C) i F h _ _ f r,
      fun h => @Functor.Linear.mk ℂ _ C E _ _ _ _ (conjLinear σ C) i F h⟩
  have h₂ : @Functor.Linear ℂ _ C E _ _ _ _ _ (conjLinear σ.symm E) F ↔
      ∀ {X Y : C} (f : X ⟶ Y) (r : ℂ), F.map (r • f) = σ.symm r • F.map f :=
    ⟨fun h _ _ f r => @Functor.Linear.map_smul ℂ _ C E _ _ _ _ _ (conjLinear σ.symm E) F h _ _ f r,
      fun h => @Functor.Linear.mk ℂ _ C E _ _ _ _ _ (conjLinear σ.symm E) F h⟩
  rw [h₁, h₂]
  exact ⟨fun h _ _ f r => by simpa using h f (σ.symm r), fun h _ _ f r => by simpa using h f (σ r)⟩

/-- The same for functors of two variables. -/
theorem rexBifunctors_conjLinear (E : Type u) [Category.{v} E] [Preadditive E] [i : Linear ℂ E] :
    @rexBifunctors ℂ _ C _ _ (conjLinear σ C) D _ _ (conjLinear σ D) E _ _ i =
      @rexBifunctors ℂ _ C _ _ _ D _ _ _ E _ _ (conjLinear σ.symm E) := by
  unfold rexBifunctors
  rw [rexFunctors_conjLinear, rexFunctors_conjLinear]

/-- Restricting a functor to equal properties of objects. -/
theorem isEquivalence_core_lift_congr {X Y : Type*} [Category* X] [Category* Y] (W : X ⥤ Y)
    {p p' : ObjectProperty X} {q q' : ObjectProperty Y} (hp : p = p') (hq : q = q')
    {h : ∀ x, q ((p.ι ⋙ W).obj x)} (h' : ∀ x, q' ((p'.ι ⋙ W).obj x))
    (e : (q.lift (p.ι ⋙ W) h).core.IsEquivalence) :
    (q'.lift (p'.ι ⋙ W) h').core.IsEquivalence := by
  subst hp hq
  exact e

variable {C D P}

/-- A Deligne–Kelly product of two categories is one of the changed categories. -/
theorem isDeligneKellyProduct_conj {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct ℂ T) :
    @IsDeligneKellyProduct ℂ _ C _ _ (conjLinear σ C) D _ _ (conjLinear σ D) P _ _
      (conjLinear σ P) T := by
  have hT : @rexBifunctors ℂ _ C _ _ (conjLinear σ C) D _ _ (conjLinear σ D) P _ _
      (conjLinear σ P) T := by
    rw [rexBifunctors_conjLinear]
    exact (conjLinear_conjLinear_symm σ.symm P).symm ▸ h.rexBifunctor
  refine @IsDeligneKellyProduct.mk ℂ _ C _ _ (conjLinear σ C) D _ _ (conjLinear σ D) P _ _
      (conjLinear σ P) T h.hasFiniteColimits hT fun E _ _ i _ => ?_
  exact isEquivalence_core_lift_congr _ (rexFunctors_conjLinear σ P E).symm
    (rexBifunctors_conjLinear σ C D E).symm _
    (@IsDeligneKellyProduct.isEquivalence ℂ _ C _ _ _ D _ _ _ P _ _ _ T h E _ _
      (conjLinear σ.symm E) _)

/-- Two changed categories with a product of them. -/
def conjProducts (τ : CatCProducts) : CatCProducts :=
  ⟨conj σ τ.1, conj σ τ.2.1, conj σ τ.2.2.1, τ.2.2.2.1, @isDeligneKellyProduct_conj σ τ.1.carrier
    τ.2.1.carrier τ.2.2.1.carrier _ _ τ.1.linear _ _ τ.2.1.linear _ _ τ.2.2.1.linear _ τ.2.2.2.2⟩

/-- Functors between products, between the changed ones. -/
def conjProductHom {τ τ' : CatCProducts} (p : CatCProductHom τ τ') :
    CatCProductHom (conjProducts σ τ) (conjProducts σ τ') :=
  ⟨conjHom σ p.1, conjHom σ p.2.1, conjHom σ p.2.2.1, p.2.2.2⟩

/-- Transformations between products, between the changed ones. -/
def conjProductHomTwo {τ τ' : CatCProducts} {p q : CatCProductHom τ τ'}
    (s : CatCProductHomTwo p q) : CatCProductHomTwo (conjProductHom σ p) (conjProductHom σ q) :=
  ⟨(conjTwo σ s.1.1, conjTwo σ s.1.2.1, conjTwo σ s.1.2.2), s.2⟩

/-- A product with exchanged factors, of the changed categories. -/
def conjExchanges (β : CatCExchanges) : CatCExchanges :=
  ⟨conjProducts σ β.1, ⟨β.2.1.1, @isDeligneKellyProduct_conj σ β.1.2.1.carrier β.1.1.carrier
    β.1.2.2.1.carrier _ _ β.1.2.1.linear _ _ β.1.1.linear _ _ β.1.2.2.1.linear _ β.2.1.2⟩, β.2.2⟩

end Product

/-- A family of products with other indices. -/
theorem isSymmetricTensorFamily_reindex {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)}
    {T : Type*} {S : T → T → Type*} {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    (h : TensorCat.IsSymmetricTensorFamily A (B := PEmpty.{1}) PEmpty.elim PEmpty.elim F G K Fm Gm
      Km (·.elim) (·.elim) (·.elim))
    {T' : Type*} {S' : T' → T' → Type*} (t : T' → T) (s : ∀ {τ τ'}, S' τ τ' → S (t τ) (t τ')) :
    TensorCat.IsSymmetricTensorFamily A (B := PEmpty.{1}) PEmpty.elim PEmpty.elim (fun τ => F (t τ))
      (fun τ => G (t τ)) (fun τ => K (t τ)) (fun {τ τ'} (p : S' τ τ') => Fm (s p))
      (fun p => Gm (s p)) (fun p => Km (s p)) (·.elim) (·.elim) (·.elim) := by
  obtain ⟨h₀, w, a, b, c, h₁, -⟩ := h
  exact ⟨h₀, fun τ => w (t τ), fun τ => a (t τ), fun τ => b (t τ), fun τ => c (t τ),
    fun p => h₁ (s p), fun β => β.elim⟩

/-- Linearly equivalent categories are equivalent in `Cat_ℂ`. -/
theorem nonempty_equivalence_catCObj {A B : CatCObj} {F : A.carrier ⥤ B.carrier}
    (_ : F.IsEquivalence) (_ : F.Additive) (_ : F.Linear ℂ) :
    Nonempty (Bicategory.Equivalence A B) := by
  let e := F.asEquivalence
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear ℂ := ‹F.Linear ℂ›
  have : e.inverse.Additive := e.inverse_additive
  have : e.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e
  let f : A ⟶ B := { functor := F }
  let g : B ⟶ A := { functor := e.inverse }
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (⟨e.unit, e.unitInv, e.unitIso.hom_inv_id, e.unitIso.inv_hom_id⟩ : 𝟙 A ≅ f ≫ g)
    (⟨e.counit, e.counitInv, e.counitIso.hom_inv_id, e.counitIso.inv_hom_id⟩ : g ≫ f ≅ 𝟙 B)⟩

/-- The changed category of vector spaces is the category of vector spaces. -/
theorem nonempty_equivalence_conj_catCVect :
    Nonempty (Bicategory.Equivalence catCVect (conj σ catCVect)) :=
  nonempty_equivalence_catCObj (A := catCVect) (B := conj σ catCVect) (F := conjVect σ.symm)
    (isEquivalence_conjVect σ.symm) (additive_conjVect σ.symm)
    ⟨fun f z => conjVect_map_smul σ.symm f z⟩

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- A presentation of `Cat_ℂ` after changing the scalars by `σ`. -/
def relabel : CatCPresentation K where
  obj A := P.obj (conj σ A)
  one F := P.one (conjHom σ F)
  two η := P.two (conjTwo σ η)
  isCatC :=
    { one_id := fun A => P.isCatC.one_id (conj σ A)
      two_id := fun F => P.isCatC.two_id (conjHom σ F)
      composition := fun A B C => by
        obtain ⟨t, a, b, c, h⟩ := P.isCatC.composition (conj σ A) (conj σ B) (conj σ C)
        exact ⟨fun p => t (conjHom σ p.1, conjHom σ p.2), fun p => a _, fun p => b _, fun p => c _,
          fun {p q} η θ => h (p := (conjHom σ p.1, conjHom σ p.2))
            (q := (conjHom σ q.1, conjHom σ q.2)) (conjTwo σ η) (conjTwo σ θ)⟩
      two_comp := fun η θ => P.isCatC.two_comp (conjTwo σ η) (conjTwo σ θ)
      obj_essSurj := fun x => by
        obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x
        exact ⟨conj σ.symm A, (conj_conj_symm σ A).symm ▸ hA⟩
      one_essSurj := fun x => by
        obtain ⟨F, hF⟩ := P.isCatC.one_essSurj x
        obtain ⟨G, rfl⟩ := conjHom_surjective σ F
        exact ⟨G, hF⟩
      two_bijective := fun F G => P.isCatC.two_bijective (conjHom σ F) (conjHom σ G)
      obj_equiv_iff := P.isCatC.obj_equiv_iff.trans (nonempty_equivalence_conj_iff σ)
      one_equiv_iff := P.isCatC.one_equiv_iff.trans
        ⟨fun ⟨e⟩ => ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩, fun ⟨e⟩ => ⟨conjIso σ e⟩⟩
      two_discrete := fun F G => P.isCatC.two_discrete (conjHom σ F) (conjHom σ G)
      product := by
        obtain ⟨h₁, h₂, ⟨h₃, t, a, b, c, h₄, h₅⟩, h₆⟩ := P.isCatC.product
        refine ⟨h₁, ?_, ⟨h₃, fun τ => t (conjProducts σ τ), fun τ => a _, fun τ => b _,
          fun τ => c _, fun s => h₄ (conjProductHom σ s), fun β => h₅ (conjExchanges σ β)⟩, ?_⟩
        · exact ⟨h₂.1, h₂.2.imp fun e he =>
            FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_trans_of_isCompleteNFoldSegal
              (h₁.2 (1 : ℕ)) he (P.isCatC.obj_equiv_iff.2 (nonempty_equivalence_conj_catCVect σ))⟩
        · exact fun τ τ' => isSymmetricTensorFamily_reindex
            (h₆ (conjProducts σ τ) (conjProducts σ τ')) (conjProductHom σ) (conjProductHomTwo σ) }

variable {P} in
/-- After the change of the labels by `σ` the number `z` is the number `σ z`. -/
theorem isNumber_relabel {x : (K.obj (1 : ℕ)).Obj} {z : ℂ} {ℓ : (endId (K.obj (1 : ℕ)) x).Obj}
    (h : P.IsNumber z ℓ) : (relabel σ P).IsNumber (σ z) ℓ := by
  obtain ⟨A, γ, h₀, h₁, ℓ', t, i, hi⟩ := h
  obtain ⟨A, rfl⟩ : ∃ B, conj σ B = A := ⟨_, conj_conj_symm σ A⟩
  exact ⟨A, γ, h₀, h₁, ℓ', t, i, hi⟩

end AdditionalLemmas.ConjugateLabels

end
