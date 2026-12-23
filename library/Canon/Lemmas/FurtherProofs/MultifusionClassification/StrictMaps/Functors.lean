/-
Strictly equivariant maps of nerves of categories are equivariant functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FamilyMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps

/-!
# Strictly equivariant maps of nerves

A map of nerves of categories, in any universes, is given by a functor. So the strictly equivariant
maps between the nerves of two categories with an involution form the nerve of the category of
equivariant functors.

## Main results

* `exists_functor_of_strings`: a map of strings of morphisms that is compatible with simplicial
  operators is given by a functor.
* `isIso_familyValue`: the map from the nerve of the category of equivariant functors to the space
  of strictly equivariant maps is an isomorphism.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

section Strings

variable {J C : Type*} [Category* J] [Category* C]

/-- Functors with the same values at strings are equal. -/
theorem functor_ext_of_strings {F G : J ⥤ C}
    (h : ∀ (n : ℕ) (x : ComposableArrows J n), x ⋙ F = x ⋙ G) : F = G :=
  Functor.hext (fun j => Functor.congr_obj (h 0 (ComposableArrows.mk₀ j)) 0) fun _ _ f =>
    Functor.hcongr_hom (h 1 (ComposableArrows.mk₁ f)) (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)

/-- A map of strings that is compatible with simplicial operators is given by a functor. -/
theorem exists_functor_of_strings
    (a : ∀ ⦃n : SimplexCategory⦄, ComposableArrows J n.len → ComposableArrows C n.len)
    (ha : ∀ ⦃m n : SimplexCategory⦄ (φ : m ⟶ n) (x : ComposableArrows J n.len),
      a (φ.toOrderHom.monotone.functor ⋙ x) = φ.toOrderHom.monotone.functor ⋙ a x) :
    ∃ F : J ⥤ C, ∀ (n : SimplexCategory) (x : ComposableArrows J n.len), a x = x ⋙ F := by
  let F₀ (j : J) : C := (a (n := ⦋0⦌) (ComposableArrows.mk₀ j)).obj 0
  have h₀ (n : SimplexCategory) (x : ComposableArrows J n.len) (i : Fin (n.len + 1)) :
      F₀ (x.obj i) = (a x).obj i := by
    have e : ComposableArrows.mk₀ (x.obj i) =
        (SimplexCategory.const ⦋0⦌ n i).toOrderHom.monotone.functor ⋙ x :=
      ComposableArrows.ext₀ rfl
    exact (Functor.congr_obj (congrArg (a (n := ⦋0⦌)) e) 0).trans
      (Functor.congr_obj (ha (SimplexCategory.const ⦋0⦌ n i) x) 0)
  let F₁ {i j : J} (f : i ⟶ j) : F₀ i ⟶ F₀ j :=
    cast (congrArg₂ (· ⟶ ·) (h₀ ⦋1⦌ (ComposableArrows.mk₁ f) 0).symm
      (h₀ ⦋1⦌ (ComposableArrows.mk₁ f) 1).symm)
      ((a (n := ⦋1⦌) (ComposableArrows.mk₁ f)).map (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1))
  have h₁ (n : SimplexCategory) (x : ComposableArrows J n.len) {i j : Fin (n.len + 1)}
      (f : i ⟶ j) : F₁ (x.map f) ≍ (a x).map f := by
    have e : ComposableArrows.mk₁ (x.map f) =
        (SimplexCategory.mkOfLe i j (leOfHom f)).toOrderHom.monotone.functor ⋙ x :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (cast_heq _ _).trans ((Functor.hcongr_hom (congrArg (a (n := ⦋1⦌)) e)
      (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)).trans
        (Functor.hcongr_hom (ha (SimplexCategory.mkOfLe i j (leOfHom f)) x)
          (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)))
  refine ⟨{ obj := F₀
            map := F₁
            map_id := fun j => ?_
            map_comp := fun f g => ?_ }, fun n x => ?_⟩
  · have e := h₁ ⦋0⦌ (ComposableArrows.mk₀ j) (𝟙 0)
    exact eq_of_heq (e.trans (heq_of_eq ((a (n := ⦋0⦌) (ComposableArrows.mk₀ j)).map_id 0)))
  · have e {i j : Fin 3} (u : i ⟶ j) := h₁ ⦋2⦌ (ComposableArrows.mk₂ f g) u
    have e₀ (i : Fin 3) := h₀ ⦋2⦌ (ComposableArrows.mk₂ f g) i
    have e₁ := e (homOfLE (by decide) : (0 : Fin 3) ⟶ 1)
    have e₂ := e (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)
    have e₃ := e (homOfLE (by decide) : (0 : Fin 3) ⟶ 2)
    refine eq_of_heq (e₃.trans (HEq.trans (heq_of_eq ?_)
      (heq_comp (e₀ 0) (e₀ 1) (e₀ 2) e₁ e₂).symm))
    exact (a (n := ⦋2⦌) (ComposableArrows.mk₂ f g)).map_comp (homOfLE _ : (0 : Fin 3) ⟶ 1)
      (homOfLE _ : (1 : Fin 3) ⟶ 2)
  · exact (Functor.hext (h₀ n x) fun i j f => h₁ n x f).symm

end Strings

/-- Functors to a full subcategory are equal if they are equal as functors to the category. -/
theorem functor_ext_of_comp_ι {J C : Type*} [Category* J] [Category* C] {P : ObjectProperty C}
    {F G : J ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have key (F : J ⥤ P.FullSubcategory) (K : J ⥤ C) (h : F ⋙ P.ι = K) :
      F = P.lift K fun j => h ▸ (F.obj j).property := by
    subst h
    rfl
  exact (key F _ h).trans (key G _ rfl).symm

section

variable {Q V : Type w} [Category.{v} Q] [Category.{v} V] {τ : IdInvolution Q} {θ : IdInvolution V}

/-- The values of a string of functors, by uncurrying. -/
theorem stringValue_eq {m n : SimplexCategory} (b : m ⟶ n)
    (F : ComposableArrows (EquivariantFunctor τ θ) n.len) (x : ComposableArrows Q m.len) :
    stringValue b F x = Functor.prod' b.toOrderHom.monotone.functor x ⋙
      Functor.uncurry.obj (F ⋙ ObjectProperty.ι _) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (F.map (b.toOrderHom.monotone.functor.map f)).hom.naturality (x.map f)

/-- The nontrivial element of `ℤ/2` acts by the involution. -/
theorem pow_ofAdd_one (θ : IdInvolution V) (X : V) :
    θ.pow (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) : Parity.{max w v}) X = θ.app X :=
  if_neg fun h => absurd (congrArg ULift.down h) (by decide)

/-- Strictly equivariant maps of nerves are equivariant functors. -/
theorem isIso_familyValue {Y : Superspace.{max w v}} (e : θ.superspace ⟶ Y) [IsIso e.hom] :
    IsIso (familyValue (τ := τ) e) := by
  suffices ∀ n, IsIso ((familyValue (τ := τ) e).app n) from NatIso.isIso_of_isIso_app _
  have he (m) : Function.Bijective (e.hom.app m) := (isIso_iff_bijective _).1 inferInstance
  intro n
  let φ {m : SimplexCategory} (z : ComposableArrows (Fin (n.unop.len + 1) × Q) m.len) :
      m ⟶ n.unop := SimplexCategory.Hom.mk
    ⟨(z ⋙ CategoryTheory.Prod.fst _ _).obj, (z ⋙ CategoryTheory.Prod.fst _ _).monotone⟩
  refine (isIso_iff_bijective _).2 ⟨fun F G h => ?_, fun a => ?_⟩
  · refine functor_ext_of_comp_ι (Functor.uncurry_obj_injective
      (functor_ext_of_strings fun m z => ?_))
    exact (stringValue_eq (m := ⦋m⦌) (φ z) F (z ⋙ CategoryTheory.Prod.snd _ _)).symm.trans
      (((he _).1 (congrArg (fun a : (strictMaps τ.superspace Y).obj n =>
        a.1.app (op ⦋m⦌) (φ z).op (z ⋙ CategoryTheory.Prod.snd _ _)) h)).trans
          (stringValue_eq (m := ⦋m⦌) (φ z) G (z ⋙ CategoryTheory.Prod.snd _ _)))
  · obtain ⟨H, hH⟩ := exists_functor_of_strings (J := Fin (n.unop.len + 1) × Q) (C := V)
      (fun m z => (inv e.hom).app (op m)
        (a.1.app (op m) (φ z).op (z ⋙ CategoryTheory.Prod.snd _ _)))
      fun l m ψ z => (congrArg ((inv e.hom).app (op l)) (ConcreteCategory.congr_hom
        (a.1.naturality ψ.op (φ z).op) (z ⋙ CategoryTheory.Prod.snd _ _))).trans
          (NatTrans.naturality_apply (inv e.hom) ψ.op _)
    have hH' {m : SimplexCategoryᵒᵖ} (b : n ⟶ m) (x : ComposableArrows Q m.unop.len) :
        a.1.app m b x = e.hom.app m (Functor.prod' b.unop.toOrderHom.monotone.functor x ⋙ H) := by
      refine Eq.trans ?_ (congrArg (e.hom.app m)
        (hH m.unop (Functor.prod' b.unop.toOrderHom.monotone.functor x)))
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (IsIso.inv_hom_id e.hom) m) _).symm
      exact congrArg (fun c : m.unop ⟶ n.unop => a.1.app m c.op x)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
    have hK (i : Fin (n.unop.len + 1)) (q : Q) :
        ((Functor.curry.obj H).obj i).map (τ.app q) =
          θ.app (((Functor.curry.obj H).obj i).obj q) := by
      let z : Parity.{max w v} := ULift.up (Multiplicative.ofAdd (1 : ZMod 2))
      let ζ : ComposableArrows ParityCat.{max w v} 1 :=
        ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) z
      let b : n ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ n.unop i).op
      have h₁ := a.2 (op ⦋1⦌) b ζ (ComposableArrows.mk₁ (𝟙 q))
      have h₂ : (Functor.prod' ζ (ComposableArrows.mk₁ (𝟙 q)) ⋙ τ.actFunctor :
          ComposableArrows Q 1) = ComposableArrows.mk₁ (τ.app q) :=
        ComposableArrows.ext₁ rfl rfl (by
          refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
          exact (Category.id_comp _).trans (pow_ofAdd_one τ q))
      have h₃ := (isModHom_iff_smulApp BZTwo.{max w v}.X θ.superspace.X Y.X e.hom).1 inferInstance
        (op ⦋1⦌) ζ
        (Functor.prod' b.unop.toOrderHom.monotone.functor (ComposableArrows.mk₁ (𝟙 q)) ⋙ H)
      have h₄ := (he (op ⦋1⦌)).1 ((((hH' b _).symm.trans (congrArg (a.1.app (op ⦋1⦌) b)
        h₂.symm)).trans h₁).trans ((congrArg (smulApp BZTwo.{max w v}.X Y.X (n := op ⦋1⦌) ζ)
          (hH' b _)).trans h₃.symm))
      have h₅ := Functor.congr_hom h₄ (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
      exact h₅.trans ((Category.id_comp _).trans ((Category.comp_id _).trans
        ((congrArg (· ≫ θ.pow z (H.obj (i, q))) (H.map_id (i, q))).trans
          ((Category.id_comp _).trans (pow_ofAdd_one θ _)))))
    refine ⟨ObjectProperty.lift _ (Functor.curry.obj H) hK, Subtype.ext (Functor.HomObj.ext
      (funext fun m => funext fun b => ?_))⟩
    ext x
    refine Eq.trans ?_ (hH' b x).symm
    refine congrArg (e.hom.app m) ((stringValue_eq b.unop _ x).trans ?_)
    exact congrArg (Functor.prod' b.unop.toOrderHom.monotone.functor x ⋙ ·)
      (Functor.uncurry_obj_curry_obj H)

end

end FurtherProofs.MultifusionClassification
