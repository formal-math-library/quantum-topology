import Canon.Lemmas.InfinityCat.LocalizationAdjunction
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Derived adjunctions from replacements

Let `l ⊣ r` be an adjunction between categories `A` and `B` with classes of morphisms.  If `A` has
a replacement `R`, joined to the identity by a zigzag `𝟭 ⟶ S ⟵ R`, and `B` a replacement
`𝟭 ⟶ C`, such that `R ⋙ l` and `C ⋙ r` respect the classes and the two functors invert the
comparisons, these composites induce adjoint functors of the localisations.  For derived pullback
and pushforward `R` is a K-flat replacement and `C` a Čech resolution; no flatness is needed.

## Main results

* `InfinityCat.isLocalizationAt_nerveMap_comp_of_zigzag`: localisations along a zigzag replacement.
* `InfinityCat.exists_adjunction_of_replacements`: the derived adjunction.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

open CobordismGeneral.Localisation in
/-- A localisation of the nerve of `B` at `S`, composed with the nerve of a functor `r : A ⥤ B`,
is a localisation of the nerve of `A` at `T`, if `r` has a section up to zigzags in the two
classes and both functors respect the classes. -/
theorem isLocalizationAt_nerveMap_comp_of_zigzag {D : SSet.{max u v}} [Quasicategory D]
    {S : MorphismProperty B} {T : MorphismProperty A} {loc : nerve B ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges S) loc) (r : A ⥤ B) (s : B ⥤ A)
    (hr : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), T f → S (r.map f))
    (hs : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), S f → T (s.map f))
    {MA : A ⥤ A} (σA : 𝟭 A ⟶ MA) (τA : r ⋙ s ⟶ MA) (hσA : ∀ a, T (σA.app a))
    (hτA : ∀ a, T (τA.app a))
    {MB : B ⥤ B} (σB : 𝟭 B ⟶ MB) (τB : s ⋙ r ⟶ MB) (hσB : ∀ b, S (σB.app b))
    (hτB : ∀ b, S (τB.app b)) :
    IsLocalizationAt (nerveEdges T) (nerveMap r ≫ loc) := by
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt (nerveEdges T)
  have : Quasicategory L := hL
  have hrT : ∀ e, nerveEdges T e → D.IsInvertibleEdge ((nerveMap r ≫ loc).app _ e) :=
    fun e he => hloc.1 _ (hr _ he)
  have hsS : ∀ e, nerveEdges S e → L.IsInvertibleEdge ((nerveMap s ≫ i).app _ e) :=
    fun e he => hi.1 _ (hs _ he)
  obtain ⟨e, he⟩ := exists_extension hi ‹Quasicategory D› (nerveMap r ≫ loc) hrT
  obtain ⟨g, hg⟩ := exists_extension hloc hL (nerveMap s ≫ i) hsS
  have h₁ := natEquiv_nerveMap_comp_of_app (loc := i) hi.1 σA hσA
  have h₂ := natEquiv_nerveMap_comp_of_app (loc := i) hi.1 τA hτA
  have h₁' := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 σB hσB
  have h₂' := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 τB hτB
  have e₁ : nerveMap (r ⋙ s) = nerveMap r ≫ nerveMap s := rfl
  have e₂ : nerveMap (s ⋙ r) = nerveMap s ≫ nerveMap r := rfl
  have e₃ : nerveMap (𝟭 A) = 𝟙 (nerve A) := rfl
  have e₄ : nerveMap (𝟭 B) = 𝟙 (nerve B) := rfl
  rw [e₁, Category.assoc] at h₂
  rw [e₂, Category.assoc] at h₂'
  rw [e₃, Category.id_comp] at h₁
  rw [e₄, Category.id_comp] at h₁'
  have hA : NatEquiv (i ≫ 𝟙 L) (nerveMap r ≫ nerveMap s ≫ i) := by
    rw [Category.comp_id]
    exact natEquiv_trans h₁ (natEquiv_symm h₂)
  have hB : NatEquiv (loc ≫ 𝟙 D) (nerveMap s ≫ nerveMap r ≫ loc) := by
    rw [Category.comp_id]
    exact natEquiv_trans h₁' (natEquiv_symm h₂')
  have hLL : NatEquiv (e ≫ g) (𝟙 L) := by
    refine natEquiv_of_comp hi hL (natEquiv_trans ?_ (natEquiv_symm hA))
    rw [← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right he g) ?_
    rw [Category.assoc]
    exact natEquiv_comp_left _ hg
  have hDD : NatEquiv (g ≫ e) (𝟙 D) := by
    refine natEquiv_of_comp hloc ‹Quasicategory D› (natEquiv_trans ?_ (natEquiv_symm hB))
    rw [← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right hg e) ?_
    rw [Category.assoc]
    exact natEquiv_comp_left _ he
  exact isLocalizationAt_of_natEquiv inferInstance ‹Quasicategory D›
    (isLocalizationAt_comp_of_isEquivalence hi
      ⟨hL, ‹Quasicategory D›, g, areNaturallyEquivalent_of_natEquiv (natEquiv_symm hLL),
        areNaturallyEquivalent_of_natEquiv hDD⟩) he

section Subcategory

variable {P : ObjectProperty A} (e : P.FullSubcategory ≌ B) {R M : A ⥤ A} (hR : ∀ a, P (R.obj a))
  (hM : ∀ a, P a → P (M.obj a)) (σ : 𝟭 A ⟶ M) (τ : R ⟶ M)

/-- The middle of a zigzag replacement, on a subcategory it preserves. -/
def subcategoryMiddle : B ⥤ B :=
  e.inverse ⋙ P.lift (P.ι ⋙ M) (fun a => hM a.obj a.property) ⋙ e.functor

/-- The identity of a subcategory maps to the middle of a zigzag replacement. -/
def subcategoryUnit : 𝟭 B ⟶ subcategoryMiddle e hM :=
  e.counitIso.inv ≫ Functor.whiskerLeft e.inverse (Functor.whiskerRight
    ({ app := fun a => P.homMk (σ.app a.obj)
       naturality := fun a b g => InducedCategory.hom_ext (σ.naturality g.hom) } :
      𝟭 P.FullSubcategory ⟶ P.lift (P.ι ⋙ M) (fun a => hM a.obj a.property)) e.functor)

/-- The replacement of an object of a subcategory maps to the middle of the zigzag. -/
def subcategoryCounit :
    (e.inverse ⋙ P.ι) ⋙ P.lift R hR ⋙ e.functor ⟶ subcategoryMiddle e hM :=
  Functor.whiskerLeft e.inverse (Functor.whiskerRight
    ({ app := fun a => P.homMk (τ.app a.obj)
       naturality := fun a b g => InducedCategory.hom_ext (τ.naturality g.hom) } :
      P.ι ⋙ P.lift R hR ⟶ P.lift (P.ι ⋙ M) (fun a => hM a.obj a.property)) e.functor)

variable {T : MorphismProperty A} [T.RespectsIso] {S : MorphismProperty B} [S.RespectsIso]
  (hRT : ∀ ⦃x y : A⦄ (f : x ⟶ y), T f → T (R.map f))
  (he : ∀ ⦃x y : P.FullSubcategory⦄ (f : x ⟶ y), T f.hom → S (e.functor.map f))
  (he' : ∀ ⦃x y : B⦄ (f : x ⟶ y), S f → T (e.inverse.map f).hom)
  (hσ : ∀ a, T (σ.app a)) (hτ : ∀ a, T (τ.app a)) {D : SSet.{max u v}} [Quasicategory D]
  {loc : nerve B ⟶ D} (hloc : IsLocalizationAt (nerveEdges S) loc)

include he hσ in
/-- The maps of objects of a subcategory to the middle lie in the class. -/
theorem subcategoryUnit_mem (b : B) : S ((subcategoryUnit e hM σ).app b) := by
  simp only [subcategoryUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  exact MorphismProperty.RespectsIso.precomp S _ _ (he _ (hσ _))

include he hτ in
/-- The maps of replacements to the middle lie in the class. -/
theorem subcategoryCounit_mem (b : B) : S ((subcategoryCounit e hR hM τ).app b) :=
  he _ (hτ _)

include hM σ τ hRT he he' hσ hτ hloc in
/-- A localisation of a replaced subcategory, after replacement, localises the category. -/
theorem isLocalizationAt_nerveMap_lift_comp :
    IsLocalizationAt (nerveEdges T) (nerveMap (P.lift R hR ⋙ e.functor) ≫ loc) := by
  refine isLocalizationAt_nerveMap_comp_of_zigzag hloc _ (e.inverse ⋙ P.ι)
    (fun x y f hf => he _ (hRT f hf)) (fun x y f hf => he' f hf) σ
    (τA := ({ app := fun a => (e.unitIso.inv.app ⟨R.obj a, hR a⟩).hom ≫ τ.app a
              naturality := fun a b g => ?_ } :
      (P.lift R hR ⋙ e.functor) ⋙ e.inverse ⋙ P.ι ⟶ M)) hσ (fun a => ?_)
    (subcategoryUnit e hM σ) (subcategoryCounit e hR hM τ) (subcategoryUnit_mem e hM σ he hσ)
    (subcategoryCounit_mem e hR hM τ he hτ)
  · have := congrArg InducedCategory.Hom.hom
      (e.unitIso.inv.naturality (P.homMk (R.map g) : (⟨R.obj a, hR a⟩ : P.FullSubcategory) ⟶
        ⟨R.obj b, hR b⟩))
    have h : (e.inverse.map (e.functor.map (P.homMk (R.map g) :
        (⟨R.obj a, hR a⟩ : P.FullSubcategory) ⟶ ⟨R.obj b, hR b⟩))).hom ≫
          (e.unitIso.inv.app ⟨R.obj b, hR b⟩).hom =
        (e.unitIso.inv.app ⟨R.obj a, hR a⟩).hom ≫ R.map g := this
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ τ.app b) h).trans
      ((Category.assoc _ _ _).trans ((congrArg ((e.unitIso.inv.app ⟨R.obj a, hR a⟩).hom ≫ ·)
        (τ.naturality g)).trans (Category.assoc _ _ _).symm)))
  · have : IsIso (e.unitIso.inv.app ⟨R.obj a, hR a⟩).hom :=
      inferInstanceAs (IsIso (P.ι.map (e.unitIso.inv.app ⟨R.obj a, hR a⟩)))
    exact MorphismProperty.RespectsIso.precomp T _ _ (hτ a)

open CobordismGeneral.Localisation in
include hM σ τ he hσ hτ hloc in
/-- In a localisation of a replaced subcategory the replacement is equivalent to the identity. -/
theorem areNaturallyEquivalent_replacement :
    AreNaturallyEquivalent loc
      (nerveMap (e.inverse ⋙ P.ι) ≫ nerveMap (P.lift R hR ⋙ e.functor) ≫ loc) := by
  have := (nerveQCat B).property
  have h₁ := natEquiv_nerveMap_comp_of_app hloc.1 (subcategoryUnit e hM σ)
    (subcategoryUnit_mem e hM σ he hσ)
  have h₂ := natEquiv_nerveMap_comp_of_app hloc.1 (subcategoryCounit e hR hM τ)
    (subcategoryCounit_mem e hR hM τ he hτ)
  have e₁ : nerveMap ((e.inverse ⋙ P.ι) ⋙ P.lift R hR ⋙ e.functor) =
      nerveMap (e.inverse ⋙ P.ι) ≫ nerveMap (P.lift R hR ⋙ e.functor) := rfl
  have e₂ : nerveMap (𝟭 B) = 𝟙 (nerve B) := rfl
  rw [e₁, Category.assoc] at h₂
  rw [e₂, Category.id_comp] at h₁
  exact areNaturallyEquivalent_of_natEquiv (natEquiv_trans h₁ (natEquiv_symm h₂))

end Subcategory

variable {l : A ⥤ B} {r : B ⥤ A} (adj : l ⊣ r) {R M : A ⥤ A} (σ : 𝟭 A ⟶ M) (τ : R ⟶ M)
  {C : B ⥤ B} (c : 𝟭 B ⟶ C) {V V' : Type*} [Category V] [Category V'] (Φ : A ⥤ V) (Ψ : B ⥤ V')

include adj σ τ c

omit σ τ in
/-- The unit followed by the comparison is natural. -/
theorem replacementUnit_naturality {N N' : A} (g : N ⟶ N') :
    (adj.unit.app N ≫ r.map (c.app (l.obj N))) ≫ r.map (C.map (l.map g)) =
      g ≫ adj.unit.app N' ≫ r.map (c.app (l.obj N')) := by
  have h : c.app (l.obj N) ≫ C.map (l.map g) = l.map g ≫ c.app (l.obj N') :=
    (c.naturality (l.map g)).symm
  have h' : adj.unit.app N ≫ r.map (l.map g) = g ≫ adj.unit.app N' :=
    (adj.unit.naturality g).symm
  rw [Category.assoc, ← r.map_comp, h, r.map_comp, reassoc_of% h']

/-- The unit of the replacement followed by the first counit reduces to the comparisons. -/
theorem replacement_left_eq (K : A) [IsIso (Ψ.map (l.map (σ.app (R.obj K))))]
    [IsIso (Ψ.map (l.map (σ.app (r.obj (C.obj (l.obj (R.obj K)))))))] :
    Ψ.map (l.map (R.map (adj.unit.app (R.obj K) ≫ r.map (c.app (l.obj (R.obj K)))))) ≫
        Ψ.map (l.map (τ.app (r.obj (C.obj (l.obj (R.obj K)))))) ≫
          inv (Ψ.map (l.map (σ.app (r.obj (C.obj (l.obj (R.obj K))))))) ≫
            Ψ.map (adj.counit.app (C.obj (l.obj (R.obj K)))) =
      Ψ.map (l.map (τ.app (R.obj K))) ≫ inv (Ψ.map (l.map (σ.app (R.obj K)))) ≫
        Ψ.map (c.app (l.obj (R.obj K))) := by
  have h₁ : l.map (R.map (adj.unit.app (R.obj K) ≫ r.map (c.app (l.obj (R.obj K))))) ≫
      l.map (τ.app _) = l.map (τ.app (R.obj K)) ≫
        l.map (M.map (adj.unit.app (R.obj K) ≫ r.map (c.app (l.obj (R.obj K))))) := by
    exact (l.map_comp _ _).symm.trans ((congrArg l.map (τ.naturality _)).trans (l.map_comp _ _))
  have h₂ : Ψ.map (l.map (M.map (adj.unit.app (R.obj K) ≫ r.map (c.app (l.obj (R.obj K)))))) ≫
      inv (Ψ.map (l.map (σ.app (r.obj (C.obj (l.obj (R.obj K))))))) =
      inv (Ψ.map (l.map (σ.app (R.obj K)))) ≫
        Ψ.map (l.map (adj.unit.app (R.obj K) ≫ r.map (c.app (l.obj (R.obj K))))) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Ψ.map_comp, ← Ψ.map_comp,
      ← l.map_comp, ← l.map_comp]
    exact congrArg (fun z => Ψ.map (l.map z)) (σ.naturality _).symm
  rw [← Category.assoc, ← Ψ.map_comp, h₁, Ψ.map_comp, Category.assoc, reassoc_of% h₂,
    ← Ψ.map_comp]
  congr 3
  simp

/-- The unit at a value of the right functor followed by the image of the counit reduces to the
comparisons. -/
theorem replacement_right_eq (X : B) [IsIso (Φ.map (σ.app (r.obj (C.obj X))))]
    [IsIso (Φ.map (r.map (C.map (l.map (σ.app (r.obj (C.obj X)))))))] :
    Φ.map (adj.unit.app (R.obj (r.obj (C.obj X))) ≫
        r.map (c.app (l.obj (R.obj (r.obj (C.obj X)))))) ≫
      Φ.map (r.map (C.map (l.map (τ.app (r.obj (C.obj X)))))) ≫
        inv (Φ.map (r.map (C.map (l.map (σ.app (r.obj (C.obj X))))))) ≫
          Φ.map (r.map (C.map (adj.counit.app (C.obj X)))) =
      Φ.map (τ.app (r.obj (C.obj X))) ≫ inv (Φ.map (σ.app (r.obj (C.obj X)))) ≫
        Φ.map (r.map (c.app (C.obj X))) := by
  have η' : ∀ {N N' : A} (g : N ⟶ N'),
      (adj.unit.app N ≫ r.map (c.app (l.obj N))) ≫ r.map (C.map (l.map g)) =
        g ≫ adj.unit.app N' ≫ r.map (c.app (l.obj N')) :=
    fun g => replacementUnit_naturality adj c g
  have h₂ : Φ.map (adj.unit.app (M.obj (r.obj (C.obj X))) ≫
        r.map (c.app (l.obj (M.obj (r.obj (C.obj X)))))) ≫
      inv (Φ.map (r.map (C.map (l.map (σ.app (r.obj (C.obj X))))))) =
      inv (Φ.map (σ.app (r.obj (C.obj X)))) ≫
        Φ.map (adj.unit.app (r.obj (C.obj X)) ≫ r.map (c.app (l.obj (r.obj (C.obj X))))) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Φ.map_comp, ← Φ.map_comp]
    exact congrArg Φ.map (η' _).symm
  rw [← Category.assoc, ← Φ.map_comp, η', Φ.map_comp, Category.assoc, reassoc_of% h₂,
    ← Φ.map_comp]
  congr 3
  have h : c.app (l.obj (r.obj (C.obj X))) ≫ C.map (adj.counit.app (C.obj X)) =
      adj.counit.app (C.obj X) ≫ c.app (C.obj X) := (c.naturality _).symm
  rw [Category.assoc, ← r.map_comp, h, r.map_comp]
  exact adj.right_triangle_components_assoc _ _

omit adj σ τ c

open Truncated.HomotopyCategory in
/-- **Derived adjunctions from replacements.** -/
theorem exists_adjunction_of_replacements {W : MorphismProperty A} {W' : MorphismProperty B}
    {LA LB : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ LA} {j : nerveQCat B ⟶ LB}
    (hi : IsLocalizationAt (nerveEdges W) i.hom) (hj : IsLocalizationAt (nerveEdges W') j.hom)
    (adj : l ⊣ r) {R M : A ⥤ A} (σ : 𝟭 A ⟶ M) (τ : R ⟶ M) {C : B ⥤ B} (c : 𝟭 B ⟶ C)
    (hσ : ∀ a, W (σ.app a)) (hτ : ∀ a, W (τ.app a)) (hc : ∀ b, W' (c.app b))
    (hRl : ∀ ⦃x y : A⦄ (f : x ⟶ y), W f → W' (l.map (R.map f)))
    (hCr : ∀ ⦃x y : B⦄ (f : x ⟶ y), W' f → W (r.map (C.map f)))
    (hlσ : ∀ a, W' (l.map (σ.app a))) (hlτ : ∀ a, W' (l.map (τ.app (R.obj a))))
    (hrc : ∀ b, W (r.map (c.app (C.obj b)))) :
    ∃ (L : LA ⟶ LB) (R' : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap (R ⋙ l) ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R'.hom) (nerveMap (C ⋙ r) ≫ i.hom) ∧
          Nonempty (InfinityCat.Adjunction L R') := by
  have invA : ∀ {x y : A} (f : x ⟶ y), W f → IsIso ((localFunctor i).map f) :=
    fun f hf => isIso_localFunctor_map i f (hi.1 (nerve.edgeMk f).edge hf)
  have invB : ∀ {x y : B} (f : x ⟶ y), W' f → IsIso ((localFunctor j).map f) :=
    fun f hf => isIso_localFunctor_map j f (hj.1 (nerve.edgeMk f).edge hf)
  let η' : R ⟶ (R ⋙ l) ⋙ (C ⋙ r) :=
    { app := fun a => adj.unit.app (R.obj a) ≫ r.map (c.app (l.obj (R.obj a)))
      naturality := fun a b g => (replacementUnit_naturality adj c (R.map g)).symm }
  let e : C ⋙ r ⋙ l ⟶ C :=
    { app := fun b => adj.counit.app (C.obj b)
      naturality := fun a b g => adj.counit.naturality (C.map g) }
  let tU := Functor.whiskerRight τ (localFunctor i)
  let tC := Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerLeft (C ⋙ r) σ) l)
    (localFunctor j)
  let tD := Functor.whiskerRight c (localFunctor j)
  have : ∀ a, IsIso (tU.app a) := fun a => invA _ (hτ a)
  have : ∀ b, IsIso (tC.app b) := fun b => invB _ (hlσ _)
  have : ∀ b, IsIso (tD.app b) := fun b => invB _ (hc b)
  have : IsIso tU := NatIso.isIso_of_isIso_app _
  have : IsIso tC := NatIso.isIso_of_isIso_app _
  have : IsIso tD := NatIso.isIso_of_isIso_app _
  refine exists_adjunction_of_realised hi hj (R ⋙ l) (C ⋙ r)
    (fun x y f hf => hj.1 (nerve.edgeMk (l.map (R.map f))).edge (hRl f hf))
    (fun x y f hf => hi.1 (nerve.edgeMk (r.map (C.map f))).edge (hCr f hf))
    (θu := Functor.whiskerRight σ (localFunctor i) ≫ inv tU ≫
      Functor.whiskerRight η' (localFunctor i))
    ((IsRealised.map i σ).comp ((IsRealised.map i τ).inv.comp (IsRealised.map i η')))
    (θc := Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerLeft (C ⋙ r) τ) l)
        (localFunctor j) ≫ inv tC ≫ Functor.whiskerRight e (localFunctor j) ≫ inv tD)
    ((IsRealised.map j _).comp ((IsRealised.map j _).inv.comp
      ((IsRealised.map j e).comp (IsRealised.map j c).inv)))
    (fun Λ s a => ?_) (fun Λ t b => ?_)
  · have := invA _ (hσ a)
    have := invB _ (hlσ (R.obj a))
    have := invB _ (hlσ (r.obj (C.obj (l.obj (R.obj a)))))
    have := invB _ (hlτ a)
    have := invB _ (hc (l.obj (R.obj a)))
    have key := replacement_left_eq adj σ τ c (localFunctor j) a
    have hs : Λ.map ((localFunctor i).map (η'.app a)) ≫ s.hom.app _ =
        s.hom.app _ ≫ (localFunctor j).map (l.map (R.map (η'.app a))) :=
      s.hom.naturality (η'.app a)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      NatIso.isIso_inv_app, Functor.map_comp, Functor.map_inv, Category.assoc, Functor.comp_obj,
      tU, tC, tD, e]
    rw [reassoc_of% hs, reassoc_of% key]
    infer_instance
  · have := invA _ (hσ (r.obj (C.obj b)))
    have := invA _ (hτ (r.obj (C.obj b)))
    have := invA _ (hrc b)
    have := invB _ (hlσ (r.obj (C.obj b)))
    have := invB _ (hc b)
    have := invA _ (hCr _ (hc b))
    have := invA _ (hCr _ (hlσ (r.obj (C.obj b))))
    have key := replacement_right_eq adj σ τ c (localFunctor i) b
    have ht : ∀ {x y : B} (f : x ⟶ y), t.inv.app x ≫ Λ.map ((localFunctor j).map f) =
        (localFunctor i).map (r.map (C.map f)) ≫ t.inv.app y := fun f =>
      (t.inv.naturality f).symm
    have ht' : ∀ {x y : B} (f : x ⟶ y) [IsIso ((localFunctor j).map f)]
        [IsIso ((localFunctor i).map (r.map (C.map f)))],
        t.inv.app y ≫ inv (Λ.map ((localFunctor j).map f)) =
          inv ((localFunctor i).map (r.map (C.map f))) ≫ t.inv.app x := fun f _ _ => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ht]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      NatIso.isIso_inv_app, Functor.map_comp, Functor.map_inv, Category.assoc, Functor.comp_obj,
      tU, tC, tD, e]
    rw [reassoc_of% ht, reassoc_of% ht', reassoc_of% ht, ht', reassoc_of% key]
    infer_instance

open CobordismGeneral.Localisation in
/-- The functor induced on localisations, read on replaced subcategories. -/
theorem areNaturallyEquivalent_of_restrict {A₀ B₀ : Type u} [Category.{v} A₀] [Category.{v} B₀]
    {DA DB : SSet.{max u v}} [Quasicategory DA] [Quasicategory DB] {iA : nerve A ⟶ DA}
    {iB : nerve B ⟶ DB} {locA : nerve A₀ ⟶ DA} {locB : nerve B₀ ⟶ DB} {L : DA ⟶ DB}
    {G : A ⥤ B} (hL : AreNaturallyEquivalent (iA ≫ L) (nerveMap G ≫ iB))
    (sA : A₀ ⥤ A) (hA : AreNaturallyEquivalent locA (nerveMap sA ≫ iA))
    (sB : B₀ ⥤ B) (hB : AreNaturallyEquivalent locB (nerveMap sB ≫ iB))
    {S : MorphismProperty B} (hiB : IsLocalizationAt (nerveEdges S) iB)
    (P : A₀ ⥤ B₀) {N : A₀ ⥤ B} (θ : sA ⋙ G ⟶ N) (θ' : P ⋙ sB ⟶ N)
    (hθ : ∀ a, S (θ.app a)) (hθ' : ∀ a, S (θ'.app a)) :
    AreNaturallyEquivalent (locA ≫ L) (nerveMap P ≫ locB) := by
  have := (nerveQCat A₀).property
  have h₁ := natEquiv_nerveMap_comp_of_app hiB.1 θ hθ
  have h₂ := natEquiv_nerveMap_comp_of_app hiB.1 θ' hθ'
  have e₁ : nerveMap (sA ⋙ G) = nerveMap sA ≫ nerveMap G := rfl
  have e₂ : nerveMap (P ⋙ sB) = nerveMap P ≫ nerveMap sB := rfl
  rw [e₁, Category.assoc] at h₁
  rw [e₂, Category.assoc] at h₂
  have a₁ := hA.comp_right L
  rw [Category.assoc] at a₁
  exact a₁.trans ((hL.comp_left _).trans ((areNaturallyEquivalent_of_natEquiv
    (natEquiv_trans h₁ (natEquiv_symm h₂))).trans (hB.symm.comp_left _)))

end InfinityCat
