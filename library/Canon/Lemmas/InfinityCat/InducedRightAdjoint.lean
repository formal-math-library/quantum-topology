import Canon.Lemmas.CategoryTheory.Bicategory.InducedAdjunction
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ColimitFamilyTwoCells
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# The right adjoint of a functor out of a colimit of categories

Let `j : R ⟶ C` be a map out of the total space of a family indexed by `K`, let
`F ⊣ G` with `G : K × D ⟶ R`, for instance the fibrewise right adjoints of a cocone, and let
`L : C ⟶ D` extend the projection of `F` along `j`.  Then `d ↦ colim_k j (G (k, d))` is right
adjoint to `L` when `L` preserves these colimits and transformations out of `C` are detected by
`j`; it is fully faithful when every `d` is a colimit of the `F (G (k, d))`, naturally in `d`.
This computes the right adjoint of a functor out of a colimit in `Pr^L` without passing to the
limit of the right adjoints (compare Lurie, *Higher topos theory*, Corollary 5.5.3.4).

## Main results

* `InfinityCat.bijective_twoCell_colimitFamily`: families of colimits as left Kan extensions in
  the homotopy 2-category.
* `InfinityCat.exists_inducedRightAdjoint`: the right adjoint, and when it is fully faithful.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Bicategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcat (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

open TwoCells (twoCell timesQCat)

variable {K X E C D R : SSet.QCat.{u}}

/-- The projection of a product of quasicategories to the second factor. -/
noncomputable abbrev prodSnd (K X : SSet.QCat.{u}) : timesQCat K X ⟶ X :=
  ObjectProperty.homMk (snd K.obj X.obj)

/-- A family of colimit cocones is a left Kan extension along the projection in the homotopy
2-category. -/
theorem bijective_twoCell_colimitFamily {Ψ : timesQCat K X ⟶ E} {a f : X ⟶ E}
    (G : (K.obj ⊗ X.obj) ⊗ Δ[1] ⟶ E.obj) (G₀ : ι₀ ≫ G = Ψ.hom)
    (G₁ : ι₁ ≫ G = snd K.obj X.obj ≫ a.hom)
    (hG : ∀ x : X.obj _⦋0⦌,
      IsColimitCocone (lift (𝟙 K.obj) (SSet.const x) ▷ Δ[1] ≫ G) (a.hom.app _ x)) :
    Function.Bijective fun m : a ⟶ f =>
      twoCell (f := Ψ) (g := prodSnd K X ≫ a) G G₀ G₁ ≫ prodSnd K X ◁ m := by
  have e₀ : ∀ {k : X ⟶ E} (v : X.obj ⊗ Δ[1] ⟶ E.obj), ι₀ ≫ v = k.hom →
      ι₀ ≫ (snd K.obj X.obj ▷ Δ[1]) ≫ v = (prodSnd K X ≫ k).hom := fun v h => by
    rw [← Category.assoc, ι₀_comp, Category.assoc, h]
    rfl
  have e₁ : ∀ {k : X ⟶ E} (v : X.obj ⊗ Δ[1] ⟶ E.obj), ι₁ ≫ v = k.hom →
      ι₁ ≫ (snd K.obj X.obj ▷ Δ[1]) ≫ v = (prodSnd K X ≫ k).hom := fun v h => by
    rw [← Category.assoc, ι₁_comp, Category.assoc, h]
    rfl
  refine ⟨fun m m' h => ?_, fun m => ?_⟩
  · dsimp only at h
    obtain ⟨v, v₀, v₁, rfl⟩ := TwoCells.exists_twoCell_eq m
    obtain ⟨v', v₀', v₁', rfl⟩ := TwoCells.exists_twoCell_eq m'
    obtain ⟨c, c₀, c₁, hc⟩ := TwoCells.exists_twoCell_eq
      (twoCell (f := Ψ) (g := prodSnd K X ≫ a) G G₀ G₁ ≫ prodSnd K X ◁ twoCell v v₀ v₁)
    have hs : ∀ i : Fin 2, ∃ σ : (K.obj ⊗ X.obj) ⊗ Δ[2] ⟶ E.obj,
        ((K.obj ⊗ X.obj) ◁ stdSimplex.δ 2) ≫ σ = G ∧
          ((K.obj ⊗ X.obj) ◁ stdSimplex.δ 0) ≫ σ = (snd K.obj X.obj ▷ Δ[1]) ≫ ![v, v'] i ∧
            ((K.obj ⊗ X.obj) ◁ stdSimplex.δ 1) ≫ σ = c := fun i => by
      match i with
      | 0 =>
        refine (TwoCells.twoCell_comp_twoCell_iff (f := Ψ) (g := prodSnd K X ≫ a)
          (k := prodSnd K X ≫ f) G _ c G₀ G₁ (e₀ v v₀) (e₁ v v₁) c₀ c₁).1 ?_
        rw [hc, TwoCells.whiskerLeft_twoCell v v₀ v₁ (prodSnd K X) (e₀ v v₀) (e₁ v v₁)]
        rfl
      | 1 =>
        refine (TwoCells.twoCell_comp_twoCell_iff (f := Ψ) (g := prodSnd K X ≫ a)
          (k := prodSnd K X ≫ f) G _ c G₀ G₁ (e₀ v' v₀') (e₁ v' v₁') c₀ c₁).1 ?_
        rw [hc, h, TwoCells.whiskerLeft_twoCell v' v₀' v₁' (prodSnd K X) (e₀ v' v₀') (e₁ v' v₁')]
        rfl
    have key := cls_eq_of_prism_colimitFamily G₁ hG c (c₀.trans G₀.symm) c₁ ![v, v']
      (Fin.forall_fin_two.2 ⟨v₀, v₀'⟩)
      (Fin.forall_fin_two.2 ⟨v₁, v₁'⟩) hs
    exact CatEnrichedOrdinary.Hom.ext _ _ key
  · obtain ⟨c, c₀, c₁, rfl⟩ := TwoCells.exists_twoCell_eq m
    obtain ⟨v, v₀, v₁, σ, h₂, h₀, h₁⟩ :=
      exists_prism_colimitFamily G₁ hG c (c₀.trans G₀.symm) c₁
    refine ⟨twoCell v v₀ v₁, ?_⟩
    dsimp only
    rw [TwoCells.whiskerLeft_twoCell v v₀ v₁ (prodSnd K X) (e₀ v v₀) (e₁ v v₁)]
    exact (TwoCells.twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, h₂, h₀, h₁⟩

/-- The 2-cell of a homotopy whiskered with a functor, with the brackets moved. -/
theorem twoCell_whiskerRight_associator {A B B' Z : SSet.QCat.{u}} {f : A ⟶ B'} {p : A ⟶ B}
    {g : B ⟶ B'} (k : B' ⟶ Z) (h : A.obj ⊗ Δ[1] ⟶ B'.obj) (h₀ : ι₀ ≫ h = f.hom)
    (h₁ : ι₁ ≫ h = (p ≫ g).hom) (g₀ : ι₀ ≫ h ≫ k.hom = (f ≫ k).hom)
    (g₁ : ι₁ ≫ h ≫ k.hom = (p ≫ g ≫ k).hom) :
    twoCell h h₀ h₁ ▷ k ≫ (α_ p g k).hom = twoCell (h ≫ k.hom) g₀ g₁ := by
  rw [TwoCells.twoCell_whiskerRight h h₀ h₁ k g₀ (g₁.trans (congrArg _ (Category.assoc p g k).symm))]
  exact (congrArg (_ ≫ ·) (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso p g k))).trans
    (TwoCells.twoCell_comp_eqToHom _ _ _ (Category.assoc p g k) g₁)

/-- A right adjoint is fully faithful when, followed by the left adjoint, it is isomorphic to the
identity. -/
theorem isFullyFaithful_of_iso_comp {A B : SSet.QCat.{u}} {f : A ⟶ B} {g : B ⟶ A}
    (adj : InfinityCat.Adjunction f g) (e : g ≫ f ≅ 𝟙 B) : IsFullyFaithful g.hom := by
  obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq e.hom
  have : IsIso (twoCell (f := g ≫ f) (g := 𝟙 B) h h₀ h₁) := by
    rw [hh]
    exact ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  have heq : AreNaturallyEquivalent (g.hom ≫ f.hom) (𝟙 B.obj) :=
    ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell (f := g ≫ f) (g := 𝟙 B)
      h h₀ h₁⟩
  obtain ⟨m⟩ := heq.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at m
  exact adj.isFullyFaithful_of_iso m

variable {F : R ⟶ timesQCat K D} {G : timesQCat K D ⟶ R} {j : R ⟶ C} {L : C ⟶ D}

/-- The induced right adjoint: let `L` extend the projection of the left adjoint `F` of `G` along
`j`, let `C` have and `L` preserve the colimits of the diagrams `k ↦ j (G (k, d))`, and let
whiskering with `j` be bijective on the transformations out of `𝟙 C` and `L` that occur.  Then
`L` has a right adjoint whose value at `d` is that colimit, and it is fully faithful when some
transformation makes each `d` the colimit of `L (j (G (k, d)))`. -/
theorem exists_inducedRightAdjoint (adj : InfinityCat.Adjunction F G)
    (θ : j ≫ L ≅ F ≫ prodSnd K D)
    (hcolim : ∀ d : D.obj _⦋0⦌, ∃ (h : K.obj ⊗ Δ[1] ⟶ C.obj) (x : C.obj _⦋0⦌),
      ι₀ ≫ h = lift (𝟙 K.obj) (SSet.const d) ≫ G.hom ≫ j.hom ∧ IsColimitCocone h x)
    (hL : PreservesColimitsOfShape K.obj L.hom)
    (hj : ∀ (R' : D ⟶ C) (h : (K.obj ⊗ D.obj) ⊗ Δ[1] ⟶ C.obj),
      ι₀ ≫ h = G.hom ≫ j.hom → ι₁ ≫ h = snd K.obj D.obj ≫ R'.hom →
      (∀ d : D.obj _⦋0⦌,
        IsColimitCocone (lift (𝟙 K.obj) (SSet.const d) ▷ Δ[1] ≫ h) (R'.hom.app _ d)) →
      (Function.Injective fun m : L ⟶ L => j ◁ m) ∧
        Function.Surjective fun m : 𝟙 C ⟶ L ≫ R' => j ◁ m) :
    ∃ (R' : D ⟶ C) (h : (K.obj ⊗ D.obj) ⊗ Δ[1] ⟶ C.obj) (_ : InfinityCat.Adjunction L R'),
      ι₀ ≫ h = G.hom ≫ j.hom ∧ ι₁ ≫ h = snd K.obj D.obj ≫ R'.hom ∧
      (∀ d : D.obj _⦋0⦌,
        IsColimitCocone (lift (𝟙 K.obj) (SSet.const d) ▷ Δ[1] ≫ h) (R'.hom.app _ d)) ∧
      ∀ β : (K.obj ⊗ D.obj) ⊗ Δ[1] ⟶ D.obj,
        ι₀ ≫ β = ((G ≫ j) ≫ L).hom → ι₁ ≫ β = (prodSnd K D ≫ 𝟙 D).hom →
        (∀ d : D.obj _⦋0⦌, IsColimitCocone (lift (𝟙 K.obj) (SSet.const d) ▷ Δ[1] ≫ β) d) →
          IsFullyFaithful R'.hom := by
  obtain ⟨h, a, h₀, h₁, hcol⟩ := exists_colimitFamily (K := K.obj) (G.hom ≫ j.hom) hcolim
  let R' : D ⟶ C := ObjectProperty.homMk a
  let p : timesQCat K D ⟶ D := prodSnd K D
  let a₀ : Bicategory.Adjunction F G :=
    { unit := twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
      counit := twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
      left_triangle := (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
      right_triangle := (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle }
  let η : G ≫ j ⟶ p ≫ R' := twoCell h h₀ h₁
  -- the colimits after applying `L`
  have g₀ : ι₀ ≫ h ≫ L.hom = ((G ≫ j) ≫ L).hom := by
    rw [← Category.assoc, h₀]
    rfl
  have g₁ : ι₁ ≫ h ≫ L.hom = (p ≫ R' ≫ L).hom := by
    rw [← Category.assoc, h₁, Category.assoc]
    rfl
  have hcolL : ∀ d : D.obj _⦋0⦌, IsColimitCocone
      (lift (𝟙 K.obj) (SSet.const d) ▷ Δ[1] ≫ h ≫ L.hom) ((R' ≫ L).hom.app _ d) := fun d =>
    hL _ _ (hcol d)
  have hηL : η ▷ L ≫ (α_ p R' L).hom =
      twoCell (f := (G ≫ j) ≫ L) (g := p ≫ R' ≫ L) (h ≫ L.hom) g₀ g₁ :=
    twoCell_whiskerRight_associator (A := timesQCat K D) (f := G ≫ j) (p := p) (g := R') L h h₀ h₁
      g₀ g₁
  obtain ⟨hinj, hsurj⟩ := hj R' h h₀ h₁ hcol
  have hbijL := fun f => bijective_twoCell_colimitFamily (a := R' ≫ L) (f := f) (h ≫ L.hom) g₀ g₁
    hcolL
  obtain ⟨a₁, ha₁⟩ := a₀.exists_induced θ η
    (fun b b' e => (bijective_twoCell_colimitFamily (Ψ := G ≫ j) (a := R') (f := R') h h₀ h₁
      hcol).1 e)
    (by rw [hηL]; exact (hbijL (𝟙 D)).2) (fun b b' e => hinj e) hsurj
  obtain ⟨adj'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory L R').2 ⟨a₁⟩
  refine ⟨R', h, adj', h₀, h₁, hcol, fun β β₀ β₁ hβcol => ?_⟩
  have hbij := fun f => bijective_twoCell_colimitFamily (Ψ := (G ≫ j) ≫ L) (a := 𝟙 D) (f := f) β
    β₀ β₁ hβcol
  obtain ⟨c, hc⟩ := (hbijL (𝟙 D)).2 (twoCell (f := (G ≫ j) ≫ L) (g := p ≫ 𝟙 D) β β₀ β₁)
  have hiso : IsIso c :=
    Bicategory.Adjunction.isIso_of_universal (hbijL (R' ≫ L)).1 (hbij (𝟙 D)).1 (hbij (R' ≫ L)).2
      hc
  exact isFullyFaithful_of_iso_comp adj' (@asIso _ _ _ _ c hiso)

end InfinityCat
