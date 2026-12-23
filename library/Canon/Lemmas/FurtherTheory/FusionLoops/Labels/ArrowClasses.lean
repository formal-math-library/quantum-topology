import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.IsoEquivalent
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Classes of arrows in complete fold Segal spaces

* `homMk_eq_iff`: in a complete fold Segal space two arrows give one morphism of the homotopy
  category exactly when they are equivalent.
* `exists_homMk_eq`: every morphism of the homotopy category of a complete fold Segal space is the
  class of an arrow.
* `exists_natIso_of_isNaturalCompositeAt`: when composition is given naturally by arrows with
  witnesses `t`, the three sides of the witnesses are isomorphic to the given arrows, and for every
  index of arrows some morphism of witnesses has images that these isomorphisms carry to the given
  morphisms.
* `exists_compIso_of_isNaturalCompositeAt`: Composition given naturally by arrows gives natural
  isomorphisms between the composites of the images of the two factors and the image of the
  composite.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

universe u

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Every morphism of the homotopy category of a complete fold Segal space is the class of an
arrow. -/
theorem exists_homMk_eq (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) : ∃ a : (X.homSpace x y).Obj, hoCat.homMk a = f :=
  hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 f

/-- In a complete fold Segal space two arrows give one morphism of the homotopy category exactly
when they are equivalent. -/
theorem homMk_eq_iff (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {a b : (X.homSpace x y).Obj} :
    hoCat.homMk a = hoCat.homMk b ↔ IsEquivalentObj (X.homSpace x y) a b :=
  ⟨fun hab => (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX x y) a b).2 (π₀_mk_eq_of_homMk_eq hX hab),
    hoCat.homMk_eq_of_isEquivalentObj⟩

/-- When composition is given naturally by arrows with witnesses `t`, the three sides of the
witnesses are isomorphic to the given arrows, and for every index of arrows some morphism of
witnesses has images that these isomorphisms carry to the given morphisms. -/
theorem exists_natIso_of_isNaturalCompositeAt {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {T : Type*} {S : T → T → Type*}
    {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj} {t : T → W.Obj}
    (h : TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t) :
    ∃ (a : ∀ τ, (hoCat.map φ₁).obj (hoCat.mk (t τ)) ≅ hoCat.mk (F τ))
      (b : ∀ τ, (hoCat.map φ₂).obj (hoCat.mk (t τ)) ≅ hoCat.mk (G τ))
      (c : ∀ τ, (hoCat.map φ₃).obj (hoCat.mk (t τ)) ≅ hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'), ∃ u : hoCat.mk (t τ) ⟶ hoCat.mk (t τ'),
        (hoCat.map φ₁).map u ≫ (a τ').hom = (a τ).hom ≫ hoCat.homMk (Fm s) ∧
        (hoCat.map φ₂).map u ≫ (b τ').hom = (b τ).hom ≫ hoCat.homMk (Gm s) ∧
        (hoCat.map φ₃).map u ≫ (c τ').hom = (c τ).hom ≫ hoCat.homMk (Km s) := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  have ha : ∀ τ, IsIso (hoCat.homMk (a τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).1
  have hb : ∀ τ, IsIso (hoCat.homMk (b τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.1
  have hc : ∀ τ, IsIso (hoCat.homMk (c τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.2
  refine ⟨fun τ => @asIso _ _ _ _ _ (ha τ), fun τ => @asIso _ _ _ _ _ (hb τ),
    fun τ => @asIso _ _ _ _ _ (hc τ), fun {τ τ'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hnat s
  refine ⟨hoCat.homMk u, ?_, ?_, ?_⟩
  · exact (congrArg (· ≫ hoCat.homMk (a τ')) (hoCat.map_map_homMk φ₁ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₁)
  · exact (congrArg (· ≫ hoCat.homMk (b τ')) (hoCat.map_map_homMk φ₂ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₂)
  · exact (congrArg (· ≫ hoCat.homMk (c τ')) (hoCat.map_map_homMk φ₃ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₃)

end FusionFieldTheory

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

namespace FusionFieldTheory

open CategoryTheory Bicategory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe u

/-- Horizontal composition of cells respects vertical composition. -/
theorem horizontal_comp {B : Type*} [Bicategory B] {a b c : B} {f f' f'' : a ⟶ b}
    {g g' g'' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') (α' : f' ⟶ f'') (β' : g' ⟶ g'') :
    α ▷ g ≫ f' ◁ β ≫ α' ▷ g' ≫ f'' ◁ β' = (α ≫ α') ▷ g ≫ f'' ◁ (β ≫ β') := by
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    whisker_exchange_assoc]

/-- Composition given naturally by arrows gives natural isomorphisms between the composites of the
images of the two factors and the image of the composite. -/
theorem exists_compIso_of_isNaturalCompositeAt {n : ℕ}
    {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃}
    {T : Type*} {S : T → T → Type*} {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj} {t : T → W.Obj}
    (h : TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t)
    {B : Type*} [Bicategory B] {a b c : B}
    (Φ₁ : hoCat V₁ ⥤ (a ⟶ b)) (Φ₂ : hoCat V₂ ⥤ (b ⟶ c)) (Φ₃ : hoCat V₃ ⥤ (a ⟶ c))
    (θ : ∀ w : hoCat W, Φ₁.obj ((hoCat.map φ₁).obj w) ≫ Φ₂.obj ((hoCat.map φ₂).obj w) ≅
      Φ₃.obj ((hoCat.map φ₃).obj w))
    (hθ : ∀ {w w' : hoCat W} (u : w ⟶ w'),
      Φ₁.map ((hoCat.map φ₁).map u) ▷ _ ≫ _ ◁ Φ₂.map ((hoCat.map φ₂).map u) ≫ (θ w').hom =
        (θ w).hom ≫ Φ₃.map ((hoCat.map φ₃).map u)) :
    ∃ e : ∀ τ, Φ₁.obj (hoCat.mk (F τ)) ≫ Φ₂.obj (hoCat.mk (G τ)) ≅ Φ₃.obj (hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'),
        Φ₁.map (hoCat.homMk (Fm s)) ▷ _ ≫ _ ◁ Φ₂.map (hoCat.homMk (Gm s)) ≫ (e τ').hom =
          (e τ).hom ≫ Φ₃.map (hoCat.homMk (Km s)) := by
  obtain ⟨i, j, l, hs⟩ := exists_natIso_of_isNaturalCompositeAt h
  refine ⟨fun τ => whiskerRightIso (Φ₁.mapIso (i τ).symm) _ ≪≫
    whiskerLeftIso _ (Φ₂.mapIso (j τ).symm) ≪≫ θ _ ≪≫ Φ₃.mapIso (l τ), fun {τ τ'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hs s
  have e₁ : hoCat.homMk (Fm s) ≫ (i τ').inv = (i τ).inv ≫ (hoCat.map φ₁).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have e₂ : hoCat.homMk (Gm s) ≫ (j τ').inv = (j τ).inv ≫ (hoCat.map φ₂).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [← Functor.map_comp, ← h₃, Functor.map_comp, ← reassoc_of% hθ u]
  simp only [← Category.assoc]
  congr 2
  simp only [Category.assoc]
  rw [horizontal_comp, horizontal_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, e₁, e₂]

end FusionFieldTheory

end FurtherTheory.FusionLoops
