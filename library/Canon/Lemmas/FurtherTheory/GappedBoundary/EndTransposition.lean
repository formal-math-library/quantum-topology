import Canon.CobordismLurie.HomotopyBicategory
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Canon.Lemmas.CobordismLurie.FirstHoCat.Complete
import Canon.Lemmas.FurtherTheory.GappedBoundary.ChainWitness
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Endomorphisms and transposition along an adjunction

For a 1-morphism `f` of a complete 3-fold Segal space with a right adjoint `r` in the homotopy
2-category, transposition carries a category of endomorphisms of `f` under composition onto the
2-morphisms from the identity to `f ≫ r`, isomorphism classes going to single 2-morphisms. The unit
goes to the unit of the adjunction and composition to the product that the counit gives on
`f ≫ r`, the factor composed last taken in the slot of the 1-morphisms that come first.

## Main definitions and results

* `FurtherTheory.internalEndProduct`: that product.
* `FurtherTheory.exists_twoCellMap`, `FurtherTheory.exists_transposed`: the comparison.
-/

universe u v w

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion CobordismLurie

open scoped CategoryTheory.Bicategory

noncomputable section

namespace FurtherTheory

section Bicategory

variable {K : Type u} [Bicategory.{w, v} K] {a b : K} {f : a ⟶ b} {r : b ⟶ a}

/-- The product of two 2-morphisms from the identity to `f ≫ r`: their horizontal composite, with
`u` in the first slot, followed by the counit in the middle. -/
def internalEndProduct (adj : f ⊣ r) (u v : 𝟙 a ⟶ f ≫ r) : 𝟙 a ⟶ f ≫ r :=
  (λ_ (𝟙 a)).inv ≫ u ▷ 𝟙 a ≫ (f ≫ r) ◁ v ≫ (α_ f r (f ≫ r)).hom ≫
    f ◁ ((α_ r f r).inv ≫ adj.counit ▷ r ≫ (λ_ r).hom)

/-- The transpose of a composite is the product of the transposes, the later factor first. -/
theorem transpose_comp (adj : f ⊣ r) (q p : f ⟶ f) :
    adj.unit ≫ (q ≫ p) ▷ r =
      internalEndProduct adj (adj.unit ≫ p ▷ r) (adj.unit ≫ q ▷ r) := by
  symm
  dsimp only [internalEndProduct]
  calc
    _ = 𝟙 _ ⊗≫ (adj.unit ≫ p ▷ r) ▷ 𝟙 a ⊗≫
        (f ≫ r) ◁ (adj.unit ≫ q ▷ r) ⊗≫ f ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (adj.unit ≫ q ▷ r) ≫ (adj.unit ≫ p ▷ r) ▷ (f ≫ r)) ⊗≫
        f ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ⊗≫ q ▷ r ⊗≫ adj.unit ▷ f ▷ r ⊗≫
        (p ▷ (r ≫ f) ≫ f ◁ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ⊗≫ q ▷ r ⊗≫ leftZigzag adj.unit adj.counit ▷ r ⊗≫ p ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [adj.left_triangle]; bicategory

/-- Transposition along an adjunction is bijective. -/
theorem transpose_bijective (adj : f ⊣ r) :
    Function.Bijective fun p : f ⟶ f => adj.unit ≫ p ▷ r := by
  have h : (fun p : f ⟶ f => adj.unit ≫ p ▷ r) =
      adj.homEquiv₂ ∘ fun p : f ⟶ f => (λ_ f).hom ≫ p := by
    funext p
    simp only [Function.comp_apply, Adjunction.homEquiv₂_apply]
    bicategory
  rw [h]
  refine adj.homEquiv₂.bijective.comp ⟨fun p q hpq => (cancel_epi _).1 hpq, fun p => ?_⟩
  exact ⟨(λ_ f).inv ≫ p, Iso.hom_inv_id_assoc _ _⟩

end Bicategory

section Transpose

open scoped MonoidalCategory

universe v' u'

variable {K : Type u} [Bicategory.{w, v} K] {a b : K} {f : a ⟶ b} {r : b ⟶ a}
  {B : Type u'} [Category.{v'} B] [MonoidalCategory B]

/-- A map onto the endomorphisms of `f` that sends tensor products to composites, the first factor
composed last, gives one onto the 2-morphisms from the identity to `f ≫ r` that sends them to
products. -/
theorem exists_transposed (adj : f ⊣ r)
    (h : ∃ ψ : B → (f ⟶ f), Function.Surjective ψ ∧ (∀ x y, ψ x = ψ y ↔ Nonempty (x ≅ y)) ∧
      ψ (𝟙_ B) = 𝟙 f ∧ ∀ x y, ψ (x ⊗ y) = ψ y ≫ ψ x) :
    ∃ T : B → (𝟙 a ⟶ f ≫ r), Function.Surjective T ∧ (∀ x y, T x = T y ↔ Nonempty (x ≅ y)) ∧
      T (𝟙_ B) = adj.unit ∧ ∀ x y, T (x ⊗ y) = internalEndProduct adj (T x) (T y) := by
  obtain ⟨ψ, hs, hi, h₁, hm⟩ := h
  refine ⟨fun x => adj.unit ≫ ψ x ▷ r, (transpose_bijective adj).2.comp hs,
    fun x y => ((transpose_bijective adj).1.eq_iff).trans (hi x y), ?_, fun x y => ?_⟩
  · simp [h₁]
  · simp only [hm, transpose_comp]

end Transpose

section Classes

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {h : IsSegalSpace Y.zeroSlice} {y : Y.Obj}

/-- The path component of an arrow in the space of arrows of the first direction. -/
def arrowClass {m : ℕ} {Z : NUpleSimplicialSpace.{u} (m + 1)} {x z : Z.Obj}
    (g : (Z.homSpace x z).Obj) :
    SSet.π₀ (mapSpace Z.zeroSlice (Z.objZero x) (Z.objZero z)) :=
  SSet.π₀.mk g

/-- The sides of a composition witness compose. -/
theorem isComposite_arrowClass {m : ℕ} {Z : NUpleSimplicialSpace.{u} (m + 1)} {x y z : Z.Obj}
    (t : (Z.compSpace x y z).Obj) :
    IsComposite Z.zeroSlice (arrowClass (objMap (Z.compFirst x y z) t))
      (arrowClass (objMap (Z.compSecond x y z) t))
      (arrowClass (objMap (Z.compComposite x y z) t)) :=
  ⟨t, rfl, rfl, rfl⟩

/-- The class of an endomorphism of `y` in the homotopy category of the first direction. -/
def endClass (g : (Y.homSpace y y).Obj) : (⟨y⟩ : FirstHoCat Y h) ⟶ ⟨y⟩ :=
  (arrowClass g : FirstHoCat.Hom (Y := Y) (h := h) ⟨y⟩ ⟨y⟩)

/-- The identity arrow gives the identity. -/
theorem endClass_idHom : endClass (h := h) (Y.idHom y) = 𝟙 (⟨y⟩ : FirstHoCat Y h) := by
  rw [FirstHoCat.id_eq (Y := Y) (h := h) ⟨y⟩]
  rfl

/-- Every class comes from an endomorphism. -/
theorem endClass_surjective : Function.Surjective (endClass (h := h) (y := y)) :=
  SSet.π₀.mk_surjective

/-- The functor to the classes of arrows of the first direction of a complete space. -/
def hoCatToFirst {m : ℕ} {Z : NUpleSimplicialSpace.{u} (m + 1)} (hZ : IsCompleteNFoldSegal Z) :
    hoCat Z ⥤ FirstHoCat Z (PairEquivalence.isCompleteSegalSpace_zeroSlice hZ).1 :=
  hoCat.lift (fun x => ⟨x⟩)
    (fun x z => Quot.lift (arrowClass (Z := Z) (x := x) (z := z))
      (fun _ _ e => PairEquivalence.π₀_mk_eq_of_isEquivalentObj
        (PairEquivalence.isCompleteNFoldSegal_homSpace hZ x z) e))
    (fun x => by rw [FirstHoCat.id_eq (Y := Z) ⟨x⟩]; rfl)
    (fun x z w t => FirstHoCat.comp_eq (a := ⟨x⟩) (b := ⟨z⟩) (c := ⟨w⟩)
      (isComposite_arrowClass t))

/-- In a complete space two endomorphisms have one class exactly when they are isomorphic. -/
theorem endClass_eq_iff (hY : IsCompleteNFoldSegal Y) (g g' : (Y.homSpace y y).Obj) :
    endClass (h := h) g = endClass g' ↔ Nonempty (hoCat.mk g ≅ hoCat.mk g') := by
  have hZ := PairEquivalence.isCompleteNFoldSegal_homSpace hY y y
  have : SSet.KanComplex (mapSpace Y.zeroSlice (Y.objZero y) (Y.objZero y)) :=
    hZ.2.1 (zeroIndex (n + 1))
  exact ⟨fun e => (nonempty_edge_of_π₀_mk_eq _ e).elim fun e => hoCat.nonempty_iso_of_edge e,
    fun ⟨i⟩ => FirstHoCat.π₀_eq_of_iso (PairEquivalence.isCompleteSegalSpace_zeroSlice hZ)
      ((hoCatToFirst hZ).mapIso i)⟩

/-- The composite edge of a chain of two has the composite class. -/
theorem endClass_chainTwo (T : (endChainSpace Y y ⦋2⦌).Obj) :
    endClass (h := h) (objMap (chainEdge y (SimplexCategory.δ (1 : Fin 3))) T) =
      endClass (objMap (chainEdge y (SimplexCategory.δ (2 : Fin 3))) T) ≫
        endClass (objMap (chainEdge y (SimplexCategory.δ (0 : Fin 3))) T) := by
  obtain ⟨h₁, h₂, h₃⟩ := chainTwoToComp_sides Y y
  rw [← h₁, ← h₂, ← h₃]
  exact (FirstHoCat.comp_eq (a := (⟨y⟩ : FirstHoCat Y h)) (b := ⟨y⟩) (c := ⟨y⟩)
    ⟨objMap (chainTwoToComp Y y) T, rfl, rfl, rfl⟩).symm

end Classes

section Cells

open HomotopyBicategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {hX : IsNFoldSegal X}
  {a b : HomotopyBicategory X hX} {f : (X.homSpace a.obj b.obj).Obj}

/-- The first direction of a mapping object is a Segal space. -/
theorem isSegalSpace_mapping (hX : IsNFoldSegal X) (x y : X.Obj) :
    IsSegalSpace (X.homSpace x y).zeroSlice :=
  isSegalSpace_simplexSpace hX ![x, y]

/-- The 2-morphism of the homotopy 2-category that an endomorphism of `f` gives. -/
def twoCell (g : ((X.homSpace a.obj b.obj).homSpace f f).Obj) :
    (homMk f : a ⟶ b) ⟶ homMk f :=
  endClass (Y := X.homSpace a.obj b.obj) (h := isSegalSpace_mapping hX a.obj b.obj) (y := f) g

/-- The identity arrow gives the identity. -/
theorem twoCell_idHom :
    twoCell ((X.homSpace a.obj b.obj).idHom f) = 𝟙 (homMk f : a ⟶ b) :=
  endClass_idHom (Y := X.homSpace a.obj b.obj) (y := f)
    (h := isSegalSpace_mapping hX a.obj b.obj)

/-- Every 2-morphism comes from an endomorphism. -/
theorem twoCell_surjective (p : (homMk f : a ⟶ b) ⟶ homMk f) : ∃ g, twoCell g = p :=
  endClass_surjective (Y := X.homSpace a.obj b.obj) (y := f)
    (h := isSegalSpace_mapping hX a.obj b.obj) p

/-- In a complete space two endomorphisms give one 2-morphism exactly when they are isomorphic. -/
theorem twoCell_eq_iff (hc : IsCompleteNFoldSegal X)
    (g g' : ((X.homSpace a.obj b.obj).homSpace f f).Obj) :
    (twoCell g : (homMk f : a ⟶ b) ⟶ homMk f) = twoCell g' ↔
      Nonempty (hoCat.mk g ≅ hoCat.mk g') :=
  endClass_eq_iff (h := isSegalSpace_mapping hX a.obj b.obj)
    (PairEquivalence.isCompleteNFoldSegal_homSpace hc a.obj b.obj) g g'

/-- The composite of a chain of two gives the composite 2-morphism. -/
theorem twoCell_chainTwo (T : (endChainSpace (X.homSpace a.obj b.obj) f ⦋2⦌).Obj) :
    (twoCell (objMap (chainEdge f (SimplexCategory.δ (1 : Fin 3))) T) :
        (homMk f : a ⟶ b) ⟶ homMk f) =
      twoCell (objMap (chainEdge f (SimplexCategory.δ (2 : Fin 3))) T) ≫
        twoCell (objMap (chainEdge f (SimplexCategory.δ (0 : Fin 3))) T) :=
  endClass_chainTwo (h := isSegalSpace_mapping hX a.obj b.obj) T

end Cells

section Comparison

open scoped MonoidalCategory

universe v' u'

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {hX : IsNFoldSegal X}
  {a b : HomotopyBicategory X hX} {f : (X.homSpace a.obj b.obj).Obj}
  {B : Type u'} [Category.{v'} B] [MonoidalCategory B]

/-- A category of endomorphisms of `f` under composition maps onto the 2-morphisms from `f` to
itself, isomorphism classes to single ones, `x ⊗ y` to `y` followed by `x`. -/
theorem exists_twoCellMap (hc : IsCompleteNFoldSegal X)
    (c : EndComparisons (X.homSpace a.obj b.obj) f B) :
    ∃ ψ : B → ((HomotopyBicategory.homMk f : a ⟶ b) ⟶ HomotopyBicategory.homMk f),
      Function.Surjective ψ ∧ (∀ x y, ψ x = ψ y ↔ Nonempty (x ≅ y)) ∧
        ψ (𝟙_ B) = 𝟙 (HomotopyBicategory.homMk f : a ⟶ b) ∧
        ∀ x y, ψ (x ⊗ y) = ψ y ≫ ψ x := by
  have := c.isEquivalence
  have hY : IsCompleteNFoldSegal (X.homSpace a.obj b.obj) :=
    PairEquivalence.isCompleteNFoldSegal_homSpace hc a.obj b.obj
  let G := c.realize
  let g : B → ((X.homSpace a.obj b.obj).homSpace f f).Obj := fun x => (G.objPreimage x).as
  have key : ∀ x h, Nonempty (G.obj (hoCat.mk h) ≅ x) →
      (twoCell (g x) : (HomotopyBicategory.homMk f : a ⟶ b) ⟶ _) = twoCell h :=
    fun x h ⟨i⟩ => (twoCell_eq_iff hc _ _).2 ⟨G.preimageIso (G.objObjPreimageIso x ≪≫ i.symm)⟩
  refine ⟨fun x => twoCell (g x), fun p => ?_, fun x y => ⟨fun h => ?_, fun ⟨i⟩ => ?_⟩, ?_,
    fun x y => ?_⟩
  · obtain ⟨h, rfl⟩ := twoCell_surjective p
    exact ⟨G.obj (hoCat.mk h), key _ h ⟨Iso.refl _⟩⟩
  · obtain ⟨i⟩ := (twoCell_eq_iff hc _ _).1 h
    exact ⟨(G.objObjPreimageIso x).symm ≪≫ G.mapIso i ≪≫ G.objObjPreimageIso y⟩
  · exact key x (g y) ⟨G.objObjPreimageIso y ≪≫ i.symm⟩
  · refine (key _ _ ⟨(c.unitIso.app
      (hoCat.mk (idChain (X.homSpace a.obj b.obj) f ⦋0⦌))).symm⟩).trans ?_
    exact (congrArg twoCell (objMap_chainEdge_idChain f (SimplexCategory.σ (0 : Fin 1)))).trans
      twoCell_idHom
  · have := (isSegalChains f hY).pair
    obtain ⟨⟨T⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
      (F := edgePair (X.homSpace a.obj b.obj) f) (hoCat.mk (g x), hoCat.mk (g y))
    have i₁ := G.mapIso ((CategoryTheory.Prod.fst _ _).mapIso i) ≪≫ G.objObjPreimageIso x
    have i₂ := G.mapIso ((CategoryTheory.Prod.snd _ _).mapIso i) ≪≫ G.objObjPreimageIso y
    refine (key (x ⊗ y) _ ⟨(c.tensorIso.app ⟨T⟩).symm ≪≫ (i₁ ⊗ᵢ i₂)⟩).trans ?_
    exact (twoCell_chainTwo T).trans (congrArg₂ (· ≫ ·) (key y _ ⟨i₂⟩).symm (key x _ ⟨i₁⟩).symm)

end Comparison

end FurtherTheory
