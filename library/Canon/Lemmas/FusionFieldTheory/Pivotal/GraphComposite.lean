/-
Bimodule categories fixed by the graph of a cover are regular.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.Graph
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeFactor
import Canon.Lemmas.FusionFieldTheory.Pivotal.GraphDetection
import Canon.Lemmas.FusionFieldTheory.Pivotal.GraphReading
import Canon.TensorCat.TC.Composite

/-!
# Bimodule categories that fix a graph

Let `M` be a bimodule category from `D` to `C` with an object `m` at which the right action of
`F d` becomes the left action of `d`. In a composite of `M` with a bimodule category `Z` over
`C`, the left action of `F d` on `z` then becomes that of `d` on `m ⊠ z`. When `M` is the graph
of a cover `F` and the composite is again the graph, `Z` is the regular bimodule category.

* `FusionFieldTheory.compositeReading`: the left action of `F d` read in a composite.
* `FusionFieldTheory.exists_exchange_of_graph_composite`: the central generator.
* `FusionFieldTheory.nonempty_equivalence_regular_of_graph_composite`: the regular case.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {D C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k D C}
  {Z : FinBimodCat k C C} {P : FinBimodCat k D C} (c : Composite M Z P)
  {F : D.carrier ⥤ C.carrier} (m : M.carrier) (σ : ∀ d, m ⊙ᵣ F.obj d ≅ d ⊙ₗ m)

/-- In a composite, the pure tensor of `m` and `F d ⊙ₗ z` is `d` acting on that of `m` and `z`,
by the balancing and an exchange at `m`. -/
noncomputable def compositeReading (d : D.carrier) (z : Z.carrier) :
    (c.functor.functor.obj m).obj (F.obj d ⊙ₗ z) ≅ d ⊙ₗ (c.functor.functor.obj m).obj z :=
  (c.functor.balancing m (F.obj d) z).symm ≪≫ (c.functor.functor.mapIso (σ d)).app z ≪≫
    (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj z) d m).symm

/-- The morphism of a reading. -/
theorem compositeReading_hom (d : D.carrier) (z : Z.carrier) :
    (compositeReading c m σ d z).hom = (c.functor.balancing m (F.obj d) z).inv ≫
      (c.functor.functor.map (σ d).hom).app z ≫ δₗ (c.functor.functor.flip.obj z) d m :=
  rfl

/-- The inverse balancing is natural. -/
theorem balancing_inv_naturality {m m' : M.carrier} {x x' : C.carrier} {z z' : Z.carrier}
    (f : m ⟶ m') (g : x ⟶ x') (h : z ⟶ z') :
    (c.functor.functor.map f).app (x ⊙ₗ z) ≫ (c.functor.functor.obj m').map (g ⊙ₗₘ h) ≫
        (c.functor.balancing m' x' z').inv =
      (c.functor.balancing m x z).inv ≫ (c.functor.functor.map (f ⊙ᵣₘ g)).app z ≫
        (c.functor.functor.obj (m' ⊙ᵣ x')).map h := by
  rw [Iso.eq_inv_comp, ← reassoc_of% (c.functor.balancing_naturality f g h), Iso.hom_inv_id,
    Category.comp_id]

/-- Moving the acting object through the inverse balancing. -/
theorem balancing_inv_actionHomLeft (m : M.carrier) {x x' : C.carrier} (g : x ⟶ x')
    (z : Z.carrier) :
    (c.functor.functor.obj m).map (g ⊵ₗ z) ≫ (c.functor.balancing m x' z).inv =
      (c.functor.balancing m x z).inv ≫ (c.functor.functor.map (m ⊴ᵣ g)).app z := by
  simpa using balancing_inv_naturality c (𝟙 m) g (𝟙 z)

/-- Moving the first factor through the inverse balancing. -/
theorem balancing_inv_map {m m' : M.carrier} (f : m ⟶ m') (x : C.carrier) (z : Z.carrier) :
    (c.functor.functor.map f).app (x ⊙ₗ z) ≫ (c.functor.balancing m' x z).inv =
      (c.functor.balancing m x z).inv ≫ (c.functor.functor.map (f ⊵ᵣ x)).app z := by
  simpa using balancing_inv_naturality c f (𝟙 x) (𝟙 z)

/-- Moving the second factor through the inverse balancing. -/
theorem balancing_inv_actionHomRight (m : M.carrier) (x : C.carrier) {z z' : Z.carrier}
    (h : z ⟶ z') :
    (c.functor.functor.obj m).map (x ⊴ₗ h) ≫ (c.functor.balancing m x z').inv =
      (c.functor.balancing m x z).inv ≫ (c.functor.functor.obj (m ⊙ᵣ x)).map h := by
  simpa using balancing_inv_naturality c (𝟙 m) (𝟙 x) h

/-- The reading is natural in the acting object. -/
theorem compositeReading_naturality
    (hσ : ∀ {d d'} (g : d ⟶ d'), m ⊴ᵣ F.map g ≫ (σ d').hom = (σ d).hom ≫ g ⊵ₗ m)
    {d d' : D.carrier} (g : d ⟶ d') (z : Z.carrier) :
    (c.functor.functor.obj m).map (F.map g ⊵ₗ z) ≫ (compositeReading c m σ d' z).hom =
      (compositeReading c m σ d z).hom ≫ g ⊵ₗ (c.functor.functor.obj m).obj z := by
  simp only [compositeReading_hom, Category.assoc]
  rw [reassoc_of% (balancing_inv_actionHomLeft c m (F.map g) z), ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, hσ, Functor.map_comp, NatTrans.comp_app_assoc]
  exact congrArg _ (congrArg _ (δₗ_naturality_left (c.functor.functor.flip.obj z) g m))

/-- The reading is natural in the second factor. -/
theorem compositeReading_naturality_right (d : D.carrier) {z z' : Z.carrier} (f : z ⟶ z') :
    (c.functor.functor.obj m).map (F.obj d ⊴ₗ f) ≫ (compositeReading c m σ d z').hom =
      (compositeReading c m σ d z).hom ≫ d ⊴ₗ (c.functor.functor.obj m).map f := by
  simp only [compositeReading_hom, Category.assoc]
  rw [reassoc_of% (balancing_inv_actionHomRight c m (F.obj d) f), NatTrans.naturality_assoc,
    c.isBimoduleBalanced.1 d m f]

/-- The reading is multiplicative. -/
theorem compositeReading_tensor [F.Monoidal]
    (hσμ : ∀ d d', m ⊴ᵣ μ F d d' ≫ (σ (d ⊗ d')).hom = (αᵣ m (F.obj d) (F.obj d')).hom ≫
      (σ d).hom ⊵ᵣ F.obj d' ≫ (middleAssocIso d m (F.obj d')).hom ≫ d ⊴ₗ (σ d').hom ≫
        (αₗ d d' m).inv)
    (d d' : D.carrier) (z : Z.carrier) :
    (c.functor.functor.obj m).map ((αₗ (F.obj d) (F.obj d') z).inv ≫ μ F d d' ⊵ₗ z) ≫
        (compositeReading c m σ (d ⊗ d') z).hom =
      (compositeReading c m σ d (F.obj d' ⊙ₗ z)).hom ≫
        d ⊴ₗ (compositeReading c m σ d' z).hom ≫ (αₗ d d' _).inv := by
  have h4 : δₗ (c.functor.functor.flip.obj (F.obj d' ⊙ₗ z)) d m ≫
        d ⊴ₗ (c.functor.balancing m (F.obj d') z).inv =
      (c.functor.balancing (d ⊙ₗ m) (F.obj d') z).inv ≫
        (c.functor.functor.map (middleAssocIso d m (F.obj d')).hom).app z ≫
          δₗ (c.functor.functor.flip.obj z) d (m ⊙ᵣ F.obj d') := by
    rw [Iso.eq_inv_comp, reassoc_of% (c.isBimoduleBalanced.2.2.2.1 d m (F.obj d') z),
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  have h5 : δₗ (c.functor.functor.flip.obj z) d (d' ⊙ₗ m) ≫
      d ⊴ₗ δₗ (c.functor.functor.flip.obj z) d' m ≫
        (αₗ d d' ((c.functor.functor.obj m).obj z)).inv =
      (c.functor.functor.map (αₗ d d' m).inv).app z ≫
        δₗ (c.functor.functor.flip.obj z) (d ⊗ d') m := by
    rw [← cancel_mono (αₗ d d' ((c.functor.functor.obj m).obj z)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine Eq.symm ?_
    erw [δₗ_associativity (c.functor.functor.flip.obj z) d d' m]
    simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]
  have hp : (c.functor.balancing m (F.obj d) (F.obj d' ⊙ₗ z)).inv ≫
      (c.functor.balancing (m ⊙ᵣ F.obj d) (F.obj d') z).inv =
      (c.functor.functor.obj m).map (αₗ (F.obj d) (F.obj d') z).inv ≫
        (c.functor.balancing m (F.obj d ⊗ F.obj d') z).inv ≫
          (c.functor.functor.map (αᵣ m (F.obj d) (F.obj d')).hom).app z := by
    rw [← cancel_mono ((c.functor.balancing (m ⊙ᵣ F.obj d) (F.obj d') z).hom ≫
      (c.functor.balancing m (F.obj d) (F.obj d' ⊙ₗ z)).hom)]
    simp only [Category.assoc, c.functor.pentagon]
    simp [← Functor.map_comp]
  have h6 : δₗ (c.functor.functor.flip.obj z) d (m ⊙ᵣ F.obj d') ≫
      d ⊴ₗ (c.functor.functor.map (σ d').hom).app z =
      (c.functor.functor.map (d ⊴ₗ (σ d').hom)).app z ≫
        δₗ (c.functor.functor.flip.obj z) d (d' ⊙ₗ m) :=
    (δₗ_naturality_right (c.functor.functor.flip.obj z) d (σ d').hom).symm
  simp only [compositeReading_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    Functor.map_comp]
  rw [reassoc_of% (balancing_inv_actionHomLeft c m (μ F d d') z),
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, hσμ, reassoc_of% h4, reassoc_of% h6, h5,
    reassoc_of% (balancing_inv_map c (σ d).hom (F.obj d') z), reassoc_of% hp]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The reading commutes with the right action. -/
theorem compositeReading_middle (d : D.carrier) (z : Z.carrier) (x : C.carrier) :
    (c.functor.functor.obj m).map (middleAssocIso (F.obj d) z x).hom ≫
        (compositeReading c m σ d (z ⊙ᵣ x)).hom ≫
          d ⊴ₗ δᵣ (c.functor.functor.obj m) z x =
      δᵣ (c.functor.functor.obj m) (F.obj d ⊙ₗ z) x ≫
        (compositeReading c m σ d z).hom ⊵ᵣ x ≫ (middleAssocIso d _ x).hom := by
  have h2 := c.isBimoduleBalanced.2.1 (σ d).hom z x
  have h3 := c.isBimoduleBalanced.2.2.1 d m z x
  have h5 : (c.functor.functor.obj m).map (middleAssocIso (F.obj d) z x).hom ≫
      (c.functor.balancing m (F.obj d) (z ⊙ᵣ x)).inv ≫
        δᵣ (c.functor.functor.obj (m ⊙ᵣ F.obj d)) z x =
      δᵣ (c.functor.functor.obj m) (F.obj d ⊙ₗ z) x ≫
        (c.functor.balancing m (F.obj d) z).inv ⊵ᵣ x := by
    rw [← cancel_mono ((c.functor.balancing m (F.obj d) z).hom ⊵ᵣ x)]
    simp only [Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]
    rw [← c.isBimoduleBalanced.2.2.2.2 m (F.obj d) z x]
    simp [← Functor.map_comp_assoc]
  simp only [compositeReading_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [h3, reassoc_of% h2, reassoc_of% h5]

section Graph

variable {D C : FinTensorCat.{w, v, u} k} {F : D.carrier ⥤ C.carrier} [F.Monoidal]
  {hF : IsRightExactLinear k F} {Z : FinBimodCat k C C} {P : FinBimodCat k D C}

/-- The exchange at the unit of a graph. -/
noncomputable def graphUnitExchange (F : D.carrier ⥤ C.carrier) (d : D.carrier) :
    𝟙_ C.carrier ⊗ F.obj d ≅ F.obj d ⊗ 𝟙_ C.carrier :=
  λ_ (F.obj d) ≪≫ (ρ_ (F.obj d)).symm

/-- If a bimodule category fixes the graph of a tensor functor, it has a free right generator
with a natural multiplicative exchange past the image of the functor. -/
theorem exists_exchange_of_graph_composite (c : Composite (graphBimod F hF) Z P)
    (e : Bicategory.Equivalence P (graphBimod F hF)) :
    ∃ (n : Z.carrier) (χ : ∀ d, n ⊙ᵣ F.obj d ≅ F.obj d ⊙ₗ n),
      ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).IsEquivalence ∧
      (∀ {d d'} (g : d ⟶ d'),
        n ⊴ᵣ F.map g ≫ (χ d').hom = (χ d).hom ≫ F.map g ⊵ₗ n) ∧
      ∀ d d', n ⊴ᵣ μ F d d' ≫ (χ (d ⊗ d')).hom =
        (αᵣ n (F.obj d) (F.obj d')).hom ≫ (χ d).hom ⊵ᵣ F.obj d' ≫
          (middleAssocIso (F.obj d) n (F.obj d')).hom ≫ F.obj d ⊴ₗ (χ d').hom ≫
            (αₗ (F.obj d) (F.obj d') n).inv ≫ μ F d d' ⊵ₗ n := by
  let a : P ⟶ graphBimod F hF := e.hom
  let T := c.functor.functor
  let m : (graphBimod F hF).carrier := (𝟙_ C.carrier : C.carrier)
  have hm : (MonoidalRightAction.actionLeft C.carrier m).IsEquivalence :=
    (CategoryTheory.Equivalence.refl.changeFunctor
      (NatIso.ofComponents (fun x => (λ_ x).symm) (fun g => leftUnitor_inv_naturality g) :
        𝟭 C.carrier ≅ (curriedTensor C.carrier).obj (𝟙_ C.carrier))).isEquivalence_functor
  have h₁ : (T.obj m).IsEquivalence := Dualizable.isEquivalence_obj_of_free
    c.isRelativeDeligneProduct Z.isFiniteAbelian.abelian
    (graphBimod F hF).rightAction_bilinear Z.leftAction_bilinear m
  let η : 𝟭 P.carrier ≅ a.toFunctor ⋙ e.inv.toFunctor :=
    ⟨e.unit.hom.1, e.unit.inv.1, congrArg (fun t => t.1) e.unit.hom_inv_id,
      congrArg (fun t => t.1) e.unit.inv_hom_id⟩
  let ε : e.inv.toFunctor ⋙ a.toFunctor ≅ 𝟭 (graphBimod F hF).carrier :=
    ⟨e.counit.hom.1, e.counit.inv.1, congrArg (fun t => t.1) e.counit.hom_inv_id,
      congrArg (fun t => t.1) e.counit.inv_hom_id⟩
  have h₂ : a.toFunctor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk a.toFunctor e.inv.toFunctor η ε).isEquivalence_functor
  let Ψ : Z.carrier ⥤ C.carrier := T.obj m ⋙ a.toFunctor
  have : Ψ.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ (T.obj m) a.toFunctor h₁ h₂
  let σ : ∀ d : D.carrier, m ⊙ᵣ F.obj d ≅ d ⊙ₗ m := fun d => graphUnitExchange F d
  let _ := a.leftLinear
  let _ := a.rightLinear
  let R : ∀ (z : Z.carrier) (x : C.carrier), Ψ.obj (z ⊙ᵣ x) ≅ Ψ.obj z ⊗ x := fun z x =>
    a.toFunctor.mapIso (Functor.RightLinear.μᵣIso (T.obj m) z x).symm ≪≫
      (Functor.RightLinear.μᵣIso a.toFunctor ((T.obj m).obj z) x).symm
  let L : ∀ (d : D.carrier) (z : Z.carrier),
      Ψ.obj (F.obj d ⊙ₗ z) ≅ F.obj d ⊗ Ψ.obj z := fun d z =>
    a.toFunctor.mapIso (compositeReading c m σ d z) ≪≫
      (Functor.LeftLinear.μₗIso a.toFunctor d ((T.obj m).obj z)).symm
  have hσ : ∀ {d d'} (g : d ⟶ d'), m ⊴ᵣ F.map g ≫ (σ d').hom = (σ d).hom ≫ g ⊵ₗ m :=
    fun {d d'} g => by
      change (𝟙_ C.carrier) ◁ F.map g ≫ (graphUnitExchange F d').hom =
        (graphUnitExchange F d).hom ≫ F.map g ▷ 𝟙_ C.carrier
      simp [graphUnitExchange]
  have hσμ : ∀ d d', m ⊴ᵣ μ F d d' ≫ (σ (d ⊗ d')).hom = (αᵣ m (F.obj d) (F.obj d')).hom ≫
      (σ d).hom ⊵ᵣ F.obj d' ≫ (middleAssocIso d m (F.obj d')).hom ≫ d ⊴ₗ (σ d').hom ≫
        (αₗ d d' m).inv := fun d d' => by
    change (𝟙_ C.carrier) ◁ μ F d d' ≫ (graphUnitExchange F (d ⊗ d')).hom =
      (α_ (𝟙_ C.carrier) (F.obj d) (F.obj d')).inv ≫
        (graphUnitExchange F d).hom ▷ F.obj d' ≫ (α_ _ _ _).hom ≫
          F.obj d ◁ (graphUnitExchange F d').hom ≫
            ((α_ (F.obj d) (F.obj d') (𝟙_ C.carrier)).inv ≫ μ F d d' ▷ 𝟙_ C.carrier)
    simp only [graphUnitExchange, Iso.trans_hom, Iso.symm_hom]
    monoidal
  have hcomp : ∀ {x y z : P.carrier} (f : x ⟶ y) (g : y ⟶ z),
      a.toFunctor.map (f ≫ g) = a.toFunctor.map f ≫ a.toFunctor.map g :=
    fun f g => a.toFunctor.map_comp f g
  refine exists_exchange_of_readings (F := F) Ψ R L ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z x y g
    change a.toFunctor.map ((T.obj m).map (z ⊴ᵣ g)) ≫ a.toFunctor.map (δᵣ (T.obj m) z y) ≫
        δᵣ a.toFunctor ((T.obj m).obj z) y =
      (a.toFunctor.map (δᵣ (T.obj m) z x) ≫ δᵣ a.toFunctor ((T.obj m).obj z) x) ≫
        a.toFunctor.obj ((T.obj m).obj z) ⊴ᵣ g
    rw [← Functor.map_comp_assoc, δᵣ_naturality_right (T.obj m) z g, hcomp, Category.assoc,
      Category.assoc, δᵣ_naturality_right a.toFunctor]
  · intro z z' f x
    change a.toFunctor.map ((T.obj m).map (f ⊵ᵣ x)) ≫ a.toFunctor.map (δᵣ (T.obj m) z' x) ≫
        δᵣ a.toFunctor ((T.obj m).obj z') x =
      (a.toFunctor.map (δᵣ (T.obj m) z x) ≫ δᵣ a.toFunctor ((T.obj m).obj z) x) ≫
        a.toFunctor.map ((T.obj m).map f) ⊵ᵣ x
    rw [← Functor.map_comp_assoc, δᵣ_naturality_left (T.obj m) f x, hcomp, Category.assoc,
      Category.assoc, δᵣ_naturality_left a.toFunctor]
  · intro z x y
    change a.toFunctor.map ((T.obj m).map (αᵣ z x y).hom) ≫
        (a.toFunctor.map (δᵣ (T.obj m) (z ⊙ᵣ x) y) ≫
          δᵣ a.toFunctor ((T.obj m).obj (z ⊙ᵣ x)) y) ≫
        (a.toFunctor.map (δᵣ (T.obj m) z x) ≫ δᵣ a.toFunctor ((T.obj m).obj z) x) ⊵ᵣ y =
      (a.toFunctor.map (δᵣ (T.obj m) z (x ⊗ y)) ≫
        δᵣ a.toFunctor ((T.obj m).obj z) (x ⊗ y)) ≫
          (αᵣ (a.toFunctor.obj ((T.obj m).obj z)) x y).hom
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [δᵣ_associativity a.toFunctor, ← reassoc_of% (δᵣ_naturality_left a.toFunctor
      (δᵣ (T.obj m) z x) y), ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, δᵣ_associativity (T.obj m)]
    simp only [Category.assoc]
  · intro d d' g z
    change a.toFunctor.map ((T.obj m).map (F.map g ⊵ₗ z)) ≫
        a.toFunctor.map (compositeReading c m σ d' z).hom ≫
          δₗ a.toFunctor d' ((T.obj m).obj z) =
      (a.toFunctor.map (compositeReading c m σ d z).hom ≫
        δₗ a.toFunctor d ((T.obj m).obj z)) ≫ g ⊵ₗ a.toFunctor.obj ((T.obj m).obj z)
    rw [← Functor.map_comp_assoc, compositeReading_naturality c m σ hσ g z, hcomp,
      Category.assoc, Category.assoc, δₗ_naturality_left a.toFunctor]
  · intro d z z' f
    change a.toFunctor.map ((T.obj m).map (F.obj d ⊴ₗ f)) ≫
        a.toFunctor.map (compositeReading c m σ d z').hom ≫
          δₗ a.toFunctor d ((T.obj m).obj z') =
      (a.toFunctor.map (compositeReading c m σ d z).hom ≫
        δₗ a.toFunctor d ((T.obj m).obj z)) ≫ d ⊴ₗ a.toFunctor.map ((T.obj m).map f)
    rw [← Functor.map_comp_assoc, compositeReading_naturality_right c m σ d f, hcomp,
      Category.assoc, Category.assoc, δₗ_naturality_right a.toFunctor]
  · intro d d' z
    change a.toFunctor.map ((T.obj m).map ((αₗ (F.obj d) (F.obj d') z).inv ≫ μ F d d' ⊵ₗ z)) ≫
        a.toFunctor.map (compositeReading c m σ (d ⊗ d') z).hom ≫
          δₗ a.toFunctor (d ⊗ d') ((T.obj m).obj z) =
      (a.toFunctor.map (compositeReading c m σ d (F.obj d' ⊙ₗ z)).hom ≫
        δₗ a.toFunctor d ((T.obj m).obj (F.obj d' ⊙ₗ z))) ≫
          d ⊴ₗ (a.toFunctor.map (compositeReading c m σ d' z).hom ≫
            δₗ a.toFunctor d' ((T.obj m).obj z)) ≫
            (αₗ d d' (a.toFunctor.obj ((T.obj m).obj z))).inv
    have hassoc := δₗ_associativity a.toFunctor d d' ((T.obj m).obj z)
    rw [← Functor.map_comp_assoc, compositeReading_tensor c m σ hσμ d d' z]
    simp only [hcomp, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← reassoc_of% (δₗ_naturality_right a.toFunctor d (compositeReading c m σ d' z).hom)]
    refine congrArg _ (congrArg _ ?_)
    rw [← cancel_mono (αₗ d d' (a.toFunctor.obj ((T.obj m).obj z))).hom, Category.assoc,
      hassoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp [T]
  · intro d z x
    change a.toFunctor.map ((T.obj m).map (middleAssocIso (F.obj d) z x).hom) ≫
        (a.toFunctor.map (compositeReading c m σ d (z ⊙ᵣ x)).hom ≫
          δₗ a.toFunctor d ((T.obj m).obj (z ⊙ᵣ x))) ≫
        d ⊴ₗ (a.toFunctor.map (δᵣ (T.obj m) z x) ≫ δᵣ a.toFunctor ((T.obj m).obj z) x) =
      (a.toFunctor.map (δᵣ (T.obj m) (F.obj d ⊙ₗ z) x) ≫
        δᵣ a.toFunctor ((T.obj m).obj (F.obj d ⊙ₗ z)) x) ≫
          (a.toFunctor.map (compositeReading c m σ d z).hom ≫
            δₗ a.toFunctor d ((T.obj m).obj z)) ⊵ᵣ x ≫
              (middleAssocIso d (a.toFunctor.obj ((T.obj m).obj z)) x).hom
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← reassoc_of% (δₗ_naturality_right a.toFunctor d (δᵣ (T.obj m) z x)),
      ← reassoc_of% (δᵣ_naturality_left a.toFunctor (compositeReading c m σ d z).hom x),
      ← a.middle d ((T.obj m).obj z) x]
    simp only [← Functor.map_comp_assoc]
    exact congrArg (fun f => a.toFunctor.map f ≫ _) (compositeReading_middle c m σ d z x)

end Graph

section VecG

variable {E G : Type v} [Group E] [Group G] [Finite E] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}
  {F : (VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ E kˣ)).carrier ⥤
    (VecG.finTensorCat k ω).carrier} [F.Monoidal] {hF : IsRightExactLinear k F}

/-- A bimodule category over `Vec_G^ω` that fixes the graph of a cover by `Vec_E` with injective
inflation in degree two is the regular one. -/
theorem nonempty_equivalence_regular_of_graph_composite (p : E →* G) (hp : Function.Surjective p)
    (hinf : ∀ (β : G → G → kˣ) (μ : E → kˣ),
      (∀ a b, μ a * μ b = β (p a) (p b) * μ (a * b)) →
        ∃ ρ : G → kˣ, ∀ g g', β g g' * ρ (g * g') = ρ g * ρ g')
    (e : ∀ a, F.obj (VecG.single k (1 : groupCohomology.mulCocycles₃ E kˣ) a) ≅
      VecG.single k ω (p a))
    {Z : FinBimodCat k (VecG.finTensorCat k ω) (VecG.finTensorCat k ω)}
    {P : FinBimodCat k (VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ E kˣ))
      (VecG.finTensorCat k ω)}
    (c : Composite (graphBimod F hF) Z P) (a : Bicategory.Equivalence P (graphBimod F hF)) :
    Nonempty (Bicategory.Equivalence (regular (VecG.finTensorCat k ω)) Z) := by
  obtain ⟨n, χ, hfree, hχ, hχμ⟩ := exists_exchange_of_graph_composite c a
  exact nonempty_equivalence_regular_of_exchange p hp hinf e n hfree χ (fun g => hχ g) hχμ

end VecG

end FusionFieldTheory
