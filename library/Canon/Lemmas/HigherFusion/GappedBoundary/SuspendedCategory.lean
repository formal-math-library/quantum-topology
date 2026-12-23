import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar
import Canon.Lemmas.HigherFusion.GappedBoundary.SuspendedCategory.Space
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Nonzero 2-morphisms of the double suspension of a category

In the double suspension of a category `C` the objects of `C` are 2-morphisms.  Such a 2-morphism
is zero when the object is a zero object, and nonzero when it has two endomorphisms.

## Main results

* `HigherFusion.SuspendedCategory.isNonzeroTwoMorphism_cell`: an object with two endomorphisms is
  a nonzero 2-morphism.
* `HigherFusion.SuspendedCategory.not_isNonzeroTwoMorphism_cell`: a zero object is a zero one.
-/

namespace HigherFusion.SuspendedCategory

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation
open CartesianMonoidalCategory MonoidalCategory

noncomputable section

variable {C : Type} [SmallCategory C] (o : C)

/-- Where equivalent top cells are equal, a 2-morphism with endomorphisms over two different cells
is nonzero. -/
theorem isNonzeroTwoMorphism_of_endomorphisms {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ u v, IsEquivalentObj (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v → u = v)
    {ι : Type} {p : ((Y.curry _⦋1⦌).curry _⦋1⦌).Obj}
    {l : ι → (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (hl : HasEndomorphismsOver Y p l) {u v : ι} (huv : l u ≠ l v) :
    IsNonzeroTwoMorphism Y p := by
  obtain ⟨a, b, f, g, θ, hθ, hl⟩ := hl
  obtain ⟨η, hη⟩ := hl u
  obtain ⟨η', hη'⟩ := hl v
  refine ⟨a, b, f, g, θ, hθ ▸ isEquivalentObj_self _ _, ?_⟩
  by_cases h : IsEquivalentObj ((twoHom Y f g).homSpace θ θ) η ((twoHom Y f g).idHom θ)
  · have e := hY _ _ (isEquivalentObj_objMap (SplitBar.cell θ θ) h)
    exact ⟨η', fun h' => huv (hη.symm.trans (e.trans
      ((hY _ _ (isEquivalentObj_objMap (SplitBar.cell θ θ) h')).symm.trans hη')))⟩
  · exact ⟨η, h⟩

/-- The 2-morphism of an object with two endomorphisms is nonzero. -/
theorem isNonzeroTwoMorphism_cell {X : C} {u v : X ⟶ X} (huv : u ≠ v) :
    IsNonzeroTwoMorphism (space C o) (cell o X) :=
  isNonzeroTwoMorphism_of_endomorphisms (fun _ _ => eq_of_isEquivalentObj o)
    (exists_endomorphisms o X) (u := u) (v := v)
    fun e => huv (by
      have h := CategoryTheory.Functor.congr_hom
        (show ComposableArrows.mk₁ u = ComposableArrows.mk₁ v from congrArg (fun z => z.1.2.2) e)
        (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      exact h.trans ((Category.id_comp _).trans (Category.comp_id v)))

/-- An object of the nerve equivalent to a zero object is zero. -/
theorem isZero_of_isEquivalentObj {X Y : C} (hX : Limits.IsZero X)
    (h : IsEquivalentObj (discreteSpace.obj (nerve C)) (nerveEquiv.symm Y) (nerveEquiv.symm X)) :
    Limits.IsZero Y := by
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, -⟩ :=
    (IsEquivalentObj.eq_2 0 (discreteSpace.obj (nerve C)) (nerveEquiv.symm Y)
      (nerveEquiv.symm X)).mp h
  obtain ⟨u, rfl⟩ := Quot.exists_rep u
  obtain ⟨v, rfl⟩ := Quot.exists_rep v
  have hq : ∀ (W : NUpleSimplicialSpace.{0} 0) (a b : W.Obj),
      Quot.mk (IsEquivalentObj W) a = Quot.mk _ b → SSet.π₀.mk a = SSet.π₀.mk b := fun W a b =>
    ((⟨fun _ => rfl, Eq.symm, Eq.trans⟩ : Equivalence (IsEquivalentObj W)).quot_mk_eq_iff a b).1
  have e := (discreteSpace.nerve_exists_comp_iff u v _).1
    ⟨t, hq _ _ _ h1, hq _ _ _ h2, hq _ _ _ h3⟩
  rw [discreteSpace.nerveHomEquiv_idHom] at e
  refine ⟨fun Z => ⟨⟨⟨discreteSpace.nerveHomEquiv Y X u ≫ hX.to_ Z⟩, fun k => ?_⟩⟩,
    fun Z => ⟨⟨⟨hX.from_ Z ≫ discreteSpace.nerveHomEquiv X Y v⟩, fun k => ?_⟩⟩⟩
  · rw [← Category.id_comp k, ← e, Category.assoc]
    exact congrArg _ (hX.eq_of_src _ _)
  · rw [← Category.comp_id k, ← e, ← Category.assoc]
    exact congrArg (· ≫ _) (hX.eq_of_tgt _ _)

/-- With constant paths a 2-morphism is zero when over all cells equivalent to it only one top cell
has both ends there. -/
theorem not_isNonzeroTwoMorphism_of_unique {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ m, HasConstantPaths (Y.obj m)) (p : ((Y.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (h : ∀ q, IsEquivalentObj ((Y.curry _⦋1⦌).curry _⦋1⦌) q p → ∀ c c',
      (∀ j : Fin 2, ((((Y.curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 0))).app (op ⦋0⦌) c =
        ((((Y.curry _⦋1⦌).curry _⦋1⦌).map
          (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌)) q) →
      (∀ j : Fin 2, ((((Y.curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 0))).app (op ⦋0⦌) c' =
        ((((Y.curry _⦋1⦌).curry _⦋1⦌).map
          (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌)) q) → c = c') :
    ¬ IsNonzeroTwoMorphism Y p := by
  rintro ⟨a, b, f, g, θ, hθ, η, hη⟩
  have h1 := hasConstantPaths_homSpace Y hY a b
  have h2 := hasConstantPaths_homSpace _ h1 f g
  have nat : ∀ {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K')
      (w : ((twoHom Y f g).obj K) _⦋0⦌),
      (((Y.curry _⦋1⦌).curry _⦋1⦌).map φ).app (op ⦋0⦌)
          (((doubleArrowMap Y f g).app K).app (op ⦋0⦌) w) =
        ((doubleArrowMap Y f g).app K').app (op ⦋0⦌)
          (((twoHom Y f g).map φ).app (op ⦋0⦌) w) :=
    fun φ w => (congrArg (fun ψ => ψ.app (op ⦋0⦌) w) ((doubleArrowMap Y f g).naturality φ)).symm
  have hend : ∀ (ξ : ((twoHom Y f g).homSpace θ θ).Obj) (j : Fin 2),
      ((((Y.curry _⦋1⦌).curry _⦋1⦌).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 0))).app (op ⦋0⦌)
          (objMap (SplitBar.cell θ θ) ξ) =
        ((((Y.curry _⦋1⦌).curry _⦋1⦌).map
          (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌))
            (objMap (doubleArrowMap Y f g) θ) := fun ξ j => by
    refine Eq.trans ?_ (nat _ θ).symm
    refine (nat _ _).trans (congrArg _ ?_)
    fin_cases j
    · exact (face_homSpaceArrow _ h2 θ θ _ ξ).1
    · exact (face_homSpaceArrow _ h2 θ θ _ ξ).2
  exact hη (SplitBar.injective_cell hY θ θ (h _ hθ _ _ (hend η) (hend _)) ▸
    isEquivalentObj_self _ _)

/-- The top cell `u` has both ends at the 2-morphism `y`. -/
def HasEnds (V : NUpleSimplicialSpace.{0} 1) (y : V.Obj) (u : (V.curry _⦋1⦌).Obj) : Prop :=
  ∀ j : Fin 2, ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 0))).app
    (op ⦋0⦌) u = (V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) y

/-- Maps keep the ends of cells. -/
theorem HasEnds.map {W V : NUpleSimplicialSpace.{0} 1} (φ : W ⟶ V) {y : W.Obj}
    {u : (W.curry _⦋1⦌).Obj} (h : HasEnds W y u) :
    HasEnds V (objMap φ y) (objMap ((curryMap φ).app (op ⦋1⦌)) u) := by
  intro j
  refine Eq.trans (congrArg (fun ψ => ((NatTrans.app ψ (op (zeroIndex 0))).app (op ⦋0⦌)) u)
    ((curryMap φ).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)).symm ?_
  refine Eq.trans (congrArg (((curryMap φ).app (op ⦋0⦌)).app (op (zeroIndex 0)) |>.app (op ⦋0⦌))
    (h j)) ?_
  exact congrArg (fun ψ : W.obj (op (zeroIndex 1)) ⟶
      V.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) => (ψ.app (op ⦋0⦌)) y)
    (φ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

/-- In a constant space a cell is the point at its ends. -/
theorem HasEnds.eq_of_const {Z : SSet.{0}} {y : (NUpleSimplicialSpace.const 1 Z).Obj}
    {u : ((NUpleSimplicialSpace.const 1 Z).curry _⦋1⦌).Obj}
    (h : HasEnds (NUpleSimplicialSpace.const 1 Z) y u) : u = y :=
  h 0

/-- With constant paths a 2-morphism is zero when two maps determine the top cells, the one to
constant spaces and the other to a space with one cell with both ends at each point equivalent to
the image of the 2-morphism. -/
theorem not_isNonzeroTwoMorphism_of_maps {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ m, HasConstantPaths (Y.obj m)) {Z : SSet.{0}} {V : NUpleSimplicialSpace.{0} 1}
    (β : (Y.curry _⦋1⦌).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 Z)
    (γ : (Y.curry _⦋1⦌).curry _⦋1⦌ ⟶ V) (p : ((Y.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hinj : ∀ u v, objMap ((curryMap β).app (op ⦋1⦌)) u = objMap ((curryMap β).app (op ⦋1⦌)) v →
      objMap ((curryMap γ).app (op ⦋1⦌)) u = objMap ((curryMap γ).app (op ⦋1⦌)) v → u = v)
    (huniq : ∀ y, IsEquivalentObj V y (objMap γ p) →
      ∀ u v, HasEnds V y u → HasEnds V y v → u = v) :
    ¬ IsNonzeroTwoMorphism Y p :=
  not_isNonzeroTwoMorphism_of_unique hY p fun _ hq c c' hc hc' =>
    hinj c c' ((HasEnds.map β hc).eq_of_const.trans (HasEnds.map β hc').eq_of_const.symm)
      (huniq _ (isEquivalentObj_objMap γ hq) _ _ (HasEnds.map γ hc) (HasEnds.map γ hc'))

/-- A top cell is given by its cuts and its chain. -/
theorem eq_of_shape_of_chain (u v : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (h : objMap ((curryMap (shapeMap o)).app (op ⦋1⦌)) u =
      objMap ((curryMap (shapeMap o)).app (op ⦋1⦌)) v)
    (h' : objMap ((curryMap (chainMap o)).app (op ⦋1⦌)) u =
      objMap ((curryMap (chainMap o)).app (op ⦋1⦌)) v) : u = v :=
  have e : (u.1.1, u.1.2.1) = (v.1.1, v.1.2.1) := h
  have e' : u.1.2.2 = v.1.2.2 := h'
  Subtype.ext (Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg Prod.snd e :) e'))

/-- Two morphisms between zero objects, as cells of the nerve with the same ends, are equal. -/
theorem eq_of_hasEnds_of_isZero {Y : C} (hY : Limits.IsZero Y)
    {u v : ((discreteSpace.obj (nerve C)).curry _⦋1⦌).Obj}
    (hu : HasEnds (discreteSpace.obj (nerve C)) (nerveEquiv.symm Y) u)
    (hv : HasEnds (discreteSpace.obj (nerve C)) (nerveEquiv.symm Y) v) : u = v := by
  have ends : ∀ (w : ComposableArrows C 1) (j : Fin 2),
      (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op w =
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (nerveEquiv.symm Y) →
      w.obj j = Y := fun w j h => congrArg (fun z : ComposableArrows C 0 => z.obj 0) h
  have hu₀ := ends u 0 (hu 0)
  have hu₁ := ends u 1 (hu 1)
  have hv₀ := ends v 0 (hv 0)
  have hv₁ := ends v 1 (hv 1)
  refine ComposableArrows.ext₁ (hu₀.trans hv₀.symm) (hu₁.trans hv₁.symm) ?_
  exact (hu₀ ▸ hY).eq_of_src _ _

/-- The 2-morphism of a zero object is zero. -/
theorem not_isNonzeroTwoMorphism_cell {X : C} (hX : Limits.IsZero X) :
    ¬ IsNonzeroTwoMorphism (space C o) (cell o X) := by
  refine not_isNonzeroTwoMorphism_of_maps (hasConstantPaths C o) (shapeMap o) (chainMap o) _
    (eq_of_shape_of_chain o) fun y hy u v hu hv => ?_
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  exact eq_of_hasEnds_of_isZero (isZero_of_isEquivalentObj hX hy) hu hv

end

end HigherFusion.SuspendedCategory
