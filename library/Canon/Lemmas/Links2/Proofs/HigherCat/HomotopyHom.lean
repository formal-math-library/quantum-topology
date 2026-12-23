/-
The mapping space with its paths written from the objects to the ends of the arrow.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.HigherCat.MappingSpace
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.Links2.Proofs.HigherCat.ReversedPaths
import Canon.Other.Proofs.HigherCategory.SegalSpace.HomotopyHom

/-!
# Mapping spaces with paths from the objects to the arrow

A point of `Canon.MultiSimplicialSpace.homotopyHom x y` is an arrow with paths from `x` to its
source and from `y` to its target; a point of `HigherCat.NUpleSimplicialSpace.mappingSpace` is an
arrow with paths from its source to `x` and from its target to `y`. The first space is isomorphic
to the homotopy fibre product of the two objects and (source, target), the second is the one with
the factors in the other order. If all levels of `X` are Kan complexes, as they are for the Segal
spaces of the sources, both map to a third space by weak homotopy equivalences at every
multi-index, and these maps do not change the arrow.

## Main definitions and results

* `Published2.Links.HigherCat.homotopyHomTo`: the isomorphism with the homotopy fibre product.
* `Published2.Links.HigherCat.isWeakEquivalence_homotopyHomToCommon`,
  `Published2.Links.HigherCat.isWeakEquivalence_mappingSpaceToCommon`: the two weak homotopy
  equivalences.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Canon.MultiSimplicialSpace (objectSimplex homotopyHom)

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace _root_.HigherCat.Bridge

/-! ### Families of paths -/

section Paths

variable {P S A B C D : SSet.{0}}

/-- The value of a composite on a simplex. -/
private theorem app_app_eq {φ : A ⟶ B} {ψ : B ⟶ C} {χ : A ⟶ C} (h : φ ≫ ψ = χ)
    (l : SimplexCategoryᵒᵖ) (s : A.obj l) : ψ.app l (φ.app l s) = χ.app l s := by
  rw [← h]
  rfl

/-- The start of the image of a family of paths. -/
private theorem ev_zero_yonedaEquiv_curry {l : SimplexCategory}
    (p : SSet.stdSimplex.obj l ⊗ Δ[1] ⟶ A) (e : A ⟶ B) {σ : A.obj (op l)}
    (h : SSet.ι₀ ≫ p = SSet.yonedaEquiv.symm σ) :
    (pathSpace.ev B 0).app (op l)
      (SSet.yonedaEquiv (MonoidalClosed.curry ((β_ _ _).hom ≫ p ≫ e))) = e.app _ σ := by
  refine (pathSpace_ev_app_yonedaEquiv_curry (p ≫ e) 0).trans ?_
  rw [(pathSpace_incl_braiding _).1, ← Category.assoc, h, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- The end of the image of a family of paths. -/
private theorem ev_one_yonedaEquiv_curry {l : SimplexCategory}
    (p : SSet.stdSimplex.obj l ⊗ Δ[1] ⟶ A) (e : A ⟶ B) {σ : A.obj (op l)}
    (h : SSet.ι₁ ≫ p = SSet.yonedaEquiv.symm σ) :
    (pathSpace.ev B 1).app (op l)
      (SSet.yonedaEquiv (MonoidalClosed.curry ((β_ _ _).hom ≫ p ≫ e))) = e.app _ σ := by
  refine (pathSpace_ev_app_yonedaEquiv_curry (p ≫ e) 1).trans ?_
  rw [(pathSpace_incl_braiding _).2, ← Category.assoc, h, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- Applying maps to the components of a path in a product. -/
private theorem pair_comp_ihom_map (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) (α : A ⟶ C)
    (β : B ⟶ D) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (α ⊗ₘ β) =
      pathSpace.pair (p ≫ (ihom Δ[1]).map α) (q ≫ (ihom Δ[1]).map β) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, pathSpace.pair,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right, lift_map]

/-- The components of a path in a product. -/
private theorem pair_comp_ihom_map_fst (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (fst A B) = p ∧
      pathSpace.pair p q ≫ (ihom Δ[1]).map (snd A B) = q := by
  constructor <;>
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry]
    simp

/-- A family of paths in a product is determined by its components. -/
private theorem pathSpace_prod_ext {l : SimplexCategoryᵒᵖ} {s t : (pathSpace (A ⊗ B)).obj l}
    (h₁ : ((ihom Δ[1]).map (fst A B)).app l s = ((ihom Δ[1]).map (fst A B)).app l t)
    (h₂ : ((ihom Δ[1]).map (snd A B)).app l s = ((ihom Δ[1]).map (snd A B)).app l t) : s = t := by
  have key : ∀ {C : SSet.{0}} (φ : A ⊗ B ⟶ C),
      ((ihom Δ[1]).map φ).app l s = ((ihom Δ[1]).map φ).app l t →
      MonoidalClosed.uncurry ((SSet.yonedaEquiv (n := l.unop)).symm s) ≫ φ =
        MonoidalClosed.uncurry ((SSet.yonedaEquiv (n := l.unop)).symm t) ≫ φ := by
    intro C φ h
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right]
    refine congrArg MonoidalClosed.uncurry (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact h
  exact (SSet.yonedaEquiv (n := l.unop)).symm.injective (MonoidalClosed.uncurry_injective
    (CartesianMonoidalCategory.hom_ext _ _ (key _ h₁) (key _ h₂)))

/-- The ends of a component of the path of a family of points of a homotopy fibre product over a
product. -/
private theorem path_map_ev {F : A ⟶ C} {G : B ⟶ C} (q : S ⟶ hoPullback F G) (π : C ⟶ D) :
    ((q ≫ hoPullback.path F G) ≫ (ihom Δ[1]).map π) ≫ pathSpace.ev _ 0 =
        (q ≫ hoPullback.fst F G) ≫ F ≫ π ∧
      ((q ≫ hoPullback.path F G) ≫ (ihom Δ[1]).map π) ≫ pathSpace.ev _ 1 =
        (q ≫ hoPullback.snd F G) ≫ G ≫ π := by
  constructor
  · rw [Category.assoc, pathSpace.map_ev, Category.assoc, Category.assoc,
      hoPullback.condition₀_assoc]
  · rw [Category.assoc, pathSpace.map_ev, Category.assoc, Category.assoc,
      hoPullback.condition₁_assoc]

end Paths

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} (x y : X.Obj)
  (k : (Fin n → SimplexCategory)ᵒᵖ)

/-! ### The comparison with the homotopy fibre product -/

/-- The arrow underlying a point of `homotopyHom x y`. -/
noncomputable def homotopyHomArrow : homotopyHom x y ⟶ X.curry _⦋1⦌ where
  app k :=
    { app := fun l => ↾fun s => (((sliceIso X).hom.app (op ⦋1⦌)).app k).app l s.simplex
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun s =>
        NatTrans.naturality_apply (((sliceIso X).hom.app (op ⦋1⦌)).app k) θ s.simplex }
  naturality k k' g := by
    apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact ConcreteCategory.congr_hom (congr_app (((sliceIso X).hom.app (op ⦋1⦌)).naturality g) l)
      s.simplex

/-- The path in the space of objects from `x` (for `i = 0`) or `y` (for `i = 1`) to an end of the
arrow. -/
noncomputable def homotopyHomPath (i : Fin 2) :
    (homotopyHom x y).obj k ⟶ pathSpace ((X.curry _⦋0⦌).obj k) where
  app l := ↾fun s => SSet.yonedaEquiv (MonoidalClosed.curry ((β_ _ _).hom ≫ s.path i ≫
    ((sliceIso X).hom.app (op ⦋0⦌)).app k))
  naturality l l' θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv_naturality (X := pathSpace _) θ.unop _).symm
    refine congrArg SSet.yonedaEquiv ?_
    rw [← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    refine Eq.trans ?_ (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

/-- The paths start at the images of the two objects. -/
theorem homotopyHomPath_ev_zero (i : Fin 2) :
    homotopyHomPath x y k i ≫ pathSpace.ev _ 0 =
      SSet.const (![objectSimplex x k.unop, objectSimplex y k.unop] i) ≫
        ((sliceIso X).hom.app (op ⦋0⦌)).app k := by
  apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine ev_zero_yonedaEquiv_curry (l := l.unop) (s.path i)
    (((sliceIso X).hom.app (op ⦋0⦌)).app k) ((s.path_zero i).trans ?_)
  exact ((Equiv.symm_apply_eq _).2 rfl).symm

/-- The paths end at the two ends of the arrow. -/
theorem homotopyHomPath_ev_one (i : Fin 2) :
    homotopyHomPath x y k i ≫ pathSpace.ev _ 1 = (homotopyHomArrow x y).app k ≫
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k := by
  apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine (ev_one_yonedaEquiv_curry (l := l.unop) (s.path i)
    (((sliceIso X).hom.app (op ⦋0⦌)).app k) (s.path_one i)).trans ?_
  exact ConcreteCategory.congr_hom (congr_app (congr_app
    ((sliceIso X).hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) k) l) s.simplex

variable {k} in
/-- The paths are natural in the multi-index. -/
theorem map_comp_homotopyHomPath {k' : (Fin n → SimplexCategory)ᵒᵖ} (g : k ⟶ k') (i : Fin 2) :
    (homotopyHom x y).map g ≫ homotopyHomPath x y k' i =
      homotopyHomPath x y k i ≫ (ihom Δ[1]).map ((X.curry _⦋0⦌).map g) := by
  apply SSet.hom_ext; intro l; refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp (n := l.unop)
    (MonoidalClosed.curry ((β_ _ _).hom ≫ s.path i ≫ ((sliceIso X).hom.app (op ⦋0⦌)).app k))
    ((ihom Δ[1]).map ((X.curry _⦋0⦌).map g)))
  refine congrArg SSet.yonedaEquiv ?_
  rw [← MonoidalClosed.curry_natural_right]
  refine congrArg MonoidalClosed.curry ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (s.path i ≫ ·) (((sliceIso X).hom.app (op ⦋0⦌)).naturality g)

/-- The images of two objects at a multi-index. -/
noncomputable abbrev objectsAt :
    (Δ[0] : SSet.{0}) ⟶ (X.curry _⦋0⦌).obj k ⊗ (X.curry _⦋0⦌).obj k :=
  lift ((X.objPoint x).app k) ((X.objPoint y).app k)

variable (X) in
/-- Source and target of the arrows at a multi-index. -/
noncomputable abbrev endsAt :
    (X.curry _⦋1⦌).obj k ⟶ (X.curry _⦋0⦌).obj k ⊗ (X.curry _⦋0⦌).obj k :=
  lift ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
    ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)

/-- The pair of paths starts at the pair of objects. -/
theorem pair_homotopyHomPath_ev_zero :
    SSet.stdSimplex.isTerminalObj₀.from ((homotopyHom x y).obj k) ≫ objectsAt x y k =
      pathSpace.pair (homotopyHomPath x y k 0) (homotopyHomPath x y k 1) ≫ pathSpace.ev _ 0 := by
  rw [pathSpace.pair_ev, homotopyHomPath_ev_zero, homotopyHomPath_ev_zero, comp_lift]
  refine congrArg₂ lift ?_ ?_
  · refine (congrArg (_ ≫ ·) (const_objectSimplex_comp_sliceIso x k.unop).symm).trans ?_
    rw [← Category.assoc, SSet.comp_const]
    rfl
  · refine (congrArg (_ ≫ ·) (const_objectSimplex_comp_sliceIso y k.unop).symm).trans ?_
    rw [← Category.assoc, SSet.comp_const]
    rfl

/-- The pair of paths ends at source and target of the arrow. -/
theorem pair_homotopyHomPath_ev_one :
    (homotopyHomArrow x y).app k ≫ endsAt X k =
      pathSpace.pair (homotopyHomPath x y k 0) (homotopyHomPath x y k 1) ≫ pathSpace.ev _ 1 := by
  rw [pathSpace.pair_ev, homotopyHomPath_ev_one, homotopyHomPath_ev_one, comp_lift]

/-- The homotopy fibre product with paths from the two objects to the ends of the arrows. -/
noncomputable abbrev reversedMappingSpace : NUpleSimplicialSpace.{0} n :=
  hoPullbackFunctor (lift (X.objPoint x) (X.objPoint y))
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))

/-- A point of `homotopyHom x y`, as a point of the homotopy fibre product. -/
noncomputable def homotopyHomTo : homotopyHom x y ⟶ reversedMappingSpace x y where
  app k := hoPullback.mk _ _ _ (pair_homotopyHomPath_ev_zero x y k)
    (pair_homotopyHomPath_ev_one x y k)
  naturality k k' g := by
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.mk_map _ _ _
      (pair_homotopyHomPath_ev_zero x y k) (pair_homotopyHomPath_ev_one x y k) _ _ _
      ((lift (X.objPoint x) (X.objPoint y)).naturality g).symm
      ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality g).symm).symm)
    refine hoPullback.mk_congr _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((homotopyHomArrow x y).naturality g) ?_
    refine (pathSpace.comp_pair _ _ _).trans (Eq.trans ?_ (pair_comp_ihom_map _ _ _ _).symm)
    exact congrArg₂ pathSpace.pair (map_comp_homotopyHomPath x y g 0)
      (map_comp_homotopyHomPath x y g 1)

/-- The comparison keeps the arrow. -/
theorem homotopyHomTo_app_snd :
    (homotopyHomTo x y).app k ≫ hoPullback.snd (objectsAt x y k) (endsAt X k) =
      (homotopyHomArrow x y).app k :=
  hoPullback.mk_snd _ _ _ (pair_homotopyHomPath_ev_zero x y k) (pair_homotopyHomPath_ev_one x y k)

/-- The comparison keeps the paths. -/
theorem homotopyHomTo_app_path :
    (homotopyHomTo x y).app k ≫ hoPullback.path (objectsAt x y k) (endsAt X k) =
      pathSpace.pair (homotopyHomPath x y k 0) (homotopyHomPath x y k 1) :=
  hoPullback.mk_path _ _ _ (pair_homotopyHomPath_ev_zero x y k) (pair_homotopyHomPath_ev_one x y k)

/-! ### The comparison is an isomorphism -/

/-- The comparison is injective on simplices. -/
theorem homotopyHomTo_app_app_injective (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((homotopyHomTo x y).app k).app l) := by
  intro s t h
  have hs : ((homotopyHomArrow x y).app k).app l s = ((homotopyHomArrow x y).app k).app l t := by
    rw [← app_app_eq (homotopyHomTo_app_snd x y k), ← app_app_eq (homotopyHomTo_app_snd x y k), h]
  have hp : ∀ i, (homotopyHomPath x y k i).app l s = (homotopyHomPath x y k i).app l t := by
    have e : (pathSpace.pair (homotopyHomPath x y k 0) (homotopyHomPath x y k 1)).app l s =
        (pathSpace.pair (homotopyHomPath x y k 0) (homotopyHomPath x y k 1)).app l t := by
      rw [← app_app_eq (homotopyHomTo_app_path x y k), ← app_app_eq (homotopyHomTo_app_path x y k),
        h]
    have h' := pair_comp_ihom_map_fst (homotopyHomPath x y k 0) (homotopyHomPath x y k 1)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [← app_app_eq h'.1, ← app_app_eq h'.1, e]
    · rw [← app_app_eq h'.2, ← app_app_eq h'.2, e]
  refine Canon.SimplicialSpace.VertexFibreSimplex.ext ?_ (funext fun i => ?_)
  · exact ((((sliceIso X).app (op ⦋1⦌)).app k).app l).toEquiv.injective hs
  · have h₁ := MonoidalClosed.curry_injective ((SSet.yonedaEquiv (n := l.unop)).injective (hp i))
    exact (cancel_mono (((sliceIso X).hom.app (op ⦋0⦌)).app k)).1 ((cancel_epi (β_ _ _).hom).1 h₁)

/-- A family of paths of objects, carried back to the slice of the space. -/
private noncomputable def pathBack {l : SimplexCategory}
    (r : SSet.stdSimplex.obj l ⟶ pathSpace ((X.curry _⦋0⦌).obj k)) :
    SSet.stdSimplex.obj l ⊗ Δ[1] ⟶ ((Canon.MultiSimplicialSpace.slice X).obj (op ⦋0⦌)).obj k :=
  (β_ _ _).inv ≫ MonoidalClosed.uncurry r ≫ ((sliceIso X).inv.app (op ⦋0⦌)).app k

/-- Carrying a family of paths back to the slice does not lose it. -/
private theorem curry_pathBack {l : SimplexCategory}
    (r : SSet.stdSimplex.obj l ⟶ pathSpace ((X.curry _⦋0⦌).obj k)) :
    MonoidalClosed.curry ((β_ _ _).hom ≫ pathBack k r ≫
      ((sliceIso X).hom.app (op ⦋0⦌)).app k) = r := by
  have e : ((sliceIso X).inv.app (op ⦋0⦌)).app k ≫ ((sliceIso X).hom.app (op ⦋0⦌)).app k =
      𝟙 _ := congr_app (congr_app (sliceIso X).inv_hom_id (op ⦋0⦌)) k
  rw [pathBack, Category.assoc, Category.assoc, e, Category.comp_id, Iso.hom_inv_id_assoc,
    MonoidalClosed.curry_uncurry]

/-- The start of a path that starts at the image of an object. -/
private theorem ι₀_pathBack_of_eq {l : SimplexCategory} (z : X.Obj)
    (r : SSet.stdSimplex.obj l ⟶ pathSpace ((X.curry _⦋0⦌).obj k))
    (c : SSet.stdSimplex.obj l ⟶ Δ[0]) (h : r ≫ pathSpace.ev _ 0 = c ≫ (X.objPoint z).app k) :
    SSet.ι₀ ≫ pathBack k r = SSet.const (objectSimplex z k.unop) := by
  rw [pathBack, ← (pathSpace_incl_braiding _).1, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← pathSpace.comp_ev, h, Category.assoc]
  have e : (X.objPoint z).app k ≫ ((sliceIso X).inv.app (op ⦋0⦌)).app k =
      SSet.const (objectSimplex z k.unop) := by
    refine (congrArg (· ≫ _) (const_objectSimplex_comp_sliceIso z k.unop).symm).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _))
    exact congr_app (congr_app (sliceIso X).hom_inv_id (op ⦋0⦌)) k
  exact (congrArg (c ≫ ·) e).trans (SSet.comp_const _ _)

/-- The end of a path that ends at an end of an arrow. -/
private theorem ι₁_pathBack_of_eq {l : SimplexCategory} (i : Fin 2)
    (r : SSet.stdSimplex.obj l ⟶ pathSpace ((X.curry _⦋0⦌).obj k))
    (c : SSet.stdSimplex.obj l ⟶ (X.curry _⦋1⦌).obj k)
    (h : r ≫ pathSpace.ev _ 1 =
      c ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k) :
    SSet.ι₁ ≫ pathBack k r = (c ≫ ((sliceIso X).inv.app (op ⦋1⦌)).app k) ≫
      ((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k := by
  rw [pathBack, ← (pathSpace_incl_braiding _).2, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← pathSpace.comp_ev, h, Category.assoc, Category.assoc]
  exact congrArg (c ≫ ·)
    (congr_app ((sliceIso X).inv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) k)

/-- The comparison is surjective on simplices. -/
theorem homotopyHomTo_app_app_surjective (l : SimplexCategoryᵒᵖ) :
    Function.Surjective (((homotopyHomTo x y).app k).app l) := by
  intro p
  let F := objectsAt x y k
  let G := endsAt X k
  let q : SSet.stdSimplex.obj l.unop ⟶ hoPullback F G := (SSet.yonedaEquiv (n := l.unop)).symm p
  have hq : ∀ {T : SSet.{0}} (φ : hoPullback F G ⟶ T), SSet.yonedaEquiv (q ≫ φ) = φ.app l p :=
    fun φ => (SSet.yonedaEquiv_comp _ _).trans (congrArg (φ.app l) (Equiv.apply_symm_apply _ _))
  let r : Fin 2 → (SSet.stdSimplex.obj l.unop ⟶ pathSpace ((X.curry _⦋0⦌).obj k)) :=
    ![(q ≫ hoPullback.path F G) ≫ (ihom Δ[1]).map (fst _ _),
      (q ≫ hoPullback.path F G) ≫ (ihom Δ[1]).map (snd _ _)]
  have h₀ : ∀ i, SSet.ι₀ ≫ pathBack k (r i) =
      SSet.const (![objectSimplex x k.unop, objectSimplex y k.unop] i) :=
    Fin.forall_fin_two.2
      ⟨ι₀_pathBack_of_eq k x _ _ ((path_map_ev q _).1.trans (congrArg (_ ≫ ·) (lift_fst _ _))),
        ι₀_pathBack_of_eq k y _ _ ((path_map_ev q _).1.trans (congrArg (_ ≫ ·) (lift_snd _ _)))⟩
  have h₁ : ∀ i, SSet.ι₁ ≫ pathBack k (r i) = ((q ≫ hoPullback.snd F G) ≫
      ((sliceIso X).inv.app (op ⦋1⦌)).app k) ≫
      ((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app k :=
    Fin.forall_fin_two.2
      ⟨ι₁_pathBack_of_eq k 0 _ _ ((path_map_ev q _).2.trans (congrArg (_ ≫ ·) (lift_fst _ _))),
        ι₁_pathBack_of_eq k 1 _ _ ((path_map_ev q _).2.trans (congrArg (_ ≫ ·) (lift_snd _ _)))⟩
  let s : ((homotopyHom x y).obj k).obj l :=
    ⟨SSet.yonedaEquiv ((q ≫ hoPullback.snd F G) ≫ ((sliceIso X).inv.app (op ⦋1⦌)).app k),
      fun i => pathBack k (r i), h₀, fun i => (h₁ i).trans
        ((Equiv.eq_symm_apply _).2 (SSet.yonedaEquiv_comp _ _))⟩
  have hp : ∀ i, (homotopyHomPath x y k i).app l s = SSet.yonedaEquiv (r i) := fun i =>
    congrArg SSet.yonedaEquiv (curry_pathBack k (r i))
  have e : (pathSpace.pair (homotopyHomPath x y k 0) (homotopyHomPath x y k 1)).app l s =
      (hoPullback.path F G).app l p := by
    have h := pair_comp_ihom_map_fst (homotopyHomPath x y k 0) (homotopyHomPath x y k 1)
    refine pathSpace_prod_ext ?_ ?_
    · rw [app_app_eq h.1 l s, hp 0, ← hq, ← SSet.yonedaEquiv_comp]
      rfl
    · rw [app_app_eq h.2 l s, hp 1, ← hq, ← SSet.yonedaEquiv_comp]
      rfl
  refine ⟨s, hoPullback_simplex_ext F G (point_obj_ext _ _) ?_ ?_⟩
  · refine (app_app_eq (homotopyHomTo_app_snd x y k) l s).trans ?_
    refine Eq.trans ?_ (hq (hoPullback.snd F G))
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.comp_id _))
    exact congr_app (congr_app (sliceIso X).inv_hom_id (op ⦋1⦌)) k
  · exact (app_app_eq (homotopyHomTo_app_path x y k) l s).trans e

/-- The arrows with paths from `x` to the source and from `y` to the target form the homotopy
fibre product of `(x, y)` and (source, target). -/
theorem isIso_homotopyHomTo : IsIso (homotopyHomTo x y) := by
  have : ∀ k, IsIso ((homotopyHomTo x y).app k) := fun k => by
    have : ∀ l, IsIso (((homotopyHomTo x y).app k).app l) := fun l =>
      (isIso_iff_bijective _).2
        ⟨homotopyHomTo_app_app_injective x y k l, homotopyHomTo_app_app_surjective x y k l⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-! ### The weak homotopy equivalences -/

/-- The arrows with a path from source and target to a pair of objects `(a, b)` and a path from
`(x, y)` to `(a, b)`. -/
noncomputable abbrev commonMappingSpace : NUpleSimplicialSpace.{0} n :=
  hoPullbackFunctor (lift (X.objPoint x) (X.objPoint y))
    (pathEnd (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))

/-- The arrow underlying a point of the common target. -/
noncomputable def commonArrow : commonMappingSpace x y ⟶ X.curry _⦋1⦌ :=
  hoPullbackFunctor.snd _ _ ≫ hoPullbackFunctor.fst _ _

/-- The mapping space maps to the common target: the second path is constant. -/
noncomputable def mappingSpaceToCommon : X.mappingSpace x y ⟶ commonMappingSpace x y :=
  withEnd _ _

/-- The arrows with paths from the objects map to the common target: the first path is constant. -/
noncomputable def homotopyHomToCommon : homotopyHom x y ⟶ commonMappingSpace x y :=
  homotopyHomTo x y ≫ reversedWithEnd _ _

/-- The map from the mapping space does not change the arrow. -/
theorem mappingSpaceToCommon_comp :
    mappingSpaceToCommon x y ≫ commonArrow x y = hoPullbackFunctor.fst _ _ :=
  (withEnd_comp _ _).2

/-- The map from the arrows with paths from the objects does not change the arrow. -/
theorem homotopyHomToCommon_comp :
    homotopyHomToCommon x y ≫ commonArrow x y = homotopyHomArrow x y := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (reversedWithEnd_comp _ _).2).trans ?_)
  exact NatTrans.ext (funext fun k => homotopyHomTo_app_snd x y k)

section KanLevels

variable [∀ k, SSet.KanComplex (X.obj k)]

/-- If the levels of `X` are Kan complexes, the map from the mapping space is a weak homotopy
equivalence at every multi-index. -/
theorem isWeakEquivalence_mappingSpaceToCommon :
    IsWeakEquivalence ((mappingSpaceToCommon x y).app k) := by
  have : ∀ a k, SSet.KanComplex ((X.curry.obj a).obj k) := fun a k =>
    inferInstanceAs (SSet.KanComplex (X.obj _))
  have : ∀ k, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) := fun k =>
    kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  exact isWeakEquivalence_withEnd _ _ k

/-- If the levels of `X` are Kan complexes, the map from the arrows with paths from the objects is
a weak homotopy equivalence at every multi-index. -/
theorem isWeakEquivalence_homotopyHomToCommon :
    IsWeakEquivalence ((homotopyHomToCommon x y).app k) := by
  have : ∀ a k, SSet.KanComplex ((X.curry.obj a).obj k) := fun a k =>
    inferInstanceAs (SSet.KanComplex (X.obj _))
  have : ∀ k, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) := fun k =>
    kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  have : ∀ k, SSet.KanComplex
      (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{0})).obj k) := fun _ =>
    kanComplex_stdSimplex_zero
  have := isIso_homotopyHomTo x y
  exact (isWeakEquivalence_of_isIso ((homotopyHomTo x y).app k)).comp
    (isWeakEquivalence_reversedWithEnd _ _ k)

end KanLevels

end Published2.Links.HigherCat
