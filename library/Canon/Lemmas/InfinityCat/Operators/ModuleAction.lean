import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.CategoryTheory.Monoidal.IdempotentObject
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.Operators.Monoidal
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The action on a module over a commutative algebra in the homotopy category

A commutative algebra object `A` of a symmetric monoidal infinity-category `C` has a unit
`1 ⟶ A` in the symmetric monoidal homotopy category. A module `M` over `A` is a functor on the
semi-inert maps out of `{*, 1}`; its value at the inclusion of `{*, 1}` in `{*, 1, 2}` is the pair
of `M` and `A`, and folding gives an action `M ⊗ A ⟶ M` that restricts to the right unitor along
the unit. So `M` is a retract of `A ⊗ M`, and if the unit makes `A` idempotent, `M` is local.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.10.

## Main results

* `InfinityCat.Operators.exists_action`: the unit law, in a category of operators.
* `InfinityCat.Operators.exists_action_moduleColour`: it holds for a module.
* `InfinityCat.Operators.nonempty_retract_moduleColour`: a module is a retract of its tensor
  product with the algebra.
* `InfinityCat.Operators.isIso_whiskerRight_moduleColour`: a module over an idempotent algebra is
  local.
-/

universe w u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Operators

section Abstract

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

/-- An operation out of an object over `{*}` selects nothing. -/
theorem selection_eq_noPoint_of_obj {z : E} {x : Colour P} (hz : P.obj z = FinPtd.of 0)
    (e : z ⟶ x.1) : selection e = noPoint (P.obj z) := by
  funext k
  exact (Fin.cast (congrArg FinPtd.card hz) k).elim0

/-- The map from the unit object that is given by an operation out of an object over `{*}`. -/
noncomputable def unitHom {z : E} {a : Colour P} (hz : P.obj z = FinPtd.of 0) (e : z ⟶ a.1) :
    unitColour hP ⟶ a :=
  desc (isUniversalArrow_unitOp hP z) e
    ((selection_unitOp hP z).trans (selection_eq_noPoint_of_obj hz e).symm)

/-- An operation to `a` that selects nothing is the unit operation followed by the map from the
unit object. -/
theorem unitOp_unitHom {z m : E} {a : Colour P} (hz : P.obj z = FinPtd.of 0) (e : z ⟶ a.1)
    (k : m ⟶ z) : unitOp hP m ≫ (unitHom hP hz e).1 = k ≫ e := by
  rw [← comp_unitOp hP k, Category.assoc]
  exact congrArg (k ≫ ·) fac_desc

/-- Suppose given universal operations from `X` to `m` and `a` with disjoint selections, an
operation `μ : X ⟶ m` that selects both, and a morphism `u : m ⟶ X` whose components are the
identity and the composite with an operation `e : z ⟶ a` without inputs, and with `u ≫ μ` the
identity. Then `μ` is an action `m ⊗ a ⟶ m` that restricts along `e` to the right unitor. -/
theorem exists_action {a m : Colour P} {z X : E} (hz : P.obj z = FinPtd.of 0) (e : z ⟶ a.1)
    {π₀ : X ⟶ m.1} {π₁ : X ⟶ a.1} (h₀ : IsUniversalArrow P π₀) (h₁ : IsUniversalArrow P π₁)
    (H : Disjoint (selection π₀) (selection π₁)) {μ : X ⟶ m.1}
    (hsel : selection μ = union (selection π₀) (selection π₁))
    {u : m.1 ⟶ X} {k : m.1 ⟶ z} (hu₀ : u ≫ π₀ = 𝟙 m.1) (hu₁ : u ≫ π₁ = k ≫ e)
    (hμ : u ≫ μ = 𝟙 m.1) :
    ∃ act : tensorColour hP m a ⟶ m,
      tensorMap hP (𝟙 m) (unitHom hP hz e) ≫ act = (unitRight hP m).hom := by
  refine ⟨desc (isUniversalArrow_combine hP H h₀ h₁) μ ((selection_combine hP _ _ H).trans
    hsel.symm), colourHom_ext (isUniversalArrow_combine_unitRight hP m) ?_⟩
  have hη := unitOp_unitHom hP hz e k
  change combine hP (𝟙 m.1) (unitOp hP m.1) _ ≫ (tensorMap hP (𝟙 m) (unitHom hP hz e)).1 ≫
    (desc (isUniversalArrow_combine hP H h₀ h₁) μ _).1 = combine hP (𝟙 m.1) (unitOp hP m.1) _ ≫
      (unitRight hP m).hom.1
  rw [combine_id_unitRight, combine_tensorMap_assoc,
    combine_congr hP (((congrArg (𝟙 m.1 ≫ ·) (colourHom_id_val m)).trans
      (Category.comp_id _)).trans hu₀.symm) (hη.trans hu₁.symm),
    ← comp_combine hP u π₀ π₁ H, Category.assoc, fac_desc, hμ]

/-- The unit law, in the monoidal category of objects over `{*, 1}`. -/
theorem exists_colours_action {a m : Colours hP} {z X : E} (hz : P.obj z = FinPtd.of 0)
    (e : z ⟶ a.1) {η : 𝟙_ (Colours hP) ⟶ a} (hη : η = unitHom hP hz e)
    {π₀ : X ⟶ m.1} {π₁ : X ⟶ a.1} (h₀ : IsUniversalArrow P π₀) (h₁ : IsUniversalArrow P π₁)
    (H : Disjoint (selection π₀) (selection π₁)) {μ : X ⟶ m.1}
    (hsel : selection μ = union (selection π₀) (selection π₁))
    {u : m.1 ⟶ X} {k : m.1 ⟶ z} (hu₀ : u ≫ π₀ = 𝟙 m.1) (hu₁ : u ≫ π₁ = k ≫ e)
    (hμ : u ≫ μ = 𝟙 m.1) :
    ∃ act : m ⊗ a ⟶ m, m ◁ η ≫ act = (ρ_ m).hom := by
  subst hη
  exact exists_action hP hz e h₀ h₁ H hsel hu₀ hu₁ hμ

end Abstract

section Modules

/-- The semi-inert maps out of `{*, 1}` are all maps out of it. -/
def semiInertUnder : Under (FinPtd.of.{u} 1) ⥤ FinPtd.SemiInertArrow.{u} :=
  ObjectProperty.lift _
    { obj := fun g => Arrow.mk g.hom
      map := fun {g g'} h => Arrow.homMk (𝟙 (FinPtd.of.{u} 1)) h.right
        ((Category.id_comp _).trans (Under.w h).symm) }
    fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

variable (C : SymmetricMonoidalInfinityCategory.{u})
  (A : (operadAlgebras (𝟙 NFin.{u}) C.proj : SSet.{u}) _⦋0⦌)
  (M : (underlying (commutativeModulesOver.proj C.proj A) : SSet.{u}) _⦋0⦌)

/-- The pointed set below a module is `{*, 1}`. -/
theorem chain_eq_const : M.1.1.chain = SSet.const (NFin.pt 1) :=
  yonedaEquiv.injective (((vertex_mem_fibre_iff (commutativeModulesOver.proj C.proj A) _ _).1
    M.2).trans (yonedaEquiv_const (NFin.pt 1)).symm)

/-- The algebra below a module over `A` is `A`. -/
theorem algebra_eq_const : M.1.1.algebra = SSet.const A :=
  yonedaEquiv.injective (((vertex_mem_fibre_iff (commutativeModules.toAlgebras C.proj) _ _).1
    M.1.2).trans (yonedaEquiv_const A).symm)

/-- The maps out of `{*, 1}` as a part of the index of a module. -/
noncomputable def modulePairs :
    nerve (Under (FinPtd.of.{u} 1)) ⟶
      (matchedPairs M.1.1.chain semiInertArrows.source : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (nerveMap semiInertUnder)) (by
    rintro Δ _ ⟨s, rfl⟩
    change M.1.1.chain.app _ _ = _
    rw [chain_eq_const C A M]
    rfl)

/-- A module as a functor from the maps out of `{*, 1}` to the homotopy category. -/
noncomputable def moduleFunctor :
    Under (FinPtd.of.{u} 1) ⥤ ((truncation 2).obj C.total).HomotopyCategory :=
  nerveHoFunctor (modulePairs C A M ≫ M.1.1.map)

/-- An algebra as a functor to the homotopy category. -/
noncomputable def algebraFunctor :
    FinPtd.{u} ⥤ ((truncation 2).obj C.total).HomotopyCategory :=
  nerveHoFunctor (algebraSection C.proj A)

/-- The functor of a module lies over pointed finite sets. -/
theorem homotopyIndex_moduleFunctor :
    moduleFunctor C A M ⋙ (homotopyIndex C.proj) = Under.forget _ := by
  have h : (modulePairs C A M ≫ M.1.1.map) ≫ C.proj = nerveMap (Under.forget _) := by
    rw [Category.assoc, M.1.1.map_proj]
    rfl
  refine CategoryTheory.Functor.ext (fun g => ?_) fun g g' f => ?_
  · change nerveEquiv (((modulePairs C A M ≫ M.1.1.map) ≫ C.proj).app (op ⦋0⦌)
      (nerveEquiv.symm g)) = _
    rw [h]
    rfl
  · refine (homotopyIndex_map_edgeClass C _).trans ?_
    suffices e : Arrow.mk (arrowBelow (projNerve C)
        ((nerve.edgeMk f).map (modulePairs C A M ≫ M.1.1.map))) = Arrow.mk f.right from
      ((Arrow.mk_eq_mk_iff _ _).1 e).choose_spec.choose_spec
    apply ComposableArrows.arrowEquiv.symm.injective
    refine (mk₁_arrowBelow _ _).trans ?_
    change ((modulePairs C A M ≫ M.1.1.map) ≫ C.proj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = _
    rw [h]
    exact ComposableArrows.arrowEquiv.injective rfl

/-- The underlying object of an algebra, in the homotopy category. -/
noncomputable def algebraColour : Colours (isOperatorCategory_homotopyIndex C) :=
  ⟨(algebraFunctor C A).obj (FinPtd.of 1), (congrArg nerveEquiv
    (ConcreteCategory.congr_hom (congr_app (isOperadMap_algebraSection C.proj A).1 (op ⦋0⦌))
      (nerveEquiv.symm (FinPtd.of 1)))).trans (nerveEquiv.apply_symm_apply _)⟩

/-- The unit of an algebra, in the homotopy category. -/
noncomputable def algebraUnitHom :
    𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ algebraColour C A :=
  unitHom _ (z := (algebraFunctor C A).obj (FinPtd.of 0))
    ((congrArg nerveEquiv
      (ConcreteCategory.congr_hom (congr_app (isOperadMap_algebraSection C.proj A).1 (op ⦋0⦌))
        (nerveEquiv.symm (FinPtd.of 0)))).trans (nerveEquiv.apply_symm_apply _))
    ((algebraFunctor C A).map (FinPtd.fold.{u} 0))

/-- The underlying object of a module, in the homotopy category. -/
noncomputable def moduleColour : Colours (isOperatorCategory_homotopyIndex C) :=
  ⟨(moduleFunctor C A M).obj (Under.mk (𝟙 (FinPtd.of 1))),
    Functor.congr_obj (homotopyIndex_moduleFunctor C A M) _⟩

/-- The underlying object of a module is the object that forgetting the action gives. -/
theorem moduleColour_eq_forget :
    (moduleColour C A M).1 = Truncated.HomotopyCategory.mk
      ((commutativeModules.forget C.proj).app _ M.1.1) := by
  refine congrArg Truncated.HomotopyCategory.mk (congrArg (M.1.1.map.app _) (Subtype.ext
    (Prod.ext ?_ ?_)))
  · exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  · refine Eq.trans ?_ (congrArg (semiInertArrows.diagonal.app _)
      (congrArg yonedaEquiv (chain_eq_const C A M))).symm
    refine ComposableArrows.ext₀ ?_
    rfl

/-- On morphisms between null maps the functor of a module is that of its algebra. -/
theorem arrowMk_map_of_isNull {g g' : Under (FinPtd.of.{u} 1)} (f : g ⟶ g')
    (hg : FinPtd.IsNull g.hom) (hg' : FinPtd.IsNull g'.hom) :
    Arrow.mk ((moduleFunctor C A M).map f) = Arrow.mk ((algebraFunctor C A).map f.right) := by
  let e := (nerve.edgeMk f).map (modulePairs C A M ≫ M.1.1.map)
  let e' := (nerve.edgeMk f.right).map (algebraSection C.proj A)
  have key : e.edge = e'.edge := by
    refine (M.1.1.map_null _ _ ?_).trans ?_
    · intro i
      fin_cases i
      exacts [hg, hg']
    · rw [algebra_eq_const C A M]
      refine Eq.trans rfl (congrArg ((algebraSection C.proj A).app _) ?_)
      exact ComposableArrows.arrowEquiv.injective rfl
  have : ∀ {x y x' y' : C.total _⦋0⦌} (a : Edge x y) (b : Edge x' y'), a.edge = b.edge →
      Arrow.mk (edgeClass C a) = Arrow.mk (edgeClass C b) := by
    intro x y x' y' a b hab
    obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ hab).trans b.src_eq)
    obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg _ hab).trans b.tgt_eq)
    rw [Edge.ext hab]
  exact this e e' key

/-- Morphisms over inert maps go to universal arrows. -/
theorem isUniversalArrow_map {g g' : Under (FinPtd.of.{u} 1)} (f : g ⟶ g')
    (hf : FinPtd.IsInert f.right) :
    IsUniversalArrow (homotopyIndex C.proj) ((moduleFunctor C A M).map f) :=
  isUniversalArrow_edgeClass C (M.1.1.map_inert (stdSimplex.obj₀Equiv.symm 0)
    ((modulePairs C A M).app _ (nerve.edgeMk f).edge)
    (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) hf)

/-- The selection of the image of a map is the map. -/
theorem selection_map {g g' : Under (FinPtd.of.{u} 1)} (f : g ⟶ g')
    {x : Colour (homotopyIndex C.proj)} (hx : (moduleFunctor C A M).obj g' = x.1)
    (h : g'.right = FinPtd.of 1) :
    selection ((moduleFunctor C A M).map f ≫ eqToHom hx) =
      eqToHom (Functor.congr_obj (homotopyIndex_moduleFunctor C A M) g) ≫ f.right ≫ eqToHom h := by
  have e := Functor.congr_hom (homotopyIndex_moduleFunctor C A M) f
  rw [Functor.comp_map] at e
  simp [selection, eqToHom_map, e]
  congr 2
  exact eqToHom_trans _ _

/-- At a null map the functor of a module has the value of its algebra. -/
theorem obj_eq_of_isNull {g : Under (FinPtd.of.{u} 1)} (hg : FinPtd.IsNull g.hom) :
    (moduleFunctor C A M).obj g = (algebraFunctor C A).obj g.right :=
  congrArg Arrow.leftFunc.obj (arrowMk_map_of_isNull C A M (𝟙 g) hg hg)

/-- On morphisms between null maps the functor of a module is that of its algebra, up to the
identification of the values. -/
theorem map_eq_of_isNull {g g' : Under (FinPtd.of.{u} 1)} (f : g ⟶ g')
    (hg : FinPtd.IsNull g.hom) (hg' : FinPtd.IsNull g'.hom) :
    (moduleFunctor C A M).map f ≫ eqToHom (obj_eq_of_isNull C A M hg') =
      eqToHom (obj_eq_of_isNull C A M hg) ≫ (algebraFunctor C A).map f.right := by
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrowMk_map_of_isNull C A M f hg hg')
  rw [h, Category.assoc, Category.assoc]
  congr 1
  exact (congrArg _ (eqToHom_trans _ _)).trans (Category.comp_id _)

/-- An endomorphism of `{*, 1}` is determined by its value at the point. -/
theorem finOne_hom_ext {f f' : FinPtd.of.{u} 1 ⟶ FinPtd.of 1}
    (h : f (0 : Fin 1) = f' (0 : Fin 1)) : f = f' :=
  funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h

/-- The maps `ρ^i` are inert. -/
theorem isInert_rho {n : ℕ} (j : Fin n) : FinPtd.IsInert (FinPtd.rho.{u} n j) := fun l =>
  ⟨j, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ l)), fun y hy => by
    change (if y = j then some (0 : Fin 1) else none) = some l at hy
    split at hy
    · assumption
    · cases hy⟩

/-- The inclusion of `{*, 1}` in `{*, 1, 2}` as a map out of `{*, 1}`. -/
abbrev inclUnder : Under (FinPtd.of.{u} 1) :=
  Under.mk (Y := FinPtd.of.{u} 2) fun _ => some (0 : Fin 2)

/-- The action of `A` on a module restricts to the right unitor along the unit of `A`. -/
theorem exists_action_moduleColour :
    ∃ act : moduleColour C A M ⊗ algebraColour C A ⟶ moduleColour C A M,
      moduleColour C A M ◁ algebraUnitHom C A ≫ act = (ρ_ (moduleColour C A M)).hom := by
  let one : Under (FinPtd.of.{u} 1) := Under.mk (𝟙 (FinPtd.of 1))
  let n₀ : Under (FinPtd.of.{u} 1) := Under.mk (toBase.{u} : FinPtd.of.{u} 1 ⟶ FinPtd.of 0)
  let n₁ : Under (FinPtd.of.{u} 1) := Under.mk (noPoint (FinPtd.of.{u} 1))
  let p₀ : inclUnder ⟶ one := Under.homMk (FinPtd.rho.{u} 2 0) (finOne_hom_ext.{u} rfl)
  let p₁ : inclUnder ⟶ n₁ := Under.homMk (FinPtd.rho.{u} 2 1) (finOne_hom_ext.{u} rfl)
  let μ : inclUnder ⟶ one := Under.homMk (FinPtd.fold.{u} 2) (finOne_hom_ext.{u} rfl)
  let u : one ⟶ inclUnder := Under.homMk inclUnder.hom (Category.id_comp _)
  let k : one ⟶ n₀ := Under.homMk toBase.{u} (Category.id_comp _)
  let e : n₀ ⟶ n₁ := Under.homMk (FinPtd.fold.{u} 0) (finOne_hom_ext.{u} rfl)
  have h₀ : FinPtd.IsNull n₀.hom := fun _ => rfl
  have h₁ : FinPtd.IsNull n₁.hom := fun _ => rfl
  have hobj : (moduleFunctor C A M).obj n₁ = (algebraColour C A).1 := obj_eq_of_isNull C A M h₁
  have he : (moduleFunctor C A M).map e ≫ eqToHom hobj =
      eqToHom (obj_eq_of_isNull C A M h₀) ≫ (algebraFunctor C A).map (FinPtd.fold.{u} 0) :=
    map_eq_of_isNull C A M e h₀ h₁
  have hsel := fun {g : Under (FinPtd.of.{u} 1)} (f : inclUnder ⟶ g)
    (x : Colour (homotopyIndex C.proj)) (hx : (moduleFunctor C A M).obj g = x.1) (h : g.right = FinPtd.of 1) =>
      selection_map C A M f hx h
  have sel₀ : selection (x := moduleColour C A M) ((moduleFunctor C A M).map p₀) =
      eqToHom (Functor.congr_obj (homotopyIndex_moduleFunctor C A M) inclUnder) ≫
        FinPtd.rho.{u} 2 0 :=
    (congrArg selection (Category.comp_id _).symm).trans
      ((hsel p₀ (moduleColour C A M) rfl rfl).trans
        (congrArg (eqToHom _ ≫ ·) (Category.comp_id _)))
  have sel₁ : selection (x := algebraColour C A)
      ((moduleFunctor C A M).map p₁ ≫ eqToHom hobj) =
      eqToHom (Functor.congr_obj (homotopyIndex_moduleFunctor C A M) inclUnder) ≫
        FinPtd.rho.{u} 2 1 :=
    (hsel p₁ (algebraColour C A) hobj rfl).trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
  have selμ : selection (x := moduleColour C A M) ((moduleFunctor C A M).map μ) =
      eqToHom (Functor.congr_obj (homotopyIndex_moduleFunctor C A M) inclUnder) ≫
        FinPtd.fold.{u} 2 :=
    (congrArg selection (Category.comp_id _).symm).trans
      ((hsel μ (moduleColour C A M) rfl rfl).trans
        (congrArg (eqToHom _ ≫ ·) (Category.comp_id _)))
  have hu : ∀ {f : inclUnder ⟶ one}, u ≫ f = 𝟙 one →
      (moduleFunctor C A M).map u ≫ (moduleFunctor C A M).map f = 𝟙 _ := fun h =>
    ((moduleFunctor C A M).map_comp _ _).symm.trans
      ((congrArg (moduleFunctor C A M).map h).trans ((moduleFunctor C A M).map_id one))
  refine exists_colours_action (isOperatorCategory_homotopyIndex C)
    (a := algebraColour C A) (m := moduleColour C A M)
    (z := (algebraFunctor C A).obj (FinPtd.of 0)) _
    ((algebraFunctor C A).map (FinPtd.fold.{u} 0)) (η := algebraUnitHom C A) rfl
    (π₀ := (moduleFunctor C A M).map p₀)
    (π₁ := (moduleFunctor C A M).map p₁ ≫ eqToHom hobj)
    (isUniversalArrow_map C A M p₀ (isInert_rho 0))
    ((isUniversalArrow_map C A M p₁ (isInert_rho 1)).comp (isUniversalArrow_of_isIso _))
    ?_ (μ := (moduleFunctor C A M).map μ) ?_ (u := (moduleFunctor C A M).map u)
    (k := (moduleFunctor C A M).map k ≫ eqToHom (obj_eq_of_isNull C A M h₀))
    (hu (Under.UnderMorphism.ext (finOne_hom_ext.{u} rfl))) ?_
    (hu (Under.UnderMorphism.ext (finOne_hom_ext.{u} rfl)))
  · rw [sel₀, sel₁]
    exact (disjoint_rho (by decide)).comp _
  · rw [sel₀, sel₁, selμ]
    exact (congrArg (eqToHom _ ≫ ·) fold_two).trans (comp_union _ _ _)
  · have hu₁ : u ≫ p₁ = k ≫ e := Under.UnderMorphism.ext (finOne_hom_ext.{u} rfl)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ eqToHom hobj) (((moduleFunctor C A M).map_comp u p₁).symm.trans
      ((congrArg (moduleFunctor C A M).map hu₁).trans
        ((moduleFunctor C A M).map_comp k e)))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg ((moduleFunctor C A M).map k ≫ ·) he).trans
      (Category.assoc _ _ _).symm)

/-- A module is a retract of its tensor product with the algebra. -/
theorem nonempty_retract_moduleColour :
    Nonempty (Retract (moduleColour C A M) (algebraColour C A ⊗ moduleColour C A M)) := by
  obtain ⟨act, h⟩ := exists_action_moduleColour C A M
  refine ⟨⟨(λ_ _).inv ≫ algebraUnitHom C A ▷ moduleColour C A M, (β_ _ _).hom ≫ act, ?_⟩⟩
  rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc, h, braiding_rightUnitor,
    Iso.inv_hom_id]

/-- A module over an idempotent algebra is local: the unit of the algebra becomes invertible
after tensoring with it. -/
theorem isIso_whiskerRight_moduleColour (hA : IsIdempotentObject (algebraUnitHom C A)) :
    IsIso (algebraUnitHom C A ▷ moduleColour C A M) :=
  (isIso_whiskerRight_iff_exists_retract hA _).2
    ⟨moduleColour C A M, nonempty_retract_moduleColour C A M⟩

end Modules

end Operators

end InfinityCat
