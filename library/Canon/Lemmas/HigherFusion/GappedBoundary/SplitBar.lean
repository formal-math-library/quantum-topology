import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherFusion.GappedBoundary.BarNonzero
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar.Cell

/-!
# A delooping with a zero part

Two components of 2-morphisms: the threefold bar construction of a commutative monoid `A`, and a
part on which all cells of top dimension are identities.  In it the 2-morphism of the first part
is nonzero when `A` is nontrivial and the one of the second part is zero, so being nonzero
depends on the cell.

## Main definitions and results

* `HigherFusion.SplitBar.split A`: the space.
* `HigherFusion.SplitBar.not_isNonzeroTwoMorphism`,
  `HigherFusion.SplitBar.not_isNonzeroThreeMorphism`,
  `HigherFusion.SplitBar.exists_isNonzeroTwoMorphism`.
-/

namespace HigherFusion.SplitBar

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation

noncomputable section

variable (A : Type) [AddCommMonoid A]

/-- A multi-simplex of the bar construction with a bit, zero when the bit is false. -/
def splitSet : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj m := {x : Bool × (barSet 3 A).obj m // x.1 = false → x.2 = barSet.zero A m.unop}
  map {m m'} θ := TypeCat.ofHom fun x =>
    ⟨(x.1.1, (barSet 3 A).map θ x.1.2), fun h =>
      (congrArg ((barSet 3 A).map θ) (x.2 h)).trans (Subtype.ext rfl)⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg (fun φ : (barSet 3 A).obj m ⟶ (barSet 3 A).obj m => φ x.1.2)
      ((barSet 3 A).map_id m)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    exact congrArg (fun φ => φ x.1.2) ((barSet 3 A).map_comp θ θ')

/-- The bar construction with a zero part. -/
def split : NUpleSimplicialSpace.{0} 3 :=
  splitSet A ⋙ discrete

/-- The bit of the level `(1, 1, •)`. -/
def bit : ((split A).curry _⦋1⦌).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 (discrete.obj Bool) where
  app _ := discrete.map (↾fun x => x.1.1)
  naturality _ _ _ := by
    ext n x
    rfl

/-- The inclusion of the bar construction as the part with true bit. -/
def incl : bar 3 A ⟶ split A where
  app m := discrete.map (↾fun f => ⟨(true, f), fun h => Bool.noConfusion h⟩)
  naturality _ _ _ := by
    ext n x
    rfl

variable {A}

variable {X Y : NUpleSimplicialSpace.{0} 3}

/-- The levels of the split space have only constant paths. -/
theorem hasConstantPaths_split (m : (Fin 3 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((split A).obj m) :=
  hasConstantPaths_discrete _

/-- Equivalent cells of the top level of the split space are equal. -/
theorem eq_of_isEquivalentObj
    {u v : ((((split A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (h : IsEquivalentObj ((((split A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v) : u = v :=
  ((π₀DiscreteEquiv_mk _).symm.trans (congrArg (π₀DiscreteEquiv _) h)).trans
    (π₀DiscreteEquiv_mk _)

/-- A map to a constant discrete space takes at an arrow the value that it takes at its source. -/
theorem objMap_curryMap_homSpaceArrow {S : Type} {W : NUpleSimplicialSpace.{0} 1}
    (ψ : W ⟶ NUpleSimplicialSpace.const 1 (discrete.obj S)) {x y : W.Obj}
    (η : (W.homSpace x y).Obj) :
    objMap ((curryMap ψ).app (op ⦋1⦌)) (objMap (homSpaceArrow W x y) η) = objMap ψ x := by
  have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
    (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
  have key : ∀ w : ((NUpleSimplicialSpace.const 1 (discrete.obj S)).homSpace
      (objMap ψ x) (objMap ψ y)).Obj, objMap (homSpaceArrow _ _ _) w = objMap ψ x := fun w => by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) w) (hZ.hoPullback_condition
      ((lift ((NUpleSimplicialSpace.const 1 (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((NUpleSimplicialSpace.const 1 (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0)))
      ((lift ((NUpleSimplicialSpace.const 1 (discrete.obj S)).objPoint (objMap ψ x))
        ((NUpleSimplicialSpace.const 1 (discrete.obj S)).objPoint (objMap ψ y))).app
          (op (zeroIndex 0))))
    exact congrArg Prod.fst h
  exact (congrArg (fun φ => objMap φ η) (homSpaceMap_comp_homSpaceArrow ψ x y)).symm.trans
    (key (objMap (homSpaceMap ψ x y) η))

/-- A map of the 2-morphisms to a constant discrete space takes at the cell under a 3-morphism
the value that it takes at its source. -/
theorem objMap_cell {S : Type}
    (β : (X.curry _⦋1⦌).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 (discrete.obj S))
    {a b : X.Obj} {f g : (oneHom X a b).Obj} {θ θ' : (twoHom X f g).Obj}
    (η : ((twoHom X f g).homSpace θ θ').Obj) :
    objMap ((curryMap β).app (op ⦋1⦌)) (objMap (cell θ θ') η) =
      objMap β (objMap (doubleArrowMap X f g) θ) := by
  refine Eq.trans ?_ (objMap_curryMap_homSpaceArrow (doubleArrowMap X f g ≫ β) η)
  rw [curryMap_comp]
  rfl

/-- A 2-morphism is zero when some map to a constant discrete space separates it from all
parts with more than one cell of top dimension. -/
theorem not_isNonzeroTwoMorphism_of_map {S : Type} (hX : ∀ m, HasConstantPaths (X.obj m))
    (β : (X.curry _⦋1⦌).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 (discrete.obj S))
    (p : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj)
    (huniq : ∀ u v, objMap ((curryMap β).app (op ⦋1⦌)) u = objMap β p →
      objMap ((curryMap β).app (op ⦋1⦌)) v = objMap β p → u = v) :
    ¬ IsNonzeroTwoMorphism X p := by
  rintro ⟨a, b, f, g, θ, hθ, η, hη⟩
  have h := eq_of_isEquivalentObj_const_discrete (isEquivalentObj_objMap β hθ)
  have e := huniq _ _ ((objMap_cell β η).trans h) ((objMap_cell β ((twoHom X f g).idHom θ)).trans h)
  exact hη (injective_cell hX θ θ e ▸ isEquivalentObj_self _ _)

/-- A map to a constant discrete space takes at an arrow the value that it takes at its target. -/
theorem objMap_curryMap_homSpaceArrow_target {S : Type} {W : NUpleSimplicialSpace.{0} 1}
    (ψ : W ⟶ NUpleSimplicialSpace.const 1 (discrete.obj S)) {x y : W.Obj}
    (η : (W.homSpace x y).Obj) :
    objMap ((curryMap ψ).app (op ⦋1⦌)) (objMap (homSpaceArrow W x y) η) = objMap ψ y := by
  have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
    (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
  have key : ∀ w : ((NUpleSimplicialSpace.const 1 (discrete.obj S)).homSpace
      (objMap ψ x) (objMap ψ y)).Obj, objMap (homSpaceArrow _ _ _) w = objMap ψ y := fun w => by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) w) (hZ.hoPullback_condition
      ((lift ((NUpleSimplicialSpace.const 1 (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((NUpleSimplicialSpace.const 1 (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0)))
      ((lift ((NUpleSimplicialSpace.const 1 (discrete.obj S)).objPoint (objMap ψ x))
        ((NUpleSimplicialSpace.const 1 (discrete.obj S)).objPoint (objMap ψ y))).app
          (op (zeroIndex 0))))
    exact congrArg Prod.snd h
  exact (congrArg (fun φ => objMap φ η) (homSpaceMap_comp_homSpaceArrow ψ x y)).symm.trans
    (key (objMap (homSpaceMap ψ x y) η))

/-- A map of the 2-morphisms to a constant discrete space takes at the cell under a 3-morphism
the value that it takes at its target. -/
theorem objMap_cell_target {S : Type}
    (β : (X.curry _⦋1⦌).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 (discrete.obj S))
    {a b : X.Obj} {f g : (oneHom X a b).Obj} {θ θ' : (twoHom X f g).Obj}
    (η : ((twoHom X f g).homSpace θ θ').Obj) :
    objMap ((curryMap β).app (op ⦋1⦌)) (objMap (cell θ θ') η) =
      objMap β (objMap (doubleArrowMap X f g) θ') := by
  refine Eq.trans ?_ (objMap_curryMap_homSpaceArrow_target (doubleArrowMap X f g ≫ β) η)
  rw [curryMap_comp]
  rfl

/-- With levels that have only constant paths a 2-morphism is determined by the cell underneath. -/
theorem injective_doubleArrowMap (hX : ∀ m, HasConstantPaths (X.obj m)) {a b : X.Obj}
    (f g : (oneHom X a b).Obj) : Function.Injective (objMap (doubleArrowMap X f g)) := by
  have h1 : ∀ m, HasConstantPaths ((X.homSpace a b).obj m) :=
    NUpleSimplicialSpace.hasConstantPaths_homSpace X hX a b
  intro u v h
  refine hoPullback.fst_app_injective ((h1 _).tensor (h1 _)) _ _ ?_
  exact hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _ h

/-- A 3-morphism is zero when some map to a constant discrete space separates it from all parts
with more than one 2-morphism or more than one cell of top dimension. -/
theorem not_isNonzeroThreeMorphism_of_map {S : Type} (hX : ∀ m, HasConstantPaths (X.obj m))
    (hX' : ∀ u v, IsEquivalentObj (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v → u = v)
    (β : (X.curry _⦋1⦌).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 1 (discrete.obj S))
    (p : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (huniq : ∀ u v, objMap ((curryMap β).app (op ⦋1⦌)) u = objMap ((curryMap β).app (op ⦋1⦌)) p →
      objMap ((curryMap β).app (op ⦋1⦌)) v = objMap ((curryMap β).app (op ⦋1⦌)) p → u = v)
    (huniq' : ∀ u v, objMap β u = objMap ((curryMap β).app (op ⦋1⦌)) p →
      objMap β v = objMap ((curryMap β).app (op ⦋1⦌)) p → u = v) :
    ¬ IsNonzeroThreeMorphism X p := by
  rintro ⟨a, b, f, g, θ, θ', v, hv, s, hs⟩
  have e : objMap (cell θ θ') v = p :=
    (congrArg (fun φ => objMap φ v)
      (homSpaceMap_comp_homSpaceArrow (doubleArrowMap X f g) θ θ')).symm.trans (hX' _ _ hv)
  have h0 : objMap β (objMap (doubleArrowMap X f g) θ) =
      objMap ((curryMap β).app (op ⦋1⦌)) p := (objMap_cell β v).symm.trans (congrArg _ e)
  obtain rfl : θ = θ' := injective_doubleArrowMap hX f g
    (huniq' _ _ h0 ((objMap_cell_target β v).symm.trans (congrArg _ e)))
  have hid : ∀ w, w = (twoHom X f g).idHom θ := fun w => injective_cell hX θ θ
    (huniq _ _ ((objMap_cell β w).trans h0) ((objMap_cell β _).trans h0))
  refine hs ?_
  rw [hid s, hid v]
  exact ⟨(twoHom X f g).idComp θ,
    (compFirst_idComp (twoHom X f g) θ) ▸ isEquivalentObj_self _ _,
    (compSecond_idComp (twoHom X f g) θ) ▸ isEquivalentObj_self _ _,
    (compComposite_idComp (twoHom X f g) θ) ▸ isEquivalentObj_self _ _⟩

/-- Maps of uple spaces compose on objects. -/
theorem objMap_comp_apply {U V W : NUpleSimplicialSpace.{0} 0} (χ : U ⟶ V) (ψ : V ⟶ W) (u : U.Obj) :
    objMap (χ ≫ ψ) u = objMap ψ (objMap χ u) :=
  rfl

/-- The image of an arrow other than the identity is not equivalent to the identity when both
inject into spaces of cells, the second without equivalences, compatibly with the map. -/
theorem not_isEquivalentObj_homSpaceMap_idHom {W W' : NUpleSimplicialSpace.{0} 1}
    {T T' : NUpleSimplicialSpace.{0} 0} (χ : W ⟶ W') (θ : W.Obj) (c : W.homSpace θ θ ⟶ T)
    (c' : W'.homSpace (objMap χ θ) (objMap χ θ) ⟶ T') (ψ : T ⟶ T')
    (hcomm : homSpaceMap χ θ θ ≫ c' = c ≫ ψ)
    (hT : ∀ u v, IsEquivalentObj T' u v → u = v) (hc : Function.Injective (objMap c))
    (hψ : Function.Injective (objMap ψ)) {η : (W.homSpace θ θ).Obj} (hη : η ≠ W.idHom θ) :
    ¬ IsEquivalentObj (W'.homSpace (objMap χ θ) (objMap χ θ)) (objMap (homSpaceMap χ θ θ) η)
      (W'.idHom (objMap χ θ)) := by
  intro h
  rw [← objMap_homSpaceMap_idHom χ θ] at h
  refine hη (hc (hψ ?_))
  rw [← objMap_comp_apply, ← objMap_comp_apply, ← hcomm]
  exact hT _ _ (isEquivalentObj_objMap c' h)

/-- A map that is injective on cells of top dimension carries a 2-morphism with a 3-endomorphism
other than its identity to a nonzero one. -/
theorem isNonzeroTwoMorphism_map (φ : X ⟶ Y) (hX : ∀ m, HasConstantPaths (X.obj m))
    (hY : ∀ u v, IsEquivalentObj (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v → u = v)
    (hφ : Function.Injective
      (objMap ((curryMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌))).app (op ⦋1⦌))))
    {a b : X.Obj} {f g : (oneHom X a b).Obj} (θ : (twoHom X f g).Obj)
    (η : ((twoHom X f g).homSpace θ θ).Obj) (hη : η ≠ (twoHom X f g).idHom θ) :
    ∃ p, IsNonzeroTwoMorphism Y p := by
  exact ⟨_, objMap φ a, objMap φ b, objMap (homSpaceMap φ a b) f, objMap (homSpaceMap φ a b) g,
    objMap (homSpaceMap (homSpaceMap φ a b) f g) θ, isEquivalentObj_self _ _,
    objMap (homSpaceMap (homSpaceMap (homSpaceMap φ a b) f g) θ θ) η,
    not_isEquivalentObj_homSpaceMap_idHom (homSpaceMap (homSpaceMap φ a b) f g) θ (cell θ θ)
      (cell _ _) _ (comp_cell φ θ θ) hY (injective_cell hX θ θ) hφ hη⟩

/-- With labels from a nontrivial monoid some identity 2-morphism has another endomorphism. -/
theorem exists_ne_idHom [Nontrivial A] {L : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj → A}
    (hL : BarNonzero.HasLabels X L) (a : X.Obj) :
    ∃ (f : (oneHom X a a).Obj) (θ : (twoHom X f f).Obj)
      (η : ((twoHom X f f).homSpace θ θ).Obj), η ≠ (twoHom X f f).idHom θ := by
  let f := X.idHom a
  let θ : (twoHom X f f).Obj := (X.homSpace a a).idHom f
  obtain ⟨c, hc⟩ := exists_ne (L (objMap (BarNonzero.cellMap θ θ) ((twoHom X f f).idHom θ)))
  obtain ⟨η, hη⟩ := (hL.bijective_cell θ θ).2 c
  exact ⟨f, θ, η, fun h => hc (by rw [← h]; exact hη.symm)⟩

/-- A space into which a labelled space maps, injectively on cells of top dimension, has a nonzero
2-morphism, when the labels are not all equal. -/
theorem exists_isNonzeroTwoMorphism_of_labels [Nontrivial A]
    {L : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj → A} (hL : BarNonzero.HasLabels X L)
    (a : X.Obj) (φ : X ⟶ Y) (hX : ∀ m, HasConstantPaths (X.obj m))
    (hY : ∀ u v, IsEquivalentObj (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v → u = v)
    (hφ : Function.Injective
      (objMap ((curryMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌))).app (op ⦋1⦌)))) :
    ∃ p, IsNonzeroTwoMorphism Y p := by
  obtain ⟨f, θ, η, hne⟩ := exists_ne_idHom hL a
  exact isNonzeroTwoMorphism_map φ hX hY hφ θ η hne

/-- A 2-morphism with false bit is zero. -/
theorem not_isNonzeroTwoMorphism (p : (((split A).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hp : objMap (bit A) p = false) : ¬ IsNonzeroTwoMorphism (split A) p :=
  not_isNonzeroTwoMorphism_of_map (X := split A) hasConstantPaths_split (bit A) p fun u v hu hv =>
    Subtype.ext (Prod.ext (hu.trans hv.symm) ((u.2 (hu.trans hp)).trans (v.2 (hv.trans hp)).symm))

/-- A 3-morphism with false bit is zero. -/
theorem not_isNonzeroThreeMorphism
    (p : ((((split A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hp : objMap ((curryMap (bit A)).app (op ⦋1⦌)) p = false) :
    ¬ IsNonzeroThreeMorphism (split A) p :=
  not_isNonzeroThreeMorphism_of_map (X := split A) hasConstantPaths_split
    (fun _ _ => eq_of_isEquivalentObj) (bit A) p
    (fun u v hu hv => Subtype.ext (Prod.ext (hu.trans hv.symm)
      ((u.2 (hu.trans hp)).trans (v.2 (hv.trans hp)).symm)))
    (fun u v hu hv => Subtype.ext (Prod.ext (hu.trans hv.symm)
      ((u.2 (hu.trans hp)).trans (v.2 (hv.trans hp)).symm)))

/-- There is a 2-morphism with false bit. -/
theorem exists_bit_eq_false : ∃ p, objMap (bit A) p = false :=
  ⟨⟨(false, barSet.zero A _), fun _ => rfl⟩, rfl⟩

/-- For a nontrivial monoid some 2-morphism is nonzero. -/
theorem exists_isNonzeroTwoMorphism [Nontrivial A] :
    ∃ p, IsNonzeroTwoMorphism (split A) p := by
  have hinj : Function.Injective (objMap ((curryMap ((curryMap
      ((curryMap (incl A)).app (op ⦋1⦌))).app (op ⦋1⦌))).app (op ⦋1⦌))) :=
    fun u v h => congrArg (fun x => x.1.2) h
  exact exists_isNonzeroTwoMorphism_of_labels (X := bar 3 A) (Y := split A)
    BarNonzero.hasLabels_bar (barSet.zero A _) (incl A) (fun _ => hasConstantPaths_discrete _)
    (fun _ _ h => eq_of_isEquivalentObj h) hinj

/-- For a nontrivial monoid every 2-morphism with true bit is nonzero. -/
theorem isNonzeroTwoMorphism_of_bit_eq_true [Nontrivial A]
    (p : (((split A).curry _⦋1⦌).curry _⦋1⦌).Obj) (hp : objMap (bit A) p = true) :
    IsNonzeroTwoMorphism (split A) p := by
  obtain ⟨q, hq⟩ := exists_isNonzeroTwoMorphism (A := A)
  have hb : objMap (bit A) q = true :=
    (Bool.eq_false_or_eq_true _).resolve_right fun h => not_isNonzeroTwoMorphism q h hq
  have e : p = q := Subtype.ext (Prod.ext (hp.trans hb.symm)
    ((barSet.eq_zero_of_len_eq_zero (i := 2) rfl _).trans
      (barSet.eq_zero_of_len_eq_zero (i := 2) rfl _).symm))
  exact e ▸ hq

end

end HigherFusion.SplitBar
