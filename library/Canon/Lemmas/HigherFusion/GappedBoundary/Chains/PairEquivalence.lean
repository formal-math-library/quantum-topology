/-
Maps of fold Segal spaces that together are a weak equivalence into a product of two such spaces,
complete after the first direction, on homotopy categories.
-/
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.TwoFold.EquivalentObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation

/-!
# Homotopy categories of spans that split as products

* `HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace`: spaces of arrows of complete fold
  Segal spaces are complete.
* `HigherFusion.PairEquivalence.π₀_mk_eq_of_isEquivalentObj`: equivalent objects of a complete
  fold Segal space lie in one path component.
* `HigherFusion.PairEquivalence.π₀_mk_eq_of_homMk_eq`: so do arrows with one class, where the
  space is complete after the first direction.
* `HigherFusion.PairEquivalence.isEquivalence_prod'`: two maps that together are a levelwise weak
  equivalence to a product of such spaces give an equivalence to pairs of homotopy categories.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.PairEquivalence

variable {n : ℕ}

/-- The spaces of arrows between objects of a complete fold Segal space are complete. -/
theorem isCompleteNFoldSegal_homSpace {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) (x y : X.Obj) : IsCompleteNFoldSegal (X.homSpace x y) :=
  have h' : IsHybrid 0 (X.homSpace x y) := IsHybrid.homSpace (m := 0)
    ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩ x y
  ⟨h'.1, h'.2.1, fun i => h'.2.2.1 i (Nat.zero_le _)⟩

/-- The spaces of arrows are complete in a direction in which the space is. -/
theorem satisfiesCSS_homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (h : SatisfiesCSS X i.succ) (x y : X.Obj) : SatisfiesCSS (X.homSpace x y) i :=
  .hoPullbackFunctor _ _ (h.curry_obj ⦋1⦌) ((h.curry_obj ⦋0⦌).tensor (h.curry_obj ⦋0⦌))
    (satisfiesCSS_const_point i)

/-- The levels `X_{m, 0, …, 0}` of a complete fold Segal space form a complete Segal space. -/
theorem isCompleteSegalSpace_zeroSlice {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) : IsCompleteSegalSpace X.zeroSlice := by
  have e : zeroAfter (0 : Fin (n + 1)) (zeroIndex (n + 1)) = zeroIndex (n + 1) :=
    funext fun j => by simp [zeroAfter, zeroIndex]
  rw [← slice_first_eq_zeroSlice]
  exact e ▸ h.2.2 0 (zeroIndex (n + 1))

/-- Equivalent objects of a complete fold Segal space lie in one path component. -/
theorem π₀_mk_eq_of_isEquivalentObj {X : NUpleSimplicialSpace.{u} n} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} (h : IsEquivalentObj X x y) : SSet.π₀.mk x = SSet.π₀.mk y := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine π₀_mk_eq_of_isEquivalentObj_of_edges (isCompleteSegalSpace_zeroSlice hX) ?_ h
    intro a b f g hfg
    have e := ih (isCompleteNFoldSegal_homSpace hX a b) hfg
    exact congrArg (SSet.mapπ₀ ((hoPullbackFunctor.fst _ _).app (op (zeroIndex n)))) e

/-- The three sides of a witness of composition give a composite of classes. -/
theorem isComposite_mk {X : NUpleSimplicialSpace.{u} (n + 1)} {p q r : X.Obj}
    (t : (X.compSpace p q r).Obj) :
    IsComposite X.zeroSlice (x := X.objZero p) (y := X.objZero q) (z := X.objZero r)
      (SSet.π₀.mk (objMap (X.compFirst p q r) t)) (SSet.π₀.mk (objMap (X.compSecond p q r) t))
      (SSet.π₀.mk (objMap (X.compComposite p q r) t)) :=
  ⟨t, rfl, rfl, rfl⟩

/-- The composite of two classes of arrows of a Segal space. -/
def after {X : SimplicialObject SSet.{u}} (hS : IsSegalSpace X) {p q r : (X _⦋0⦌) _⦋0⦌}
    (v : SSet.π₀ (mapSpace X p q)) (w : SSet.π₀ (mapSpace X q r)) : SSet.π₀ (mapSpace X p r) :=
  (SegalComposition.existsUnique hS v w).choose

/-- A composite is the chosen one. -/
theorem eq_after {X : SimplicialObject SSet.{u}} (hS : IsSegalSpace X) {p q r : (X _⦋0⦌) _⦋0⦌}
    {v : SSet.π₀ (mapSpace X p q)} {w : SSet.π₀ (mapSpace X q r)} {c : SSet.π₀ (mapSpace X p r)}
    (hc : IsComposite X v w c) : c = after hS v w :=
  (SegalComposition.existsUnique hS v w).unique hc
    (SegalComposition.existsUnique hS v w).choose_spec.1

/-- The chosen composites are associative. -/
theorem after_after {X : SimplicialObject SSet.{u}} (hS : IsSegalSpace X)
    {o p q r : (X _⦋0⦌) _⦋0⦌} (u : SSet.π₀ (mapSpace X o p)) {v : SSet.π₀ (mapSpace X p q)}
    {w : SSet.π₀ (mapSpace X q r)} {c : SSet.π₀ (mapSpace X p r)} (hc : IsComposite X v w c) :
    after hS (after hS u v) w = after hS u c :=
  eq_after hS (SegalComposition.assoc hS (SegalComposition.existsUnique hS u v).choose_spec.1
    (SegalComposition.existsUnique hS _ w).choose_spec.1 hc)

/-- In a fold Segal space, complete after the first direction, arrows with one class in the
homotopy category lie in one path component: the category acts on the components of the spaces of
arrows out of a fixed object. -/
theorem π₀_mk_eq_of_homMk_eq {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (cX : ∀ i : Fin n, SatisfiesCSS X i.succ) {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (hab : hoCat.homMk a = hoCat.homMk b) :
    (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
      SSet.π₀.mk b := by
  classical
  have hS := CellSeparation.isSegalSpace_zeroSlice hX
  have hc (p q : X.Obj) : IsCompleteNFoldSegal (X.homSpace p q) :=
    ⟨hX.homSpace p q,
      fun k => kanComplex_homSpace_obj (CellSeparation.kanComplex_obj hX) p q (op k),
      fun i => satisfiesCSS_homSpace (cX i) p q⟩
  let cls {p q : X.Obj} : Quot (IsEquivalentObj (X.homSpace p q)) →
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q)) :=
    Quot.lift (fun c => SSet.π₀.mk c) fun _ _ => π₀_mk_eq_of_isEquivalentObj (hc p q)
  let F : hoCat X ⥤ Type u :=
    hoCat.lift (fun q => SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero q)))
      (fun _ _ c => ↾(fun w => after hS w (cls c)))
      (fun q => ConcreteCategory.hom_ext _ _ fun w => by
        have hw := SegalComposition.id_right hS w
        rw [← idHom_eq_idPoint] at hw
        exact (eq_after hS hw).symm)
      fun p q r t => ConcreteCategory.hom_ext _ _ fun w => after_after hS w (isComposite_mk t)
  have hF (c : (X.homSpace x y).Obj) :
      F.map (hoCat.homMk c) (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) =
        (SSet.π₀.mk c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :=
    (types_congr_hom (hoCat.lift_map_homMk _ _ _ _ c) _).trans
      (eq_after hS (SegalComposition.id_left hS (SSet.π₀.mk c))).symm
  exact (hF a).symm.trans ((types_congr_hom (congrArg F.map hab) _).trans (hF b))

variable {U A B : NUpleSimplicialSpace.{u} (n + 1)} {α : U ⟶ A} {β : U ⟶ B}

/-- The two images of the arrows between two objects are together a bijection on path
components. -/
theorem bijective_mapπ₀_lift (hU : IsNFoldSegal U) (hA : IsNFoldSegal A)
    (hB : IsNFoldSegal B) (h : ∀ K, IsWeakEquivalence ((lift α β).app K)) (t t' : U.Obj) :
    Function.Bijective (SSet.mapπ₀ (lift ((homSpaceMap α t t').app (op (zeroIndex n)))
      ((homSpaceMap β t t').app (op (zeroIndex n))))) := by
  have kAB : ∀ K, SSet.KanComplex ((A ⊗ B).obj K) := fun K =>
    have := CellSeparation.kanComplex_obj hA K
    have := CellSeparation.kanComplex_obj hB K
    kanComplex_tensor _ _
  have key : ∀ (p : U ⟶ A) (q : U ⟶ B), lift α β ≫ fst A B = p → lift α β ≫ snd A B = q →
      IsWeakEquivalence (lift ((homSpaceMap p t t').app (op (zeroIndex n)))
        ((homSpaceMap q t t').app (op (zeroIndex n)))) := by
    rintro p q rfl rfl
    have h₁ := isWeakEquivalence_homSpaceMapOfEq_app (lift α β) (x := t) (x' := t') rfl rfl
      (CellSeparation.kanComplex_obj hU) kAB h (op (zeroIndex n))
    rw [homSpaceMapOfEq_rfl] at h₁
    have : IsIso (lift
        ((homSpaceMap (fst A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
          (op (zeroIndex n)))
        ((homSpaceMap (snd A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
          (op (zeroIndex n)))) :=
      isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
    have h₂ := h₁.comp (isWeakEquivalence_of_isIso (lift
        ((homSpaceMap (fst A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
          (op (zeroIndex n)))
        ((homSpaceMap (snd A B) (objMap (lift α β) t) (objMap (lift α β) t')).app
          (op (zeroIndex n)))))
    rw [comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, ← homSpaceMap_comp,
      ← homSpaceMap_comp] at h₂
    exact h₂
  exact (key α β (lift_fst α β) (lift_snd α β)).bijective_mapπ₀

/-- Two maps that together are a levelwise weak equivalence to a product of fold Segal spaces,
complete after the first direction, give an equivalence to the product of the homotopy
categories. -/
theorem isEquivalence_prod' (hU : IsNFoldSegal U) (hA : IsNFoldSegal A) (hB : IsNFoldSegal B)
    (cA : ∀ i : Fin n, SatisfiesCSS A i.succ) (cB : ∀ i : Fin n, SatisfiesCSS B i.succ)
    (h : ∀ K, IsWeakEquivalence ((lift α β).app K)) :
    (Functor.prod' (hoCat.map α) (hoCat.map β)).IsEquivalence where
  faithful := by
    refine ⟨fun {p q} f g hfg => ?_⟩
    obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq (CellSeparation.isSegalSpace_zeroSlice hU) f
    obtain ⟨d, rfl⟩ := hoCat.exists_homMk_eq (CellSeparation.isSegalSpace_zeroSlice hU) g
    have h₁ := congrArg Prod.fst hfg
    have h₂ := congrArg Prod.snd hfg
    simp only [Functor.prod'_map] at h₁ h₂
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at h₁ h₂
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((bijective_mapπ₀_lift hU hA hB h t t').1
      (π₀_mk_prod_eq (π₀_mk_eq_of_homMk_eq hA cA h₁) (π₀_mk_eq_of_homMk_eq hB cB h₂))))
  full := by
    refine ⟨fun {p q} f => ?_⟩
    obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (CellSeparation.isSegalSpace_zeroSlice hA)
      (x := objMap α t) (y := objMap α t') f.1
    obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (CellSeparation.isSegalSpace_zeroSlice hB)
      (x := objMap β t) (y := objMap β t') f.2
    obtain ⟨c, hc⟩ := (bijective_mapπ₀_lift hU hA hB h t t').2
      (SSet.π₀.mk (X := (A.homSpace _ _).obj _ ⊗ (B.homSpace _ _).obj _) (a, b))
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    refine ⟨hoCat.homMk u, Prod.ext ?_ ?_⟩
    · refine (hoCat.map_map_homMk α u).trans (Eq.trans ?_ ha)
      refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (X := A) (x := objMap α t)
        (y := objMap α t') ?_)
      exact congrArg (SSet.mapπ₀ (fst _ _)) hc
    · refine (hoCat.map_map_homMk β u).trans (Eq.trans ?_ hb)
      refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (X := B) (x := objMap β t)
        (y := objMap β t') ?_)
      exact congrArg (SSet.mapπ₀ (snd _ _)) hc
  essSurj := by
    refine ⟨fun p => ?_⟩
    obtain ⟨a, ha⟩ := hoCat.mk_bijective.2 p.1
    obtain ⟨b, hb⟩ := hoCat.mk_bijective.2 p.2
    obtain ⟨c, hc⟩ := (h (op (zeroIndex (n + 1)))).bijective_mapπ₀.2
      (SSet.π₀.mk (X := A.obj _ ⊗ B.obj _) (a, b))
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have h₁ : SSet.π₀.mk (objMap α t) = SSet.π₀.mk a := congrArg (SSet.mapπ₀ (fst _ _)) hc
    have h₂ : SSet.π₀.mk (objMap β t) = SSet.π₀.mk b := congrArg (SSet.mapπ₀ (snd _ _)) hc
    obtain ⟨ea⟩ := @nonempty_edge_of_π₀_mk_eq _ (CellSeparation.kanComplex_obj hA _) _ _ h₁
    obtain ⟨eb⟩ := @nonempty_edge_of_π₀_mk_eq _ (CellSeparation.kanComplex_obj hB _) _ _ h₂
    exact ⟨hoCat.mk t, ⟨((hoCat.nonempty_iso_of_edge ea).some ≪≫ eqToIso ha).prod
      ((hoCat.nonempty_iso_of_edge eb).some ≪≫ eqToIso hb)⟩⟩

end HigherFusion.PairEquivalence

end
