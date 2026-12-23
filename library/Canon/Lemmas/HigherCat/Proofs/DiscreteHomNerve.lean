import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.Gamma.Witnesses.IsoNerveHoCat
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PathArrows
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.HomSpaceDiscrete
import Canon.Lemmas.HigherCat.OneFoldSlice
import Canon.Lemmas.HigherCat.PathImage
import Canon.Lemmas.HigherFusion.Ribbon.IsoNerveLift

/-!
# Complete Segal spaces with discrete spaces of arrows

A complete Segal space whose spaces of arrows are homotopically discrete is determined by its
homotopy category: it is levelwise weakly equivalent to the classification diagram of that category.

The map to the classification diagram sends an object to its class, a path of objects and an arrow
to the morphism that they give. On homotopy categories it is full and faithful, so that it is
bijective on the components of the spaces of arrows; these being discrete, it is a Dwyer–Kan
equivalence, and a levelwise one by completeness.

## Main definitions

* `HigherCat.toHoNerve Z`: the map from a simplicial space to the classification diagram of its
  homotopy category.

## Main results

* `HigherCat.exists_isWeakEquivalence_isoNerve_hoCat`: a complete Segal space with homotopically
  discrete spaces of arrows is levelwise weakly equivalent to the classification diagram of its
  homotopy category.
* `HigherCat.isWeakEquivalence_isoNerveMap_app`: an equivalence of categories gives levelwise weak
  equivalences of classification diagrams.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherCat

open NUpleSimplicialSpace HigherFusion.Ribbon

section Full

variable {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)

/-- When a map of Segal spaces induces a full and faithful functor of homotopy categories, it is
bijective on the components of the spaces of arrows. -/
theorem bijective_mapπ₀_homSpaceMap (hX : IsSegalSpace X.zeroSlice) (hY : IsSegalSpace Y.zeroSlice)
    [(hoCat.map f).Full] [(hoCat.map f).Faithful] (x y : X.Obj) :
    Function.Bijective (SSet.mapπ₀ ((homSpaceMap f x y).app (op (zeroIndex 0)))) := by
  constructor
  · intro a b h
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    refine hoCat.π₀_mk_eq_of_homMk_eq hX ((hoCat.map f).map_injective ?_)
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk]
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h)
  · intro b
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨g, hg⟩ := (hoCat.map f).map_surjective (X := hoCat.mk x) (Y := hoCat.mk y)
      (hoCat.homMk (x := objMap f x) (y := objMap f y) b)
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX g
    rw [hoCat.map_map_homMk] at hg
    exact ⟨SSet.π₀.mk a, hoCat.π₀_mk_eq_of_homMk_eq hY hg⟩

end Full

section LevelData

variable (Z : SimplicialObject SSet.{u})

variable {Z} in
/-- The path of an edge of the objects starts at its source. -/
theorem edgePath_src {x y : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm g.edge =
      SSet.const ((ofSimplicial.obj Z).objZero x) :=
  (intervalVertex_zero_comp_edge g).trans (congrArg SSet.const (ofSimplicial_objZero Z x).symm)

variable {Z} in
/-- The path of an edge of the objects ends at its target. -/
theorem edgePath_tgt {x y : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) :
    intervalVertex 1 ≫ SSet.yonedaEquiv.symm g.edge =
      SSet.const ((ofSimplicial.obj Z).objZero y) :=
  (intervalVertex_one_comp_edge g).trans (congrArg SSet.const (ofSimplicial_objZero Z y).symm)

/-- The class of an edge of the objects. -/
abbrev edgeClass {x y : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) :
    hoCat.mk (X := ofSimplicial.obj Z) x ⟶ hoCat.mk (X := ofSimplicial.obj Z) y :=
  hoCat.pathClass (X := ofSimplicial.obj Z) (x := x) (y := y) (SSet.yonedaEquiv.symm g.edge)
    (edgePath_src g) (edgePath_tgt g)

/-- The class of an arrow. -/
abbrev arrowClass {x y : (Z _⦋0⦌) _⦋0⦌} (a : (Z _⦋1⦌) _⦋0⦌) (hs : edgeSource Z a = x)
    (ht : edgeTarget Z a = y) :
    hoCat.mk (X := ofSimplicial.obj Z) x ⟶ hoCat.mk (X := ofSimplicial.obj Z) y :=
  hoCat.homOfEdge (X := ofSimplicial.obj Z) (x := x) (y := y) a
    (hs.trans (ofSimplicial_objZero Z x).symm) (ht.trans (ofSimplicial_objZero Z y).symm)

/-- Objects, paths and arrows of a simplicial space, with their classes in the homotopy
category. -/
def hoLevelData : LevelData Z (hoCat (ofSimplicial.obj Z)) where
  obj x := hoCat.mk (X := ofSimplicial.obj Z) x
  iso {x y} g := @asIso _ _ _ _ (edgeClass Z g) (hoCat.isIso_pathClass _ _ _)
  iso_comp {x y z e e' e''} h := by
    have side : ∀ (i : Fin 3) {a b : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge a b),
        (Z _⦋0⦌).δ i h.simplex = g.edge → SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm h.simplex =
          SSet.yonedaEquiv.symm g.edge := fun i a b g hi => by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hi
    exact BraidedDualizability.FFT.homOfPath_comp (X := ofSimplicial.obj Z) (x := x) (y := y)
      (z := z) (SSet.yonedaEquiv.symm h.simplex) _ _ _ (side 2 e h.d₂) (side 0 e' h.d₀)
      (side 1 e'' h.d₁) (edgePath_src e) (edgePath_tgt e) (edgePath_src e') (edgePath_tgt e')
      (edgePath_src e'') (edgePath_tgt e'')
  hom a hs ht := arrowClass Z a hs ht
  hom_natural {a a'} ε x y x' y' hs ht hs' ht' ex ey hx hy := by
    have side : ∀ (i : Fin 2) {c d : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge c d), g.edge =
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋1⦌) ε.edge →
        SSet.yonedaEquiv.symm ε.edge ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
          SSet.yonedaEquiv.symm g.edge := fun i c d g hi => by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hi.symm
    exact hoCat.homOfEdge_comp_pathClass (X := ofSimplicial.obj Z) (x := x) (y := y) (x' := x')
      (y' := y') (intervalVertex_zero_comp_edge ε) (intervalVertex_one_comp_edge ε) (side 0 ex hx)
      (side 1 ey hy) _ _ _ _ (edgePath_src ex) (edgePath_tgt ex) (edgePath_src ey) (edgePath_tgt ey)
  hom_comp t x y z hs₂ ht₂ hs₀ ht₀ hs₁ ht₁ :=
    hoCat.homOfEdge_comp_of_triangle (ofSimplicial.obj Z) (x := x) (y := y) (z := z) t
      ((edgeSource_δ Z t 2).symm.trans (hs₂.trans (ofSimplicial_objZero Z x).symm))
      ((edgeTarget_δ Z t 2).symm.trans (ht₂.trans (ofSimplicial_objZero Z y).symm))
      ((edgeTarget_δ Z t 0).symm.trans (ht₀.trans (ofSimplicial_objZero Z z).symm))
  hom_degenerate x hs ht := hoCat.homOfEdge_σ (ofSimplicial.obj Z) x x _ _

end LevelData

section Nerve

variable {C : Type u} [SmallCategory C]

/-- The path of arrows from an isomorphism to the identity of its target. -/
def isoArrowEdge {a b : C} (i : a ≅ b) :
    SSet.Edge (X := (isoNerve C) _⦋1⦌) (isoNerveEdge i.hom) (isoNerveEdge (𝟙 b)) :=
  SSet.Edge.mk (ComposableArrows.mk₁ (C := Core (Fin 2 ⥤ C))
    (X₀ := Core.mk (ComposableArrows.mk₁ i.hom)) (X₁ := Core.mk (ComposableArrows.mk₁ (𝟙 b)))
    (CoreHom.mk (ComposableArrows.isoMk₁ i (Iso.refl b) rfl)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The path of objects of an isomorphism. -/
def isoPath {a b : C} (i : a ≅ b) :
    SSet.Edge (X := (isoNerve C) _⦋0⦌) (isoNervePoint a) (isoNervePoint b) :=
  SSet.Edge.mk (ComposableArrows.mk₁ (C := Core (Fin 1 ⥤ C))
    (X₀ := Core.mk (ComposableArrows.mk₀ a)) (X₁ := Core.mk (ComposableArrows.mk₀ b))
    (CoreHom.mk (ComposableArrows.isoMk₀ i)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The class of the path of an isomorphism is the class of the isomorphism. -/
theorem edgeClass_isoPath {a b : C} (i : a ≅ b) :
    edgeClass (isoNerve C) (isoPath i) = (isoNerveHo C).map i.hom := by
  have h := (hoLevelData (isoNerve C)).hom_natural (isoArrowEdge i)
    (edgeSource_isoNerveEdge i.hom) (edgeTarget_isoNerveEdge i.hom)
    (edgeSource_isoNerveEdge (𝟙 b)) (edgeTarget_isoNerveEdge (𝟙 b)) (isoPath i)
    (SSet.Edge.id (isoNervePoint b)) ?_ ?_
  · rw [LevelData.iso_id, Category.comp_id] at h
    refine (Eq.trans ?_ h.symm)
    have : (hoLevelData (isoNerve C)).hom (isoNerveEdge (𝟙 b)) (edgeSource_isoNerveEdge (𝟙 b))
      (edgeTarget_isoNerveEdge (𝟙 b)) = 𝟙 _ := (isoNerveHo C).map_id b
    rw [this, Category.comp_id]
    rfl
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

end Nerve

/-- A conjugate by equalities, followed by one of them. -/
theorem conj_eqToHom_comp_eqToIso {A : Type*} [Category A] {a a' b b' : A} (p : a = a') (q : b = b')
    (m : a' ⟶ b') : (eqToHom p ≫ m ≫ eqToHom q.symm) ≫ (eqToIso q).hom = (eqToIso p).hom ≫ m := by
  subst p q
  simp

section Compare

variable (Z : SimplicialObject SSet.{u})

/-- The map from a simplicial space to the classification diagram of its homotopy category. -/
def toHoNerve : ofSimplicial.obj Z ⟶ ofSimplicial.obj (isoNerve (hoCat (ofSimplicial.obj Z))) :=
  ofSimplicial.map (hoLevelData Z).toIsoNerve

/-- An object goes to the point of its class. -/
theorem objMap_toHoNerve (x : (Z _⦋0⦌) _⦋0⦌) :
    objMap (toHoNerve Z) x = isoNervePoint (hoCat.mk (X := ofSimplicial.obj Z) x) :=
  (hoLevelData Z).toIsoNerve_app_point x

/-- An edge of the objects goes to the path of its class. -/
theorem toIsoNerve_hoLevelData_edge {x y : (Z _⦋0⦌) _⦋0⦌} (g : SSet.Edge x y) :
    (g.map ((hoLevelData Z).toIsoNerve.app (op ⦋0⦌))).edge =
      (isoPath ((hoLevelData Z).iso g)).edge := by
  have hv : ∀ z : (Z _⦋0⦌) _⦋0⦌, InfinityCat.vertexOf (X := LevelData.vertexRow Z) z 0 = z :=
    InfinityCat.vertexOf_zero_self (X := LevelData.vertexRow Z)
  refine ((hoLevelData Z).toIsoNerve_app_chainIso g).trans ?_
  refine ComposableArrows.ext₁
    (congrArg Core.mk (ComposableArrows.ext₀ (congrArg (hoLevelData Z).obj (hv x))))
    (congrArg Core.mk (ComposableArrows.ext₀ (congrArg (hoLevelData Z).obj (hv y)))) ?_
  refine Core.hom_ext (NatTrans.ext (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (LevelData.core_conj_app _ _ _ 0).symm
  refine (hoLevelData Z).iso_eq_of_edge_eq (hv x) (hv y) _ _ ?_
  change (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋1⦌) g.edge = g.edge
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _,
    op_id, Z.map_id]
  rfl

/-- On the homotopy category the map is the class. -/
theorem nonempty_hoCat_map_toHoNerve_iso :
    Nonempty (hoCat.map (toHoNerve Z) ≅ isoNerveHo (hoCat (ofSimplicial.obj Z))) := by
  refine hoCat.nonempty_iso_of_classes (fun x => eqToIso (congrArg
    (hoCat.mk (X := ofSimplicial.obj (isoNerve (hoCat (ofSimplicial.obj Z)))))
      (objMap_toHoNerve Z x))) (fun x y a hs ht => ?_) fun {x y} p h₀ h₁ => ?_
  · obtain ⟨hs', ht', h⟩ := hoCat.exists_map_homOfEdge_eq (toHoNerve Z) a hs ht
    have ha := (hoLevelData Z).toIsoNerve_app_edge (x := x) (y := y) a
      (hs.trans (ofSimplicial_objZero Z x)) (ht.trans (ofSimplicial_objZero Z y))
    exact (congrArg (· ≫ _) h).trans (hoCat.homOfEdge_comp_eqToIso (objMap_toHoNerve Z x)
      (objMap_toHoNerve Z y) ha hs' ht' (edgeSource_isoNerveEdge _) (edgeTarget_isoNerveEdge _))
  · obtain ⟨g, rfl⟩ : ∃ g : SSet.Edge (X := Z _⦋0⦌) x y, SSet.yonedaEquiv.symm g.edge = p :=
      ⟨SSet.Edge.mk (SSet.yonedaEquiv p)
        (δ_one_yonedaEquiv (h₀.trans (congrArg SSet.const (ofSimplicial_objZero Z x))))
        (δ_zero_yonedaEquiv (h₁.trans (congrArg SSet.const (ofSimplicial_objZero Z y)))),
        Equiv.symm_apply_apply _ _⟩
    obtain ⟨g₀, g₁, h⟩ := hoCat.exists_map_pathClass_eq (toHoNerve Z) _ h₀ h₁
    have h₂ := (hoLevelData (isoNerve (hoCat (ofSimplicial.obj Z)))).iso_eq_of_edge_eq
      (objMap_toHoNerve Z x) (objMap_toHoNerve Z y) _ _ (toIsoNerve_hoLevelData_edge Z g)
    have h₃ := edgeClass_isoPath ((hoLevelData Z).iso g)
    have h₄ : hoCat.pathClass _ g₀ g₁ = edgeClass (isoNerve (hoCat (ofSimplicial.obj Z)))
        (g.map ((hoLevelData Z).toIsoNerve.app (op ⦋0⦌))) :=
      hoCat.pathClass_congr (SSet.yonedaEquiv.injective
        ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
          (Equiv.apply_symm_apply _ _).symm))) _ _ _ _
    exact (congrArg (· ≫ _) ((h.trans h₄).trans h₂)).trans
      ((conj_eqToHom_comp_eqToIso _ _ _).trans (congrArg _ h₃))

end Compare

/-- An equivalence of categories induces weak homotopy equivalences of the levels of the
classification diagrams. -/
theorem isWeakEquivalence_isoNerveMap_app {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [F.IsEquivalence] (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((isoNerveMap F).app n) := by
  let G := (Functor.whiskeringRight (Fin (n.unop.len + 1)) C D).obj F
  have : G.IsEquivalence := (F.asEquivalence.congrRight).isEquivalence_functor
  have : G.core.IsEquivalence := G.asEquivalence.core.isEquivalence_functor
  exact isWeakEquivalence_nerveMap_of_isEquivalence G.core

section Main

variable (Z : SimplicialObject SSet.{u})

/-- A complete Segal space with homotopically discrete spaces of arrows is levelwise weakly
equivalent to the classification diagram of its homotopy category. -/
theorem isWeakEquivalence_toHoNerve_app (hZ : IsCompleteNFoldSegal (ofSimplicial.obj Z))
    (hd : ∀ x y : (ofSimplicial.obj Z).Obj,
      IsHomotopicallyDiscrete ((ofSimplicial.obj Z).homSpace x y).core)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((toHoNerve Z).app K) := by
  let C := hoCat (ofSimplicial.obj Z)
  have hC : IsCompleteNFoldSegal (ofSimplicial.obj (isoNerve C)) :=
    (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_isoNerve C)
  obtain ⟨e⟩ := nonempty_hoCat_map_toHoNerve_iso Z
  have : (hoCat.map (toHoNerve Z)).Full := Functor.Full.of_iso e.symm
  have : (hoCat.map (toHoNerve Z)).Faithful := Functor.Faithful.of_iso e.symm
  refine IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal ?_ hZ hC K
  refine ⟨fun z => ?_, fun x y => ?_⟩
  · have hz : objMap (toHoNerve Z) (isoNerveObj (C := C) z).as = z :=
      (objMap_toHoNerve Z _).trans (isoNervePoint_isoNerveObj (C := C) z)
    exact ⟨(isoNerveObj (C := C) z).as, (congrArg (fun w => IsEquivalentObj
      (ofSimplicial.obj (isoNerve C)) w z) hz).mpr (IsEquivalentObj.refl _ _)⟩
  · exact (hd x y).isWeakEquivalence (isHomotopicallyDiscrete_homSpace_ofSimplicial_isoNerve C _ _)
      (bijective_mapπ₀_homSpaceMap (toHoNerve Z)
        ((isCompleteNFoldSegal_ofSimplicial_iff _).1 hZ).1 (isSegalSpace_isoNerve C) x y)

variable {X : NUpleSimplicialSpace.{u} 1}

/-- **A complete Segal space with homotopically discrete spaces of arrows is levelwise weakly
equivalent to the classification diagram of its homotopy category**, by a map that sends objects and
arrows to their classes. -/
theorem exists_isWeakEquivalence_isoNerve_hoCat (hX : IsCompleteNFoldSegal X)
    (hd : ∀ x y : X.Obj, IsHomotopicallyDiscrete (X.homSpace x y).core) :
    ∃ φ : X ⟶ ofSimplicial.obj (isoNerve (hoCat X)), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      Nonempty (hoCat.map φ ≅ isoNerveHo (hoCat X)) := by
  let Z := X.slice 0 (zeroIndex 1)
  let i : ofSimplicial.obj Z ≅ X := ofSimplicialSliceIso X (zeroIndex 1)
  have hi : ∀ K, IsWeakEquivalence (i.inv.app K) := fun K => isWeakEquivalence_of_isIso _
  have hZ : IsCompleteNFoldSegal (ofSimplicial.obj Z) := hX.of_iso i.symm
  have hd' := isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence i.inv
    (fun M => hX.2.1 M.unop) (fun M => hZ.2.1 M.unop) hi hd
  let E : hoCat (ofSimplicial.obj Z) ≌ hoCat X :=
    .mk (hoCat.map i.hom) (hoCat.map i.inv)
      (eqToIso (by rw [← hoCat.map_comp, i.hom_inv_id, hoCat.map_id]))
      (eqToIso (by rw [← hoCat.map_comp, i.inv_hom_id, hoCat.map_id]))
  obtain ⟨e⟩ := nonempty_hoCat_map_toHoNerve_iso Z
  refine ⟨i.inv ≫ toHoNerve Z ≫ ofSimplicial.map (isoNerveMap E.functor), fun K => ?_, ⟨?_⟩⟩
  · exact (hi K).comp ((isWeakEquivalence_toHoNerve_app Z hZ hd' K).comp
      (isWeakEquivalence_isoNerveMap_app E.functor _))
  · exact eqToIso (by rw [hoCat.map_comp, hoCat.map_comp]; rfl) ≪≫
      Functor.isoWhiskerLeft E.inverse (Functor.isoWhiskerRight e _ ≪≫
        eqToIso (isoNerveHo_comp_map E.functor)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _

end Main

end HigherCat
