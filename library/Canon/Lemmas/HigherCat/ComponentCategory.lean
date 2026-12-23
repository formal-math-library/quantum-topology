import Canon.HigherCat.ComponentCategory
import Canon.HigherCat.NFold
import Canon.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.KanEdge

/-!
# The category of components of a fold Segal space

For an (n+1)-fold Segal space `W` every morphism of `ComponentCat W` is the class of a point of
the homotopy fibre, and two points give the same morphism exactly when they lie in one path
component. A levelwise weak equivalence of fold Segal spaces induces an equivalence of these
categories, a levelwise weak equivalence into a product an equivalence into the product of the
categories, and for a levelwise contractible `W` the category has exactly one morphism between
any two objects.

## Main statements

* `HigherCat.NUpleSimplicialSpace.componentHomEquiv`
* `HigherCat.NUpleSimplicialSpace.isEquivalence_componentMap`
* `HigherCat.NUpleSimplicialSpace.isEquivalence_prod'_componentMap`
* `HigherCat.NUpleSimplicialSpace.componentHom_point`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {W V : NUpleSimplicialSpace.{u} (n + 1)}

/-- The levels `(j, 0, …, 0)` of an (n+1)-fold Segal space form a Segal space. -/
theorem isSegalSpace_zeroSlice_of_isNFoldSegal (hW : IsNFoldSegal W) :
    IsSegalSpace W.zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact hW.1 0 _

/-- Points of the homotopy fibre over the images of two objects give morphisms, and equal ones
exactly when they lie in one path component; every morphism arises. -/
theorem componentHom_bijective (hW : IsNFoldSegal W) (f g : ComponentCat W) :
    Function.Bijective (SSet.π₀.lift
      (fun p : ((ofSimplicial.obj W.zeroSlice).homSpace (W.objZero f) (W.objZero g)).Obj =>
        (InducedCategory.homMk (hoCat.homMk p) : f ⟶ g))
      fun _ _ e => congrArg InducedCategory.homMk
        (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (SSet.π₀.sound e)))) := by
  have hS : IsSegalSpace (ofSimplicial.obj W.zeroSlice).zeroSlice :=
    isSegalSpace_zeroSlice_of_isNFoldSegal (W := W) hW
  refine ⟨fun c c' h => ?_, fun a => ?_⟩
  · obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c'
    exact hoCat.π₀_mk_eq_of_homMk_eq hS
      (congrArg (fun t : f ⟶ g => t.hom) h : hoCat.homMk p = hoCat.homMk q)
  · obtain ⟨p, hp⟩ := hoCat.exists_homMk_eq hS a.hom
    exact ⟨SSet.π₀.mk p, InducedCategory.hom_ext hp⟩

/-- The morphisms of the category of components of a fold Segal space from `f` to `g` are the
path components of the homotopy fibre of `W_{1, 0, …, 0}` over the images of `f` and `g`. -/
noncomputable def componentHomEquiv (hW : IsNFoldSegal W) (f g : ComponentCat W) :
    SSet.π₀ (((ofSimplicial.obj W.zeroSlice).homSpace (W.objZero f) (W.objZero g)).obj
      (op (zeroIndex 0))) ≃ (f ⟶ g) :=
  Equiv.ofBijective _ (componentHom_bijective hW f g)

/-- A levelwise weak equivalence gives weak equivalences of the homotopy fibres at the level
`(1, 0, …, 0)`. -/
theorem isWeakEquivalence_mapSpace_map_zeroSliceHom (hW : IsNFoldSegal W) (hV : IsNFoldSegal V)
    (φ : W ⟶ V) (h : ∀ k, IsWeakEquivalence (φ.app k)) (x y : (W.zeroSlice _⦋0⦌) _⦋0⦌) :
    IsWeakEquivalence (mapSpace.map (zeroSliceHom φ) x y) := by
  have kW := (isSegalSpace_zeroSlice_of_isNFoldSegal hW).1
  have kV := (isSegalSpace_zeroSlice_of_isNFoldSegal hV).1
  have := kW 0
  have := kW 1
  have := kV 0
  have := kV 1
  have : SSet.KanComplex (W.zeroSlice _⦋0⦌ ⊗ W.zeroSlice _⦋0⦌) := kanComplex_tensor _ _
  have : SSet.KanComplex (V.zeroSlice _⦋0⦌ ⊗ V.zeroSlice _⦋0⦌) := kanComplex_tensor _ _
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : ∀ j, SSet.KanComplex (W.obj j) := fun j => hW.1.kanComplex_obj 0 j.unop
  have : ∀ j, SSet.KanComplex (V.obj j) := fun j => hV.1.kanComplex_obj 0 j.unop
  have h0 : IsWeakEquivalence ((zeroSliceHom φ).app (op ⦋0⦌)) := h _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (h _) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex h0 h0) _ _

/-- A morphism conjugated by equalities of objects and back is the morphism. -/
theorem eqToHom_conj_cancel {C : Type*} [Category C] {a b a' b' : C} (h : a' = a) (h' : b' = b)
    (g : a ⟶ b) : eqToHom h.symm ≫ (eqToHom h ≫ g ≫ eqToHom h'.symm) ≫ eqToHom h' = g := by
  subst h h'
  simp

/-- A levelwise weak equivalence of fold Segal spaces induces an equivalence of categories of
components. -/
theorem isEquivalence_componentMap (hW : IsNFoldSegal W) (hV : IsNFoldSegal V) (φ : W ⟶ V)
    (h : ∀ k, IsWeakEquivalence (φ.app k)) : (componentMap φ).IsEquivalence := by
  let ψ := ofSimplicial.map (zeroSliceHom φ)
  have hS : IsSegalSpace (ofSimplicial.obj W.zeroSlice).zeroSlice :=
    isSegalSpace_zeroSlice_of_isNFoldSegal (W := W) hW
  have hT : IsSegalSpace (ofSimplicial.obj V.zeroSlice).zeroSlice :=
    isSegalSpace_zeroSlice_of_isNFoldSegal (W := V) hV
  have hbij : ∀ x y : (ofSimplicial.obj W.zeroSlice).Obj, Function.Bijective
      (SSet.mapπ₀ ((homSpaceMap ψ x y).app (op (zeroIndex 0)))) := fun x y =>
    ((isWeakEquivalence_homSpaceMap_ofSimplicial_iff (zeroSliceHom φ) x y).2
      (isWeakEquivalence_mapSpace_map_zeroSliceHom hW hV φ h x y)).bijective_mapπ₀
  have hmap : ∀ p q : (ofSimplicial.obj W.zeroSlice).Obj,
      Function.Bijective ((hoCat.map ψ).map : (hoCat.mk p ⟶ hoCat.mk q) → _) := by
    refine fun p q => ⟨fun g₁ g₂ hg => ?_, fun g => ?_⟩
    · obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hS g₁
      obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hS g₂
      refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((hbij p q).1 ?_))
      exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq hT
        ((hoCat.map_map_homMk ψ a).symm.trans (hg.trans (hoCat.map_map_homMk ψ b)))).trans
          (SSet.mapπ₀_mk _ _).symm)
    · obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hT
        (x := objMap ψ p) (y := objMap ψ q) g
      obtain ⟨u, hu⟩ := (hbij p q).2 (SSet.π₀.mk c)
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
      exact ⟨hoCat.homMk a, (hoCat.map_map_homMk ψ a).trans
        (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans hu)))⟩
  refine { faithful := ⟨fun {x y} a b hab => ?_⟩, full := ⟨fun {x y} g => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · refine InducedCategory.hom_ext ((hmap _ _).1 ?_)
    have := congrArg InducedCategory.Hom.hom hab
    simpa [componentMap, ψ, cancel_epi, cancel_mono] using this
  · obtain ⟨a, ha⟩ := (hmap (W.objZero x) (W.objZero y)).2
      (eqToHom (hoCat_map_zeroSliceHom_obj φ x) ≫ g.hom ≫
        eqToHom (hoCat_map_zeroSliceHom_obj φ y).symm)
    refine ⟨InducedCategory.homMk a, InducedCategory.hom_ext ?_⟩
    refine (show eqToHom _ ≫ (hoCat.map ψ).map a ≫ eqToHom _ = g.hom from ?_)
    rw [ha]
    exact eqToHom_conj_cancel _ _ _
  · obtain ⟨c, hc⟩ := (h (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk v)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    have : SSet.KanComplex (V.obj (op (zeroIndex (n + 1)))) := hV.1.kanComplex_obj 0 _
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans hc)
    obtain ⟨i⟩ := hoCat.nonempty_iso_of_edge (X := ofSimplicial.obj V.zeroSlice)
      (e.map (V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
    exact ⟨x, ⟨InducedCategory.isoMk i⟩⟩

/-- The functor to the product of the categories of components given by the projections of a
levelwise product is an equivalence. -/
theorem isEquivalence_prod'_componentMap_fst_snd {A B : NUpleSimplicialSpace.{u} (n + 1)}
    (hA : IsNFoldSegal A) (hB : IsNFoldSegal B) :
    ((componentMap (fst A B)).prod' (componentMap (snd A B))).IsEquivalence := by
  have hAB := isNFoldSegal_tensor hA hB
  let S := ofSimplicial.obj (A ⊗ B).zeroSlice
  let p : S ⟶ ofSimplicial.obj A.zeroSlice := ofSimplicial.map (zeroSliceHom (fst A B))
  let q : S ⟶ ofSimplicial.obj B.zeroSlice := ofSimplicial.map (zeroSliceHom (snd A B))
  have hpq : ∀ k, IsIso (lift (p.app k) (q.app k)) := fun k =>
    isIso_lift_fst_snd_app A B _
  have hS : IsSegalSpace S.zeroSlice :=
    isSegalSpace_zeroSlice_of_isNFoldSegal (W := (A ⊗ B)) hAB
  have hSA : IsSegalSpace (ofSimplicial.obj A.zeroSlice).zeroSlice :=
    isSegalSpace_zeroSlice_of_isNFoldSegal (W := A) hA
  have hSB : IsSegalSpace (ofSimplicial.obj B.zeroSlice).zeroSlice :=
    isSegalSpace_zeroSlice_of_isNFoldSegal (W := B) hB
  refine { faithful := ⟨fun {x y} a b hab => ?_⟩, full := ⟨fun {x y} g => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · refine InducedCategory.hom_ext ?_
    have h₁ : (hoCat.map p).map a.hom = (hoCat.map p).map b.hom := by
      have := congrArg (fun t => t.1.hom) hab
      simpa [componentMap, p, cancel_epi, cancel_mono] using this
    have h₂ : (hoCat.map q).map a.hom = (hoCat.map q).map b.hom := by
      have := congrArg (fun t => t.2.hom) hab
      simpa [componentMap, q, cancel_epi, cancel_mono] using this
    obtain ⟨s, hs⟩ := hoCat.exists_homMk_eq hS a.hom
    obtain ⟨t, ht⟩ := hoCat.exists_homMk_eq hS b.hom
    rw [← hs, ← ht] at h₁ h₂ ⊢
    have e₁ := hoCat.π₀_mk_eq_of_homMk_eq hSA
      ((hoCat.map_map_homMk p s).symm.trans (h₁.trans (hoCat.map_map_homMk p t)))
    have e₂ := hoCat.π₀_mk_eq_of_homMk_eq hSB
      ((hoCat.map_map_homMk q s).symm.trans (h₂.trans (hoCat.map_map_homMk q t)))
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
    have := isIso_lift_homSpaceMap_app p q hpq ((A ⊗ B).objZero x) ((A ⊗ B).objZero y)
      (op (zeroIndex 0))
    refine ((isWeakEquivalence_of_isIso (lift ((homSpaceMap p _ _).app (op (zeroIndex 0)))
      ((homSpaceMap q _ _).app (op (zeroIndex 0))))).bijective_mapπ₀).1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    exact π₀_mk_prod_eq e₁ e₂
  · obtain ⟨c₁, hc₁⟩ := hoCat.exists_homMk_eq hSA
      (x := objMap p ((A ⊗ B).objZero x)) (y := objMap p ((A ⊗ B).objZero y))
      (eqToHom (hoCat_map_zeroSliceHom_obj (fst A B) x) ≫ g.1.hom ≫
        eqToHom (hoCat_map_zeroSliceHom_obj (fst A B) y).symm)
    obtain ⟨c₂, hc₂⟩ := hoCat.exists_homMk_eq hSB
      (x := objMap q ((A ⊗ B).objZero x)) (y := objMap q ((A ⊗ B).objZero y))
      (eqToHom (hoCat_map_zeroSliceHom_obj (snd A B) x) ≫ g.2.hom ≫
        eqToHom (hoCat_map_zeroSliceHom_obj (snd A B) y).symm)
    obtain ⟨s, hs₁, hs₂⟩ := exists_objMap_eq_of_isIso_lift
      (homSpaceMap p ((A ⊗ B).objZero x) ((A ⊗ B).objZero y))
      (homSpaceMap q ((A ⊗ B).objZero x) ((A ⊗ B).objZero y))
      (isIso_lift_homSpaceMap_app p q hpq _ _ _) c₁ c₂
    refine ⟨InducedCategory.homMk (hoCat.homMk s), ?_⟩
    have k₁ : (hoCat.map p).map (hoCat.homMk s) = _ :=
      ((hoCat.map_map_homMk p s).trans (congrArg hoCat.homMk hs₁)).trans hc₁
    have k₂ : (hoCat.map q).map (hoCat.homMk s) = _ :=
      ((hoCat.map_map_homMk q s).trans (congrArg hoCat.homMk hs₂)).trans hc₂
    refine Prod.ext (InducedCategory.hom_ext ?_) (InducedCategory.hom_ext ?_)
    · refine (show eqToHom _ ≫ (hoCat.map p).map (hoCat.homMk s) ≫ eqToHom _ = g.1.hom from ?_)
      rw [k₁]
      exact eqToHom_conj_cancel _ _ _
    · refine (show eqToHom _ ≫ (hoCat.map q).map (hoCat.homMk s) ≫ eqToHom _ = g.2.hom from ?_)
      rw [k₂]
      exact eqToHom_conj_cancel _ _ _
  · obtain ⟨c, hc₁, hc₂⟩ := exists_objMap_eq_of_isIso_lift (fst A B) (snd A B)
      (isIso_lift_fst_snd_app A B _) v.1 v.2
    exact ⟨c, ⟨eqToIso (Prod.ext hc₁ hc₂)⟩⟩

/-- In the category of components of the constant point any two morphisms agree and some morphism
joins any two objects. -/
theorem componentHom_point {f g : ComponentCat ((Functor.const (Fin (n + 1) →
    SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))} : Subsingleton (f ⟶ g) ∧ Nonempty (f ⟶ g) := by
  let P : NUpleSimplicialSpace.{u} (n + 1) :=
    (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0]
  have hP : IsNFoldSegal P :=
    isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have hs : ∀ x y : P.Obj, x = y := fun x y =>
    SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain rfl : f = g := hs f g
  refine ⟨⟨fun a b => ?_⟩, ⟨𝟙 f⟩⟩
  obtain ⟨a, rfl⟩ := (componentHomEquiv hP f f).surjective a
  obtain ⟨b, rfl⟩ := (componentHomEquiv hP f f).surjective b
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  refine congrArg _ (congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_))
  have hPP : Limits.IsTerminal ((Δ[0] : SSet.{u}) ⊗ Δ[0]) :=
    Limits.IsTerminal.ofUniqueHom
      (fun K => lift (SSet.stdSimplex.isTerminalObj₀.from K)
        (SSet.stdSimplex.isTerminalObj₀.from K))
      fun K m => CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ((pathSpace.isTerminal hPP).hom_ext _ _)

/-- In the category of components of a levelwise weakly contractible fold Segal space any two
morphisms agree and some morphism joins any two objects. -/
theorem componentHom_of_toPoint (hW : IsNFoldSegal W)
    (h : ∀ k, IsWeakEquivalence ((toPoint W).app k)) (f g : ComponentCat W) :
    Subsingleton (f ⟶ g) ∧ Nonempty (f ⟶ g) := by
  have := isEquivalence_componentMap hW
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) (toPoint W) h
  obtain ⟨hs, ⟨a⟩⟩ := componentHom_point (f := (componentMap (toPoint W)).obj f)
    (g := (componentMap (toPoint W)).obj g)
  exact ⟨⟨fun u v => (componentMap (toPoint W)).map_injective (hs.elim _ _)⟩,
    ⟨(componentMap (toPoint W)).preimage a⟩⟩

/-- A levelwise weak equivalence into a product of fold Segal spaces induces an equivalence into
the product of the categories of components. -/
theorem isEquivalence_prod'_componentMap {A B : NUpleSimplicialSpace.{u} (n + 1)}
    (hW : IsNFoldSegal W) (hA : IsNFoldSegal A) (hB : IsNFoldSegal B) (p : W ⟶ A) (q : W ⟶ B)
    (h : ∀ k, IsWeakEquivalence (lift (p.app k) (q.app k))) :
    ((componentMap p).prod' (componentMap q)).IsEquivalence := by
  have := isEquivalence_componentMap hW (isNFoldSegal_tensor hA hB) (lift p q) h
  have := isEquivalence_prod'_componentMap_fst_snd hA hB
  have e : (componentMap p).prod' (componentMap q) = componentMap (lift p q) ⋙
      (componentMap (fst A B)).prod' (componentMap (snd A B)) := by
    conv_lhs =>
      rw [← lift_fst p q, componentMap_comp]; arg 2; rw [← lift_snd p q, componentMap_comp]
    rfl
  rw [e]
  infer_instance

end NUpleSimplicialSpace

end HigherCat
