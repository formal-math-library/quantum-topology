import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Composition on the homotopy categories of spaces of arrows

* `isEquivalence_hoCatPair`: the homotopy category of a product of two Segal spaces is the product
  of their homotopy categories.
* `isEquivalence_prod'_map`: two maps that are levelwise an equivalence to pairs give the homotopy
  category of pairs.
* `isEquivalence_witnessPair`: in a complete 2-fold Segal space composition witnesses have the
  homotopy category of pairs of composable arrows.
* `compositionFunctor`: Composition of arrows, as a functor of the two arrows.
* `exists_pathUple_obj`: Equivalent objects of a complete fold Segal space are the ends of a path
  of objects.
* `isEquivalence_hoCat_map_homSpaceMapOfEq_ev`: Evaluation of paths at an end is an equivalence on
  arrows.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FusionFieldTheory.Core

open _root_.HigherCat HigherCat NUpleSimplicialSpace

/-- The pair of functors that the two projections of a product induce on homotopy categories. -/
noncomputable abbrev hoCatPair {n : ℕ} (Y Z : NUpleSimplicialSpace.{u} (n + 1)) :
    hoCat (Y ⊗ Z) ⥤ hoCat Y × hoCat Z :=
  (hoCat.map (fst Y Z)).prod' (hoCat.map (snd Y Z))

/-- The homotopy category of a product of two Segal spaces is the product of their homotopy
categories. -/
theorem isEquivalence_hoCatPair {n : ℕ} {Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) : (hoCatPair Y Z).IsEquivalence := by
  have hS : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal W → IsSegalSpace W.zeroSlice :=
    fun {W} h => h.isSegalSpace_zeroSlice
  have hP := hS (isNFoldSegal_tensor hY hZ)
  have hcone : ∀ x y : (Y ⊗ Z).Obj, IsIso (lift ((homSpaceMap (fst Y Z) x y).app
      (op (zeroIndex n))) ((homSpaceMap (snd Y Z) x y).app (op (zeroIndex n)))) := fun x y =>
    isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app Y Z) x y _
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun v => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hP g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hP g₂
    have h₁ := (HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal hY _ _).1
      ((hoCat.map_map_homMk _ a).symm.trans
        ((congrArg Prod.fst hg).trans (hoCat.map_map_homMk _ b)))
    have h₂ := (HoCatSanity.hoCat.homMk_eq_iff_of_isNFoldSegal hZ _ _).1
      ((hoCat.map_map_homMk _ a).symm.trans
        ((congrArg Prod.snd hg).trans (hoCat.map_map_homMk _ b)))
    exact hoCat.homMk_congr (Quot.sound (IsEquivalentObj.of_isIso_lift (homSpaceMap (fst Y Z) x y)
      (homSpaceMap (snd Y Z) x y) (fun _ => isIso_lift_homSpaceMap_app _ _
        (isIso_lift_fst_snd_app Y Z) x y _) h₁ h₂))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (hS hY) (x := objMap (fst Y Z) x)
      (y := objMap (fst Y Z) y) φ.1
    obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (hS hZ) (x := objMap (snd Y Z) x)
      (y := objMap (snd Y Z) y) φ.2
    obtain ⟨c, rfl, rfl⟩ := exists_objMap_eq_of_isIso_lift (homSpaceMap (fst Y Z) x y)
      (homSpaceMap (snd Y Z) x y) (hcone x y) a b
    exact ⟨hoCat.homMk c,
      Prod.ext ((hoCat.map_map_homMk _ c).trans ha) ((hoCat.map_map_homMk _ c).trans hb)⟩
  · obtain ⟨y, hy⟩ := hoCat.mk_bijective.2 v.1
    obtain ⟨z, hz⟩ := hoCat.mk_bijective.2 v.2
    obtain ⟨c, h₁, h₂⟩ := exists_objMap_eq_of_isIso_lift (fst Y Z) (snd Y Z)
      (isIso_lift_fst_snd_app Y Z _) y z
    exact ⟨hoCat.mk c, ⟨eqToIso (Prod.ext ((congrArg hoCat.mk h₁).trans hy)
      ((congrArg hoCat.mk h₂).trans hz))⟩⟩

/-- Two maps that are levelwise an equivalence to pairs give the homotopy category of pairs. -/
theorem isEquivalence_prod'_map {n : ℕ} {C Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    (hC : IsNFoldSegal C) (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) (φ : C ⟶ Y) (ψ : C ⟶ Z)
    (h : ∀ K, IsWeakEquivalence ((lift φ ψ).app K)) :
    ((hoCat.map φ).prod' (hoCat.map ψ)).IsEquivalence := by
  have kan : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal W →
      ∀ K, SSet.KanComplex (W.obj K) := fun hW K => hW.1.kanComplex_obj (Fin.last _) K.unop
  have := isEquivalence_hoCatPair hY hZ
  have : (hoCat.map (lift φ ψ)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hC (isNFoldSegal_tensor hY hZ) _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kan hC)
        (kan (isNFoldSegal_tensor hY hZ)) h)
  have e : hoCat.map (lift φ ψ) ⋙ hoCatPair Y Z = (hoCat.map φ).prod' (hoCat.map ψ) := by
    have e₁ : hoCat.map (lift φ ψ) ⋙ hoCat.map (fst _ _) = hoCat.map φ := by
      rw [← hoCat.map_comp, lift_fst]
    have e₂ : hoCat.map (lift φ ψ) ⋙ hoCat.map (snd _ _) = hoCat.map ψ := by
      rw [← hoCat.map_comp, lift_snd]
    exact congrArg₂ Functor.prod' e₁ e₂
  rw [← e]
  infer_instance

variable {X : NUpleSimplicialSpace.{u} 2} (f g h : X.Obj)

/-- The two short sides of a composition witness, as a functor to pairs. -/
noncomputable abbrev witnessPair :
    hoCat (X.compSpace f g h) ⥤ hoCat (X.homSpace f g) × hoCat (X.homSpace g h) :=
  (hoCat.map (X.compFirst f g h)).prod' (hoCat.map (X.compSecond f g h))

/-- In a complete 2-fold Segal space the two short sides of composition witnesses are levelwise
an equivalence to pairs of composable arrows. -/
theorem isWeakEquivalence_compEdges_app (hX : IsCompleteNFoldSegal X)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((X.compEdges f g h).app k) := by
  have hS := hX.1.1.isSegalSpace_curry_comp_evaluation k.unop
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  let e := (X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj k) (e f) (e g) (e h))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj k) (e f) (e g) (e h))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj k)
      hS.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

/-- In a complete 2-fold Segal space composition witnesses have the homotopy category of pairs
of composable arrows. -/
theorem isEquivalence_witnessPair (hX : IsCompleteNFoldSegal X) :
    (witnessPair f g h).IsEquivalence := by
  exact isEquivalence_prod'_map (hX.1.compSpace f g h) (hX.1.homSpace f g) (hX.1.homSpace g h) _ _
    fun k => isWeakEquivalence_compEdges_app f g h hX k

variable (hX : IsCompleteNFoldSegal X)

/-- Composition of arrows, as a functor of the two arrows. -/
noncomputable def compositionFunctor :
    hoCat (X.homSpace f g) × hoCat (X.homSpace g h) ⥤ hoCat (X.homSpace f h) :=
  have := isEquivalence_witnessPair f g h hX
  (witnessPair f g h).inv ⋙ hoCat.map (X.compComposite f g h)

/-- The composite of the two short sides of a witness is its long side, naturally. -/
noncomputable def compositionFunctorIso :
    witnessPair f g h ⋙ compositionFunctor f g h hX ≅ hoCat.map (X.compComposite f g h) :=
  have := isEquivalence_witnessPair f g h hX
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (witnessPair f g h).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _

end FusionFieldTheory.Core

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.Core

open _root_.HigherCat HigherCat NUpleSimplicialSpace

variable {n : ℕ}

/-- Equivalent objects of a complete fold Segal space are the ends of a path of objects. -/
theorem exists_pathUple_obj {X : NUpleSimplicialSpace.{u} n} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} (h : IsEquivalentObj X x y) :
    ∃ γ : (pathUple X).Obj,
      objMap (pathUple.ev X 0) γ = x ∧ objMap (pathUple.ev X 1) γ = y := by
  have := hX.2.1 (zeroIndex n)
  obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge x y).2
    (nonempty_edge_of_π₀_mk_eq _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX x y).1 h))
  refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))

/-- The paths in the levels of a complete fold Segal space form a complete fold Segal space. -/
theorem isCompleteNFoldSegal_pathUple {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal (pathUple X) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (pathUple.ev X 0)
    (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0)
    (kanComplex_pathUple fun M => hX.2.1 M.unop) fun M => hX.2.1 M.unop).2 hX

/-- Evaluation of paths at an end gives weak equivalences of the spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMapOfEq_ev {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (i : Fin 2) {γ δ : (pathUple X).Obj} {x y : X.Obj}
    (hγ : objMap (pathUple.ev X i) γ = x) (hδ : objMap (pathUple.ev X i) δ = y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMapOfEq (pathUple.ev X i) hγ hδ).app K) :=
  isWeakEquivalence_homSpaceMapOfEq_app _ hγ hδ (kanComplex_pathUple fun M => hX.2.1 M.unop)
    (fun M => hX.2.1 M.unop) (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) K

/-- A levelwise weak equivalence of complete fold Segal spaces gives equivalences of the
homotopy categories of arrows. -/
theorem isEquivalence_map_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) {f : X ⟶ Y}
    (hf : ∀ M, IsWeakEquivalence (f.app M)) {x x' : X.Obj} {y y' : Y.Obj}
    (hx : objMap f x = y) (hx' : objMap f x' = y') :
    (hoCat.map (homSpaceMapOfEq f hx hx')).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal (isCompleteNFoldSegal_homSpace hX x x').1
    (isCompleteNFoldSegal_homSpace hY y y').1 _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun M => kanComplex_homSpace_obj (fun N => hX.2.1 N.unop) _ _ M)
      (fun M => kanComplex_homSpace_obj (fun N => hY.2.1 N.unop) _ _ M)
      (isWeakEquivalence_homSpaceMapOfEq_app f hx hx' (fun N => hX.2.1 N.unop)
        (fun N => hY.2.1 N.unop) hf))

end FusionFieldTheory.Core

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace FusionFieldTheory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Evaluation of paths at an end is an equivalence on arrows. -/
theorem isEquivalence_hoCat_map_homSpaceMapOfEq_ev (hX : IsCompleteNFoldSegal X) (i : Fin 2)
    {γ δ : (pathUple X).Obj} {x y : X.Obj} (hγ : objMap (pathUple.ev X i) γ = x)
    (hδ : objMap (pathUple.ev X i) δ = y) :
    (hoCat.map (homSpaceMapOfEq (pathUple.ev X i) hγ hδ)).IsEquivalence :=
  Core.isEquivalence_map_homSpaceMapOfEq (Core.isCompleteNFoldSegal_pathUple hX) hX
    (fun M => have := hX.2.1 M.unop; isWeakEquivalence_pathSpace_ev (X.obj M) i) hγ hδ

end FusionFieldTheory

end FurtherTheory.FusionLoops
