/-
Full sub-diagrams keep the arrows between their arrows.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Higher arrows of a union of path components

* `HigherFusion.FullSub.isWeakEquivalence_homSpace_homSpace`: a map of multiple simplicial spaces
  that is, level by level, an inclusion of path components, and contains each cell with both its
  ends in the second direction in it, is a weak equivalence on the 2-morphisms between two
  1-morphisms.
* `HigherFusion.FullSub.isWeakEquivalence_ι_twoHom`: so a sub-functor on classes of objects and
  of 1-morphisms closed under paths keeps all 2-morphisms and 3-morphisms between them.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLow.DualLink

noncomputable section

namespace HigherFusion.FullSub

universe u

variable {n : ℕ}

/-- A vertex of a homotopy fibre product whose projections lie in the components of inclusions
of path components lies in those of the homotopy fibre product. -/
theorem mem_range_hoPullback_map {X Y Z X' Y' Z' : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z}
    {p' : X' ⟶ Z'} {q' : Y' ⟶ Z'} {iX : X' ⟶ X} {iY : Y' ⟶ Y} {iZ : Z' ⟶ Z}
    {ef : p' ≫ iZ = iX ≫ p} {eg : q' ≫ iZ = iY ≫ q} (hX : IsComponentInclusion iX)
    (hY : IsComponentInclusion iY) (hZ : IsComponentInclusion iZ) (z : (hoPullback p q) _⦋0⦌)
    (h₁ : (hoPullback.fst p q).app (op ⦋0⦌) z ∈ Set.range (iX.app (op ⦋0⦌)))
    (h₂ : (hoPullback.snd p q).app (op ⦋0⦌) z ∈ Set.range (iY.app (op ⦋0⦌))) :
    z ∈ Set.range ((hoPullback.map iX iY iZ ef eg).app (op ⦋0⦌)) := by
  have hv : ∀ {W : SSet.{u}} (r : hoPullback p q ⟶ W) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
      (SSet.yonedaEquiv.symm z ≫ r).app (op ⦋0⦌) t = r.app (op ⦋0⦌) z := fun r t => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, const_app_vertex]
  obtain ⟨ψ, hψ⟩ := hX.exists_lift_hoPullback hY hZ ef eg (SSet.yonedaEquiv.symm z)
    (fun t => hv _ t ▸ h₁) (fun t => hv _ t ▸ h₂)
  exact ⟨SSet.yonedaEquiv ψ, (SSet.yonedaEquiv_comp ψ _).symm.trans
    ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))⟩

/-- A levelwise inclusion of path components induces one on the spaces of arrows. -/
theorem isComponentInclusion_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap f x = y) (hx' : objMap f x' = y')
    (hf : ∀ M, IsComponentInclusion (f.app M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion ((homSpaceMapOfEq f hx hx').app K) := by
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  exact (hf _).hoPullback_map (.of_isIso (𝟙 _)) ((hf _).tensorHom (hf _)) _ _

section Arrows

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x x' : X.Obj} {y y' : Y.Obj}
  (hx : objMap f x = y) (hx' : objMap f x' = y') (hf : ∀ M, IsComponentInclusion (f.app M))
  (K : (Fin n → SimplexCategory)ᵒᵖ)
  (hmem : ∀ z : ((Y.curry _⦋1⦌).obj K) _⦋0⦌,
    (∀ j : Fin 2, ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K).app (op ⦋0⦌) z ∈
      Set.range ((((curryMap f).app (op ⦋0⦌)).app K).app (op ⦋0⦌))) →
    z ∈ Set.range ((((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌)))
include hf hmem

/-- A levelwise inclusion of path components that contains the arrows with both ends in it is an
isomorphism on spaces of arrows. -/
theorem isIso_homSpaceMapOfEq : IsIso ((homSpaceMapOfEq f hx hx').app K) := by
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  generalize_proofs h₁ h₂
  exact (hf _).isIso_hoPullback_map (.of_isIso (𝟙 _)) ((hf _).tensorHom (hf _)) h₁ h₂
    (fun p => ⟨p, rfl⟩) fun z ⟨⟨a, b⟩, h⟩ => hmem z (Fin.forall_fin_two.2
      ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩)

/-- A levelwise inclusion of path components that contains the arrows with both ends in it is a
weak equivalence on spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMapOfEq :
    IsWeakEquivalence ((homSpaceMapOfEq f hx hx').app K) :=
  have := isIso_homSpaceMapOfEq f hx hx' hf K hmem
  isWeakEquivalence_of_isIso _

end Arrows

/-- A levelwise inclusion of path components containing the cells with both ends in the second
direction in it is a weak equivalence on the 2-morphisms between two 1-morphisms. -/
theorem isWeakEquivalence_homSpace_homSpace {X Y : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    (f : X ⟶ Y) {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap f x = y) (hx' : objMap f x' = y')
    {k k' : (X.homSpace x x').Obj} {l l' : (Y.homSpace y y').Obj}
    (hk : objMap (homSpaceMapOfEq f hx hx') k = l) (hk' : objMap (homSpaceMapOfEq f hx hx') k' = l')
    (hf : ∀ M, IsComponentInclusion (f.app M)) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (hmem : ∀ z : (((Y.curry _⦋1⦌).curry _⦋1⦌).obj K) _⦋0⦌,
      (∀ j : Fin 2,
        (((Y.curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K).app (op ⦋0⦌) z ∈
          Set.range ((((curryMap ((curryMap f).app (op ⦋1⦌))).app (op ⦋0⦌)).app K).app
            (op ⦋0⦌))) →
      z ∈ Set.range ((((curryMap ((curryMap f).app (op ⦋1⦌))).app (op ⦋1⦌)).app K).app
        (op ⦋0⦌))) :
    IsWeakEquivalence ((homSpaceMapOfEq (homSpaceMapOfEq f hx hx') hk hk').app K) := by
  refine isWeakEquivalence_homSpaceMapOfEq _ hk hk'
    (isComponentInclusion_homSpaceMapOfEq f hx hx' hf) K fun z hz => ?_
  let πX : X.homSpace x x' ⟶ X.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  let πY : Y.homSpace y y' ⟶ Y.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  obtain ⟨a, ha⟩ := hmem (((πY.app _).app (op ⦋0⦌)) z) fun j => by
    obtain ⟨b, hb⟩ := hz j
    refine ⟨(πX.app _).app (op ⦋0⦌) b, ?_⟩
    refine (congrArg (fun r => (r.app _).app (op ⦋0⦌) b)
      (homSpaceMapOfEq_comp_fst f hx hx')).symm.trans ?_
    refine (congrArg ((πY.app _).app (op ⦋0⦌)) hb).trans ?_
    exact congrArg (fun r => r.app (op ⦋0⦌) z)
      (πY.naturality ((consFunctor n).op.map ((prodOpEquiv SimplexCategory).inverse.map
        (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (𝟙 K)))))
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map, curryMap]
  generalize_proofs p₁ p₂ p₃
  exact mem_range_hoPullback_map (ef := p₁ _) (eg := p₂ _) (hf _) (.of_isIso (𝟙 _))
    ((hf _).tensorHom (hf _)) z ⟨a, ha⟩ ⟨_, rfl⟩

section Sub

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) (p : Set (A.obj (1 : ℕ)).Obj)
  (q : Set ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj)

/-- A sub-functor on classes closed under paths includes path components, level by level. -/
theorem isComponentInclusion_ι (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p)
    (hq : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ q → b ∈ q) (m : SegalGamma)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : IsComponentInclusion
        (((subGamma.ι A p q).app m).app K) where
  injective _ := Subtype.val_injective
  mem_range := by
    rintro l s v ⟨⟨a, ha⟩, rfl : a = _⟩
    refine ⟨⟨s, fun g w => ?_⟩, rfl⟩
    have hw : SSet.π₀.mk (((A.obj m).obj K).map v.op s) =
        SSet.π₀.mk (((A.obj m).obj K).map w s) := by
      obtain ⟨i, hi⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋l⦌ i :=
        ⟨_, SimplexCategory.eq_const_of_zero v⟩
      obtain ⟨i', hi'⟩ : ∃ i', w.unop = SimplexCategory.const ⦋0⦌ ⦋l⦌ i' :=
        ⟨_, SimplexCategory.eq_const_of_zero w.unop⟩
      rw [hi, ← w.op_unop, hi']
      exact π₀_mk_vertex_eq s i i'
    have h := ha g (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at h
    exact ⟨fun φ => hp _ _ (congrArg
        (SSet.mapπ₀ ((A.obj m).map φ ≫ (A.map g).app _)) hw) (h.1 φ),
      fun φ => hq _ _ (congrArg
        (SSet.mapπ₀ ((A.obj m).map φ ≫ (A.map g).app _)) hw) (h.2 φ)⟩

/-- A vertex whose two ends in the second direction belong to the sub-functor belongs to it: the
objects and the 1-morphisms under it lie under one of its ends. -/
theorem mem_range_ι_of_ends (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (z : (((((A.obj m).curry _⦋1⦌).curry _⦋1⦌)).obj K) _⦋0⦌)
    (hz : ∀ j : Fin 2,
      ((((A.obj m).curry _⦋1⦌).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K).app
          (op ⦋0⦌) z ∈
        Set.range ((((curryMap ((curryMap ((subGamma.ι A p q).app m)).app (op ⦋1⦌))).app
          (op ⦋0⦌)).app K).app (op ⦋0⦌))) :
    z ∈ Set.range ((((curryMap ((curryMap ((subGamma.ι A p q).app m)).app (op ⦋1⦌))).app
      (op ⦋1⦌)).app K).app (op ⦋0⦌)) := by
  let K₁ : Fin 3 → SimplexCategory :=
    (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K.unop))
  let K₀ : Fin 3 → SimplexCategory :=
    (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, K.unop))
  let d (j : Fin 2) : K₀ ⟶ K₁ := (consFunctor 2).map ((𝟙 _,
    (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 _) :
      (⦋0⦌, K.unop) ⟶ (⦋1⦌, K.unop))) :
    (⦋1⦌, (consFunctor 1).obj (⦋0⦌, K.unop)) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K.unop)))
  have hd : ∀ j, ((A.obj m).map (d j).op).app (op ⦋0⦌) z ∈
      (subGammaLevel A p q m (op K₀)).obj (op ⦋0⦌) := fun j => by
    obtain ⟨a, ha⟩ := hz j
    exact (show a.1 = ((A.obj m).map (d j).op).app (op ⦋0⦌) z from ha) ▸ a.2
  have key : ∀ {L : Fin 3 → SimplexCategory} (φ : L ⟶ K₁) (_ : L 1 = ⦋0⦌),
      ∃ (j : Fin 2) (φ' : L ⟶ K₀), φ = φ' ≫ d j := by
    intro L φ hL
    refine ⟨((eqToHom hL.symm ≫ φ 1).toOrderHom 0 : Fin 2), fun i => match i with
      | ⟨0, _⟩ => φ 0
      | ⟨1, _⟩ => eqToHom hL
      | ⟨2, _⟩ => φ 2, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => exact (Category.comp_id (φ 0)).symm
    | ⟨1, _⟩ =>
      refine (cancel_epi (eqToHom hL.symm)).1 ?_
      exact SimplexCategory.eq_const_of_zero _
    | ⟨2, _⟩ => exact (Category.comp_id (φ 2)).symm
  refine ⟨⟨z, fun g v => ?_⟩, rfl⟩
  obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  simp only [CategoryTheory.Functor.map_id]
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  all_goals
    obtain ⟨j, φ', hφ⟩ := key φ.unop rfl
    obtain rfl : φ = (d j).op ≫ φ'.op := Quiver.Hom.unop_inj hφ
    have h := hd j g (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, types_id_apply] at h
    simp only [Functor.map_comp, NatTrans.comp_app, types_comp_apply]
  · exact h.1 φ'.op
  · exact h.2 φ'.op

/-- A sub-functor on classes closed under paths keeps all 2-morphisms between two of its
1-morphisms, with their 3-morphisms. -/
theorem isWeakEquivalence_ι_twoHom (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p)
    (hq : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ q → b ∈ q) {m : SegalGamma}
    {x x' : ((subGamma A p q).obj m).Obj} {y y' : (A.obj m).Obj}
    (hx : objMap ((subGamma.ι A p q).app m) x = y) (hx' : objMap ((subGamma.ι A p q).app m) x' = y')
    {k k' : (((subGamma A p q).obj m).homSpace x x').Obj} {l l' : ((A.obj m).homSpace y y').Obj}
    (hk : objMap (homSpaceMapOfEq ((subGamma.ι A p q).app m) hx hx') k = l)
    (hk' : objMap (homSpaceMapOfEq ((subGamma.ι A p q).app m) hx hx') k' = l')
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      ((homSpaceMapOfEq (homSpaceMapOfEq ((subGamma.ι A p q).app m) hx hx') hk hk').app K) :=
  isWeakEquivalence_homSpace_homSpace (n := 1) _ hx hx' hk hk'
    (isComponentInclusion_ι A p q hp hq m) K (mem_range_ι_of_ends A p q m K)

end Sub

end HigherFusion.FullSub
