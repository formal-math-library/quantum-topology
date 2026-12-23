import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.PrLDuality.AdjointCategory
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Adjoint pairs are determined by their right adjoints

Families of functors with invertible edges are the maps to a union of components of the core of
functors.  If every family of right adjoints is part of an adjoint family, the projection of
adjoint pairs to their right adjoints has a section; if any two such adjoint families have
homotopic left adjoints, and the projection to left adjoints lifts against monomorphisms, the
projection to right adjoints is a weak equivalence, hence lifts against monomorphisms when it is a
Kan fibration.

## Main results

* `InfinityCat.AdjointObj.isWeakEquivalence_rightMap`.
* `InfinityCat.AdjointObj.rlp_monomorphisms_rightMap_of_fibration`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.6.2.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace InfinityCat

open TwoCells (funSimplex funSimplex_injective exists_funSimplex_eq)

section

variable {C D K K' : SSet.{u}} [Quasicategory D] {P : (C ⟶ D) → Prop}

/-- The map to a union of components of the core of functors of a family. -/
noncomputable def toComponentsUnion (F : C ⊗ K ⟶ D) (hF : IsInvertibleFamily F)
    (hP : ∀ k, P (memberAt F k)) :
    K ⟶ ((core (sHom C D) ⊓ fullSubcomplex (sHom C D) {v | P ((homEquiv' C D).symm v)} :
      (sHom C D).Subcomplex) : SSet.{u}) where
  app d := ↾fun b => ⟨funSimplex (n := d.unop.len) ((C ◁ SSet.yonedaEquiv.symm b) ≫ F),
    (funSimplex_mem_inf_iff P _).2 ⟨isInvertibleFamily_restrict hF _, fun k => by
      rw [memberAt_restrict]
      exact hP _⟩⟩
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_
    refine Eq.trans ?_ (map_funSimplex φ.unop _).symm
    refine congrArg funSimplex ?_
    rw [← whiskerLeft_comp_assoc, map_comp_symm φ b]
    rfl

/-- The maps of two equal families are equal. -/
theorem toComponentsUnion_congr {F F' : C ⊗ K ⟶ D} (h : F = F') {hF : IsInvertibleFamily F}
    {hP : ∀ k, P (memberAt F k)} {hF' : IsInvertibleFamily F'} {hP' : ∀ k, P (memberAt F' k)} :
    toComponentsUnion F hF hP = toComponentsUnion F' hF' hP' := by
  subst h
  rfl

/-- The map of a restricted family is the composite. -/
theorem comp_toComponentsUnion (φ : K' ⟶ K) {F : C ⊗ K ⟶ D} {hF : IsInvertibleFamily F}
    {hP : ∀ k, P (memberAt F k)} {F' : C ⊗ K' ⟶ D} (h : (C ◁ φ) ≫ F = F')
    {hF' : IsInvertibleFamily F'} {hP' : ∀ k, P (memberAt F' k)} :
    φ ≫ toComponentsUnion F hF hP = toComponentsUnion F' hF' hP' := by
  subst h
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_)
  refine congrArg funSimplex ?_
  rw [← whiskerLeft_comp_assoc, SSet.yonedaEquiv_symm_comp]
  rfl

/-- A family is determined by its map. -/
theorem eq_of_toComponentsUnion_eq {F F' : C ⊗ K ⟶ D} {hF : IsInvertibleFamily F}
    {hP : ∀ k, P (memberAt F k)} {hF' : IsInvertibleFamily F'} {hP' : ∀ k, P (memberAt F' k)}
    (h : toComponentsUnion F hF hP = toComponentsUnion F' hF' hP') : F = F' := by
  refine family_ext_simplices fun d b => funSimplex_injective (n := d.unop.len) ?_
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d) b
  exact congrArg Subtype.val h'

/-- Every map to a union of components of the core of functors is the map of a family. -/
theorem exists_toComponentsUnion_eq
    (θ : K ⟶ ((core (sHom C D) ⊓ fullSubcomplex (sHom C D) {v | P ((homEquiv' C D).symm v)} :
      (sHom C D).Subcomplex) : SSet.{u})) :
    ∃ (F : C ⊗ K ⟶ D) (hF : IsInvertibleFamily F) (hP : ∀ k, P (memberAt F k)),
      toComponentsUnion F hF hP = θ := by
  choose f hf using fun (d : SimplexCategoryᵒᵖ) (b : K.obj d) =>
    exists_funSimplex_eq (n := d.unop.len) (θ.app d b).1
  obtain ⟨F, hFf⟩ := exists_family_of_simplices (fun d b => f d b) fun d d' φ b => by
    refine funSimplex_injective ?_
    rw [← map_funSimplex, hf, hf]
    exact congrArg Subtype.val (NatTrans.naturality_apply θ φ b)
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (b : K.obj d),
      IsInvertibleFamily (f d b) ∧ ∀ k, P (memberAt (f d b) k) := fun d b =>
    (funSimplex_mem_inf_iff P _).1 (by rw [hf]; exact (θ.app d b).2)
  refine ⟨F, fun c e => ?_, fun k => ?_, ?_⟩
  · have h := (hmem (op ⦋1⦌) e).1 c (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rw [← hFf] at h
    exact (congrArg (fun y => F.app _ (C.map _ c, y)) (app_top (op ⦋1⦌) e)) ▸ h
  · have h := (hmem (op ⦋0⦌) k).2 (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rw [← hFf, memberAt_restrict, app_top] at h
    exact h
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_)
    exact (congrArg funSimplex (hFf d b)).trans (hf d b)

end

namespace AdjointObj

variable {X Y : PresentableObj.{w, u}} {K : SSet.{u}}

/-- The left projection of the map of an adjoint family is the map of its left adjoints. -/
theorem toMap_leftMap (a : AdjointFamily X Y K) :
    a.toMap ≫ leftMap.{w, u} X Y = toComponentsUnion a.left a.left_invertible a.left_cocontinuous :=
  rfl

/-- The right projection of the map of an adjoint family is the map of its right adjoints. -/
theorem toMap_rightMap (a : AdjointFamily X Y K) :
    a.toMap ≫ rightMap.{w, u} X Y =
      toComponentsUnion a.right a.right_invertible a.right_isRightMap :=
  rfl

/-- The projection to right adjoints is a weak equivalence when families of right adjoints are
part of adjoint families, with left adjoints unique up to homotopy, and the projection to left
adjoints lifts against monomorphisms. -/
theorem isWeakEquivalence_rightMap
    (hL : (MorphismProperty.monomorphisms SSet.{u}).rlp (leftMap.{w, u} X Y))
    (hex : ∀ (L : SSet.{u}) (G : Y.carrier ⊗ L ⟶ X.carrier), IsInvertibleFamily G →
      (∀ k, IsRightMap.{w} (memberAt G k)) → ∃ a : AdjointFamily X Y L, a.right = G)
    (huniq : ∀ (L : SSet.{u}) (a b : AdjointFamily X Y L), a.right = b.right →
      ∃ F : X.carrier ⊗ (L ⊗ Δ[1]) ⟶ Y.carrier, IsInvertibleFamily F ∧
        (∀ k, PreservesSmallColimits.{w} (memberAt F k)) ∧
        (X.carrier ◁ ι₀) ≫ F = a.left ∧ (X.carrier ◁ ι₁) ≫ F = b.left) :
    HigherCat.IsWeakEquivalence (rightMap.{w, u} X Y) := by
  obtain ⟨G, hG, hGr, hGid⟩ := exists_toComponentsUnion_eq (𝟙 (PresentableObjR.mappingSpace.{w, u} Y X :
    SSet.{u}))
  obtain ⟨a, ha⟩ := hex _ G hG hGr
  have hs : a.toMap ≫ rightMap X Y = 𝟙 _ := by
    rw [toMap_rightMap, toComponentsUnion_congr ha (hF' := hG) (hP' := hGr)]
    exact hGid
  obtain ⟨b, hb⟩ := AdjointFamily.exists_toMap_eq (𝟙 (adjointSpace.{w, u} X Y))
  let c := a.restrict (rightMap X Y)
  have hc : c.toMap = rightMap X Y ≫ a.toMap := AdjointFamily.toMap_restrict a _
  have hright : b.right = c.right := by
    refine eq_of_toComponentsUnion_eq ((toMap_rightMap b).symm.trans
      (Eq.trans ?_ (toMap_rightMap c)))
    rw [hb, hc, Category.assoc, hs, Category.id_comp, Category.comp_id]
  obtain ⟨F, hF, hFc, hF₀, hF₁⟩ := huniq _ b c hright
  let H : adjointSpace.{w, u} X Y ⊗ Δ[1] ⟶ (PresentableObj.mappingSpace.{w, u} X Y : SSet.{u}) :=
    toComponentsUnion F hF hFc
  have hH₀ : ι₀ ≫ H = leftMap X Y := by
    refine (comp_toComponentsUnion ι₀ hF₀).trans ((toMap_leftMap b).symm.trans ?_)
    rw [hb, Category.id_comp]
  have hH₁ : ι₁ ≫ H = (rightMap X Y ≫ a.toMap) ≫ leftMap X Y := by
    refine (comp_toComponentsUnion ι₁ hF₁).trans ((toMap_leftMap c).symm.trans ?_)
    rw [hc]
  have hl := HigherCat.isWeakEquivalence_of_rlp_monomorphisms hL
  have hq : HigherCat.IsWeakEquivalence (rightMap X Y ≫ a.toMap) :=
    hl.of_comp_right (hl.of_homotopyClass_eq (Quot.sound
      ⟨{ h := H
         h₀ := hH₀
         h₁ := hH₁
         rel := by
           ext _ ⟨⟨_, hx⟩, _⟩
           simp at hx }⟩))
  let h : RetractArrow (rightMap X Y) (rightMap X Y ≫ a.toMap) :=
    { i := Arrow.homMk (𝟙 _) a.toMap (Category.id_comp _)
      r := Arrow.homMk (𝟙 _) (rightMap X Y) (by
        change 𝟙 _ ≫ rightMap X Y = (rightMap X Y ≫ a.toMap) ≫ rightMap X Y
        rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
      retract := by
        ext1
        · exact Category.id_comp _
        · exact hs }
  exact HigherCat.IsWeakEquivalence.of_retractArrow h hq

/-- The projection to right adjoints lifts against monomorphisms when it is a Kan fibration,
families of right adjoints are part of adjoint families, with left adjoints unique up to homotopy,
and the projection to left adjoints lifts against monomorphisms. -/
theorem rlp_monomorphisms_rightMap_of_fibration
    (hL : (MorphismProperty.monomorphisms SSet.{u}).rlp (leftMap.{w, u} X Y))
    [Fibration (rightMap.{w, u} X Y)]
    (hex : ∀ (L : SSet.{u}) (G : Y.carrier ⊗ L ⟶ X.carrier), IsInvertibleFamily G →
      (∀ k, IsRightMap.{w} (memberAt G k)) → ∃ a : AdjointFamily X Y L, a.right = G)
    (huniq : ∀ (L : SSet.{u}) (a b : AdjointFamily X Y L), a.right = b.right →
      ∃ F : X.carrier ⊗ (L ⊗ Δ[1]) ⟶ Y.carrier, IsInvertibleFamily F ∧
        (∀ k, PreservesSmallColimits.{w} (memberAt F k)) ∧
        (X.carrier ◁ ι₀) ≫ F = a.left ∧ (X.carrier ◁ ι₁) ≫ F = b.left) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (rightMap.{w, u} X Y) :=
  TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (isWeakEquivalence_rightMap hL hex huniq)

end AdjointObj

end InfinityCat
