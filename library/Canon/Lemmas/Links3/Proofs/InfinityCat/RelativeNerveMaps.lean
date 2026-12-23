import Canon.Lemmas.Links3.InfinityCat.OverMaps
import Canon.Lemmas.Links3.Proofs.InfinityCat.RelativeNerve

/-!
# Functors between relative nerves that preserve coCartesian edges

For diagrams of quasicategories the functors between the relative nerves over the base that preserve
coCartesian edges are the same in the proofs and officially. The proofs take a simplex of the space
of these functors to be a family `F^⊗ × Δ[n] ⟶ G^⊗`, officially it is a simplex of an internal hom
over the base.

## Main definitions

* `Published3.Links.RelativeNerves.functorEquiv`: the simplices correspond.
* `Published3.Links.RelativeNerves.functorSpaceIso`: the spaces of functors are isomorphic.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Published3.Links.RelativeNerves

open Export (RelativeNerveSimplex)
open Export.relativeNerve (proj)
open Canon.RelativeNerve (FunctorSimplex functorSpace)
open InfinityCat (IsCoCartesianEdge)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- The family of maps of official relative nerves of a simplex of the space of functors. -/
def familyMap {n : SimplexCategory} (Φ : FunctorSimplex F G (op n)) :
    Export.relativeNerve F ⊗ SSet.stdSimplex.obj n ⟶ Export.relativeNerve G :=
  (relativeNerveIso F).inv ▷ _ ≫ Φ.hom ≫ (relativeNerveIso G).hom

/-- The family of maps lies over the base. -/
theorem familyMap_proj {n : SimplexCategory} (Φ : FunctorSimplex F G (op n)) :
    familyMap Φ ≫ proj G = fst _ _ ≫ proj F := by
  ext l x
  exact Φ.base_eq l _

/-- The simplex of the space of functors of an official one. -/
def ofFamily (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hG : ∀ i, SSet.Quasicategory (G.obj i))
    {n : SimplexCategory} (w : (SSet.edgePreservingFunctors (proj F) (proj G)
      (IsCoCartesianEdge (proj F)) (IsCoCartesianEdge (proj G))).obj (op n)) :
    FunctorSimplex F G (op n) where
  hom := (relativeNerveIso F).hom ▷ _ ≫ OverMaps.toMap w.1 ≫ (relativeNerveIso G).inv
  base_eq l x := congr($(OverMaps.toMap_comp w.1).app l ((relativeNerveIso F).hom.app l x.1, x.2))
  cocartesian v e he := (isCocartesianEdge_iff hG _).2 <| by
    have h := (OverMaps.mem_edgePreservingFunctors_iff w.1).1 w.2 v _
      ((isCocartesianEdge_iff hF e).1 he)
    convert h using 1
    exact congr($((relativeNerveIso G).inv_hom_id).app _ _)

/-- **Functors that preserve coCartesian edges.** For diagrams of quasicategories the simplices of
the space of functors are those of the official space. -/
def functorEquiv (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hG : ∀ i, SSet.Quasicategory (G.obj i))
    (n : SimplexCategory) : FunctorSimplex F G (op n) ≃
      (SSet.edgePreservingFunctors (proj F) (proj G) (IsCoCartesianEdge (proj F))
        (IsCoCartesianEdge (proj G))).obj (op n) where
  toFun Φ := ⟨(OverMaps.equiv _ _ n).symm ⟨familyMap Φ, familyMap_proj Φ⟩, by
    refine (OverMaps.mem_edgePreservingFunctors_iff _).2 fun v e he => ?_
    have h : OverMaps.toMap ((OverMaps.equiv _ _ n).symm ⟨familyMap Φ, familyMap_proj Φ⟩) =
      familyMap Φ := congrArg Subtype.val ((OverMaps.equiv _ _ n).apply_symm_apply _)
    rw [h]
    refine (isCocartesianEdge_iff hG _).1 (Φ.cocartesian v _ ((isCocartesianEdge_iff hF _).2 ?_))
    convert he using 1
    exact congr($((relativeNerveIso F).inv_hom_id).app _ e)⟩
  invFun := ofFamily hF hG
  left_inv Φ := by
    have h : OverMaps.toMap ((OverMaps.equiv _ _ n).symm ⟨familyMap Φ, familyMap_proj Φ⟩) =
      familyMap Φ := congrArg Subtype.val ((OverMaps.equiv _ _ n).apply_symm_apply _)
    refine FunctorSimplex.ext ?_
    change _ ≫ OverMaps.toMap ((OverMaps.equiv _ _ n).symm ⟨familyMap Φ, familyMap_proj Φ⟩) ≫ _ = _
    rw [h]
    simp [familyMap]
  right_inv w := by
    refine Subtype.ext ((OverMaps.equiv _ _ n).symm_apply_eq.2 (Subtype.ext ?_))
    change familyMap (ofFamily hF hG w) = OverMaps.toMap w.1
    simp [familyMap, ofFamily]

/-- The map of the official simplex of a simplex of the space of functors. -/
theorem toMap_functorEquiv (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (hG : ∀ i, SSet.Quasicategory (G.obj i)) {n : SimplexCategory} (Φ : FunctorSimplex F G (op n)) :
    OverMaps.toMap (functorEquiv hF hG n Φ).1 =
      (relativeNerveIso F).inv ▷ _ ≫ Φ.hom ≫ (relativeNerveIso G).hom :=
  congrArg Subtype.val ((OverMaps.equiv _ _ n).apply_symm_apply _)

/-- **The space of functors.** For diagrams of quasicategories the two simplicial sets of functors
that preserve coCartesian edges are isomorphic. -/
def functorSpaceIso (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (hG : ∀ i, SSet.Quasicategory (G.obj i)) :
    functorSpace F G ≅ (SSet.edgePreservingFunctors (proj F) (proj G) (IsCoCartesianEdge (proj F))
      (IsCoCartesianEdge (proj G)) : SSet.{u}) :=
  NatIso.ofComponents (fun n => (functorEquiv hF hG n.unop).toIso) fun {m n} a => by
    ext Φ
    refine Subtype.ext ((OverMaps.equiv _ _ n.unop).injective (Subtype.ext ?_))
    refine (toMap_functorEquiv hF hG _).trans (Eq.trans ?_
      ((OverMaps.toMap_map a.unop (functorEquiv hF hG m.unop Φ).1).trans
        (congrArg (_ ≫ ·) (toMap_functorEquiv hF hG (n := m.unop) Φ))).symm)
    change _ ▷ _ ≫ (_ ◁ _ ≫ Φ.hom) ≫ _ = _
    rw [Category.assoc, whisker_exchange_assoc]

end

end Published3.Links.RelativeNerves
