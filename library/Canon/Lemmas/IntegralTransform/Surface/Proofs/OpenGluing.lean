import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Gluing singular simplicial sets along an open overlap

If two subsets `A` and `B` of a space are open in their union, the singular simplicial set of
`A ∪ B` is the pushout of those of `A` and `B` along that of `A ∩ B`, up to a weak homotopy
equivalence. Both maps out of the overlap are monomorphisms, so this pushout is a homotopy
pushout: cutting a space into two overlapping pieces gives a composite of cospans of spaces.

## Main definitions

* `IntegralTransform.Surface.singIncl`: the map of singular simplicial sets of an inclusion.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_desc_union`: open gluing.
-/

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace IntegralTransform.Surface

variable {E : Type} [TopologicalSpace E] {A B C T : Set E}

/-- The map of singular simplicial sets of an inclusion of subspaces. -/
abbrev singIncl (h : A ⊆ B) :
    TopCat.toSSet.obj (TopCat.of A) ⟶ TopCat.toSSet.obj (TopCat.of B) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩)

/-- The maps of inclusions compose. -/
@[reassoc]
theorem singIncl_comp (h : A ⊆ B) (h' : B ⊆ C) :
    singIncl h ≫ singIncl h' = singIncl (h.trans h') :=
  rfl

/-- Inclusions of subspaces give monomorphisms. -/
theorem mono_singIncl (h : A ⊆ B) : Mono (singIncl h) :=
  (NatTrans.mono_iff_mono_app _).2 fun c => (mono_iff_injective _).2 fun _ _ he =>
    ((TopCat.of A).toSSetObjEquiv c).injective (ContinuousMap.ext fun p =>
      Subtype.ext (congrArg Subtype.val (congrArg
        (fun τ => (TopCat.of B).toSSetObjEquiv c τ p) he) :))

/-- The singular simplices of a subset are the simplices of the larger subspace with image
in it. -/
def singSubIso (h : A ⊆ T) :
    TopCat.toSSet.obj (TopCat.of A) ≅
      (CobordismLow.topSub (Subtype.val ⁻¹' A : Set T) : SSet.{0}) where
  hom :=
    { app := fun L => ↾fun σ => ⟨(singIncl h).app L σ, fun x =>
        ((TopCat.of A).toSSetObjEquiv L σ x).2⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun L => ↾fun σ => ((TopCat.of A).toSSetObjEquiv L).symm
        ⟨fun x => ⟨((TopCat.of T).toSSetObjEquiv L σ.1 x).1, σ.2 x⟩,
          (continuous_subtype_val.comp
            ((TopCat.of T).toSSetObjEquiv L σ.1).continuous).subtype_mk σ.2⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The identification of the simplices of a subset is the inclusion in the whole. -/
@[reassoc]
theorem singSubIso_hom_ι (h : A ⊆ T) :
    (singSubIso h).hom ≫ (CobordismLow.topSub (Subtype.val ⁻¹' A : Set T)).ι = singIncl h :=
  rfl

/-- **Open gluing.** When `A` and `B` are open in their union, the map from a pushout of their
singular simplicial sets along that of their intersection to the singular simplicial set of the
union is a weak homotopy equivalence. -/
theorem isWeakEquivalence_desc_union (hA : IsOpen (Subtype.val ⁻¹' A : Set ↥(A ∪ B)))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set ↥(A ∪ B))) {P : SSet.{0}}
    {inl : TopCat.toSSet.obj (TopCat.of A) ⟶ P} {inr : TopCat.toSSet.obj (TopCat.of B) ⟶ P}
    (sq : IsPushout (singIncl (Set.inter_subset_left : A ∩ B ⊆ A))
      (singIncl (Set.inter_subset_right : A ∩ B ⊆ B)) inl inr)
    (p : P ⟶ TopCat.toSSet.obj (TopCat.of ↥(A ∪ B)))
    (h₁ : inl ≫ p = singIncl Set.subset_union_left)
    (h₂ : inr ≫ p = singIncl Set.subset_union_right) :
    HigherCat.IsWeakEquivalence p := by
  let U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  let S := CobordismLow.topSub U ⊔ CobordismLow.topSub V
  have hcover : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x => x.2
  have hw := (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (CobordismLow.isWeakEquivalence_topSub_sup_ι U V hA hB hcover)
  have sqSub : IsPushout
      (SSet.Subcomplex.homOfLE (show CobordismLow.topSub (U ∩ V) ≤ CobordismLow.topSub U from
        fun _ _ h x => (h x).1))
      (SSet.Subcomplex.homOfLE (show CobordismLow.topSub (U ∩ V) ≤ CobordismLow.topSub V from
        fun _ _ h x => (h x).2))
      (SSet.Subcomplex.homOfLE (le_sup_left : CobordismLow.topSub U ≤ S))
      (SSet.Subcomplex.homOfLE (le_sup_right : CobordismLow.topSub V ≤ S)) :=
    SSet.Subcomplex.BicartSq.isPushout ⟨rfl, (CobordismLow.topSub_inter U V).symm⟩
  let eA := singSubIso (Set.subset_union_left : A ⊆ A ∪ B)
  let eB := singSubIso (Set.subset_union_right : B ⊆ A ∪ B)
  let eC : TopCat.toSSet.obj (TopCat.of ↥(A ∩ B)) ≅
      (CobordismLow.topSub (U ∩ V) : SSet.{0}) :=
    singSubIso (Set.inter_subset_left.trans Set.subset_union_left : A ∩ B ⊆ A ∪ B)
  have sq' : IsPushout (singIncl (Set.inter_subset_left : A ∩ B ⊆ A))
      (singIncl (Set.inter_subset_right : A ∩ B ⊆ B))
      (eA.hom ≫ SSet.Subcomplex.homOfLE (le_sup_left : CobordismLow.topSub U ≤ S))
      (eB.hom ≫ SSet.Subcomplex.homOfLE (le_sup_right : CobordismLow.topSub V ≤ S)) :=
    sqSub.of_iso eC.symm eA.symm eB.symm (Iso.refl _) rfl rfl (by simp) (by simp)
  have hp : p = (sq.isoIsPushout _ _ sq').hom ≫ S.ι := by
    refine sq.hom_ext ?_ ?_
    · rw [h₁, IsPushout.inl_isoIsPushout_hom_assoc]
      rfl
    · rw [h₂, IsPushout.inr_isoIsPushout_hom_assoc]
      rfl
  rw [hp]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp hw

end IntegralTransform.Surface
