import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.TensorAdjunction

/-!
# Exterior products generate a tensor product

Let `P : C × D ⟶ T` be a tensor product of presentable stable infinity-categories.  A set of
objects of `T` that is closed under equivalence and small colimits, contains all exterior
products and spans a presentable stable full subcategory contains every object: `P` lands in the
subcategory, so by the universal property the identity of `T` factors through it.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2 (a).

## Main results

* `InfinityCat.TwoCells.exists_invertible_edge_app`: values of isomorphic functors are equivalent.
* `InfinityCat.IsStableTensorProduct.forall_mem`: the generation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Bicategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

/-- Isomorphic functors have equivalent values. -/
theorem TwoCells.exists_invertible_edge_app {C D : SSet.QCat.{u}} {f g : C ⟶ D} (i : f ≅ g)
    (x : C.obj _⦋0⦌) : ∃ e : SSet.Edge (f.hom.app _ x) (g.hom.app _ x), IsInvertibleEdge e := by
  have := D.property
  obtain ⟨a, a₀, a₁, ha⟩ := TwoCells.exists_twoCell_eq i.hom
  obtain ⟨b, b₀, b₁, hb⟩ := TwoCells.exists_twoCell_eq i.inv
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (TwoCells.twoCell_comp_twoCell_iff a b _ a₀ a₁ b₀ b₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [ha, hb, TwoCells.twoCell_fst, i.hom_inv_id])
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := (TwoCells.twoCell_comp_twoCell_iff b a _ b₀ b₁ a₀ a₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [ha, hb, TwoCells.twoCell_fst, i.inv_hom_id])
  obtain ⟨s⟩ := TwoCells.nonempty_compStruct_componentEdge (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
    (b₁ := b₁) (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) σ₂ σ₀ σ₁ x
  obtain ⟨t⟩ := TwoCells.nonempty_compStruct_componentEdge (a₀ := b₀) (a₁ := b₁) (b₀ := a₀)
    (b₁ := a₁) (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) τ₂ τ₀ τ₁ x
  rw [TwoCells.componentEdge_fst] at s t
  exact ⟨TwoCells.componentEdge a a₀ a₁ x, _, _, ⟨s⟩, ⟨t⟩⟩

namespace IsStableTensorProduct

/-- **Exterior products generate.**  A set of objects closed under equivalence and small colimits
that contains the exterior products and spans a presentable stable full subcategory contains
every object of the tensor product. -/
theorem forall_mem {C D T : SSet.QCat.{u}} {P : TwoCells.timesQCat C D ⟶ T}
    (hP : IsStableTensorProduct.{w} (C := C.obj) (D := D.obj) P.hom) {Q : Set (T.obj _⦋0⦌)}
    (hrep : Generation.IsReplete T.obj Q) (hQ : IsClosedUnderSmallColimits.{w} T.obj Q)
    (hval : ∀ v, P.hom.app _ v ∈ Q) (hQp : IsPresentable.{w} (fullSubcomplex T.obj Q : SSet.{u}))
    (hQs : SSet.IsStableCategory (fullSubcomplex T.obj Q : SSet.{u})) (x : T.obj _⦋0⦌) :
    x ∈ Q := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, -⟩ := id hP
  let E : SSet.QCat.{u} :=
    ⟨(fullSubcomplex T.obj Q : SSet.{u}),
      inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u}))⟩
  let i : E ⟶ T := ObjectProperty.homMk (fullSubcomplex T.obj Q).ι
  obtain ⟨P₀, hP₀⟩ := (isFullInclusion_infinityCat_fullSubcomplex Q).exists_lift
    (T := C.obj ⊗ D.obj) P.hom fun v =>
    ⟨⟨P.hom.app _ v, (vertex_mem_fullSubcomplex_iff _).2 (hval v)⟩, rfl⟩
  have hc₀ : PreservesColimitsInEachVariable.{w} (P₀ : C.obj ⊗ D.obj ⟶ E.obj) := by
    refine ⟨fun d => Generation.preservesSmallColimits_of_comp_ι Q _ ?_,
      fun c => Generation.preservesSmallColimits_of_comp_ι Q _ ?_⟩
    · rw [Category.assoc, hP₀]
      exact hPc.1 d
    · rw [Category.assoc, hP₀]
      exact hPc.2 c
  obtain ⟨φ, hφ, eφ⟩ := exists_extension hP (E := E) hQp hQs hc₀
  obtain ⟨α⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent
    (f := P ≫ φ) (g := (ObjectProperty.homMk P₀ : TwoCells.timesQCat C D ⟶ E)) eφ
  have hi : SSet.PreservesSmallColimits.{w} i.hom := hQ.preservesSmallColimits_ι hTp.1
  have hφi : SSet.PreservesSmallColimits.{w} (φ ≫ i).hom :=
    PresentableObj.preservesSmallColimits_comp hφ hi
  have e₀ : (ObjectProperty.homMk P₀ : TwoCells.timesQCat C D ⟶ E) ≫ i = P :=
    ObjectProperty.hom_ext _ hP₀
  let β : P ≫ φ ≫ i ≅ P ≫ 𝟙 T := (Bicategory.associator P φ i).symm ≪≫
    Bicategory.whiskerRightIso α i ≪≫ eqToIso (e₀.trans (Category.comp_id P).symm)
  have bij : ∀ {f g : T ⟶ T}, SSet.PreservesSmallColimits.{w} f.hom →
      SSet.PreservesSmallColimits.{w} g.hom → Function.Bijective fun m : f ⟶ g => P ◁ m :=
    fun hf hg => bijective_whiskerLeft hP hTp hTs hf hg
  obtain ⟨m, hm⟩ := (bij hφi (PresentableObj.preservesSmallColimits_id _)).2 β.hom
  obtain ⟨m', hm'⟩ := (bij (PresentableObj.preservesSmallColimits_id _) hφi).2 β.inv
  let j : φ ≫ i ≅ 𝟙 T :=
    { hom := m
      inv := m'
      hom_inv_id := (bij hφi hφi).1 (by
        refine (Bicategory.whiskerLeft_comp P m m').trans ?_
        refine ((congrArg₂ (· ≫ ·) hm hm').trans β.hom_inv_id).trans ?_
        exact (Bicategory.whiskerLeft_id P (φ ≫ i)).symm)
      inv_hom_id := (bij (PresentableObj.preservesSmallColimits_id _)
          (PresentableObj.preservesSmallColimits_id _)).1 (by
        refine (Bicategory.whiskerLeft_comp P m' m).trans ?_
        refine ((congrArg₂ (· ≫ ·) hm' hm).trans β.inv_hom_id).trans ?_
        exact (Bicategory.whiskerLeft_id P (𝟙 T)).symm) }
  obtain ⟨e, he⟩ := TwoCells.exists_invertible_edge_app j x
  exact hrep e he ((vertex_mem_fullSubcomplex_iff _).1 (φ.hom.app _ x).2)

end IsStableTensorProduct

end InfinityCat
